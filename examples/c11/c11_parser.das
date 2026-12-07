options gen2
options indenting = 4

module c11_parser public

// The C11 grammar of Degener/Lee through [bison] over the [flex] lexer of dasFlex's C example: a
// syntax check whose actions keep the typedef names and their scopes. How: README.md, "The C11
// example".

require bison/bison_macro public
require ../../../dasFlex/examples/c_lexer/c_lexer.das public

//! A nesting level of the token stream: the file, a parenthesis or a brace.
struct C11Nest {
    typed : bool                    //!< a typedef name read at this level is a declarator's name
    paren : bool
    scoped : bool                   //!< a parameter list's scope opened here, closed with the `)`
    names : int                     //!< the length of `params` when the level opened
    list : bool                     //!< a parenthesis after a word or a `)`: a parameter list in a declarator
    own : bool                      //!< a parenthesis right after a declarator's name: its function's own list
    tail : bool                     //!< the level so far ends with a word, or a parenthesis that does
    cond : bool                     //!< the parenthesis of an if, switch, while or for
    group : bool                    //!< a declarator's grouping parenthesis: it reads names as its level does
    pgroup : bool                   //!< a grouping parenthesis of a parameter's declarator
    named : bool                    //!< the level's declarator name was read
    dowhile : bool                  //!< the parenthesis of a do statement's while
    compound : bool                 //!< the brace of a compound statement
    init : bool                     //!< an `=` was read since the level's last declarator began
}

let private SCOPE_BLOCK = 1         //!< a compound statement's scope
let private SCOPE_COND = 2          //!< an if's, switch's, while's or for's scope
let private SCOPE_PARAMS = 3        //!< a parameter list's scope
let private SCOPE_SUB = 4           //!< a selection or iteration statement's substatement, but a do's
let private SCOPE_DO = 5            //!< a do statement's substatement

//! The parser's lexer: `c11_tokens` over dasFlex's C lexer, and the scopes its typedef answer reads.
struct C11Lexer {
    flex : FlexLexer
    tok : FlexToken
    line : int
    col : int
    failed : bool
    err : string
    file : string
    nests : array<C11Nest>
    scopes : array<int2>            //!< per open scope: the length of `undo` when it opened, its SCOPE_ tag
    undo : array<int2>              //!< a symbol and its kind before a scope changed it
    params : array<string>          //!< the names of the parameter lists being read
    pending : array<string>         //!< the parameters the next `{` declares
    armed : bool                    //!< `pending` is waiting for a function body
    held : array<string>            //!< an own list's names on their way out to the file level
    held_knr : bool
    held_at : int                   //!< the parenthesis level `held` waits in, 0 when none
    closed_list : bool              //!< the token before is the `)` of a declarator's parameter list
    closed_cond : bool              //!< the token before is the `)` of an if's, switch's, while's or for's condition
    dos : array<int>                //!< per do statement whose `while` is not read yet: the nesting depth of its `do`
    do_while : bool                 //!< the `while` just read ends a do statement's substatement
    labeled : bool                  //!< the word read is followed by `:` where a statement starts
    last : int                      //!< the kind of the token handed out last
    prev_end : int2                 //!< where the token before `tok` ended: its line, the column past its last byte
    before : int                    //!< the kind of the token before it
    before2 : int
    record : bool                   //!< keep `words`
    words : array<C11Word>          //!< every word the parser took, with the kind it took it as
}

//! A word of the input and the kind the parser took it as.
struct C11Word {
    text : string
    kind : int
}

//! A C11 parser: the status, the lexer with its scopes, the typedef flags of the specifier lists
//! being parsed, and how many typedef names the actions declared.
struct C11Parser : ParserStatus {
    lexer : C11Lexer
    specifiers : array<bool>
    typedefs : int
    knr_list : bool                 //!< the last file-level declarator's own list is an identifier list
    idents : array<C11Ident>        //!< the identifier list being read
    own_ids : array<C11Ident>       //!< a declarator name's own identifier list no definition claimed yet
    own_outer : bool                //!< `own_ids` is the list of a declarator no parameter list encloses
    knr_ids : array<C11Ident>       //!< the file-level definition's identifier list
    knr_seen : array<string>        //!< the names its declaration list declared
    name_at : int2                  //!< the position of the declarator name read last
    decl_end : int2                 //!< where the declarator read last ended
    head_end : int2                 //!< where the file-level declarator read last ended
    storage_at : int2               //!< a storage class but `register` read since the file-level declarator, line 0 none
}

//! A name of an identifier list and its position.
struct C11Ident {
    name : string
    at : int2
}

//! An action's refusal: its text, "" for none, and its position.
struct C11Refusal {
    text : string
    at : int2
}

//! The outcome of one parse: accepted or the error, external declarations and typedef names seen.
struct C11Result {
    accepted : bool
    decls : int
    typedefs : int
    err : string
}

//! a specifier list starts at its last specifier
def private open_specifiers(var p : C11Parser; is_typedef : bool) : bool {
    p.specifiers |> push(is_typedef)
    return is_typedef
}

//! an enclosing specifier of the same list
def private widen_specifiers(var p : C11Parser; is_typedef : bool) : bool {
    p.specifiers[length(p.specifiers) - 1] = is_typedef
    return is_typedef
}

//! the declaration, definition or parameter that read the list is done with it
def private close_specifiers(var p : C11Parser) {
    p.specifiers |> pop()
}

def private is_word(kind : int) : bool => kind == int(CTok.IDENTIFIER) || kind == int(CTok.TYPEDEF_NAME)

//! `name` becomes a `kind` word in the innermost scope; the kind it had
def private declare_kind(var lx : C11Lexer; name : string; kind : int) : int {
    let id = intern_name(lx.flex.syms, name)
    let old = symbol_kind(lx.flex.syms, id)
    if (is_word(old) && old != kind) {
        lx.undo |> push(int2(id, old))
        set_symbol_kind(lx.flex.syms, id, kind)
    }
    return old
}

def private open_scope(var lx : C11Lexer; tag : int) {
    lx.scopes |> push(int2(length(lx.undo), tag))
}

//! the innermost scope tagged `tag` closes: every kind it changed goes back, and a scope opened
//! after it - a block whose brace was read as the lookahead of the statement that closes it - stays
//! open with what it changed, now a child of the scope the closed one sat in
def private close_scope(var lx : C11Lexer; tag : int) {
    var at = length(lx.scopes) - 1
    while (at >= 0 && lx.scopes[at].y != tag) {
        at--
    }
    return if (at < 0)
    let mark = lx.scopes[at].x
    let next = at + 1 < length(lx.scopes) ? lx.scopes[at + 1].x : length(lx.undo)
    for (i in range(next - mark)) {
        let u = lx.undo[next - 1 - i]
        var later = next
        while (later < length(lx.undo) && lx.undo[later].x != u.x) {
            later++
        }
        if (later < length(lx.undo)) {
            lx.undo[later].y = u.y
        } else {
            set_symbol_kind(lx.flex.syms, u.x, u.y)
        }
    }
    lx.undo |> erase(mark, next - mark)
    lx.scopes |> erase(at)
    for (i in range(at, length(lx.scopes))) {
        lx.scopes[i].x -= next - mark
    }
}

//! a type specifier was read: a typedef name at `level` now names a declarator
def private saw_type(var lx : C11Lexer; level : int = -1) {
    lx.nests[level < 0 ? length(lx.nests) - 1 : level].typed = true
}

//! a type specifier ending in the `)` just read, not yet settled: the level outside that `)`
def private saw_type_closed(var lx : C11Lexer) {
    let top = length(lx.nests) - 1
    lx |> saw_type(lx.last == ')' && top > 0 ? top - 1 : top)
}

//! a selection or iteration statement, but a do, is done: its substatement's scope and its own close
def private close_statement(var lx : C11Lexer) {
    lx |> close_scope(SCOPE_SUB)
    lx |> close_scope(SCOPE_COND)
}

//! a compound statement is done: its scope closes, and the level it sat in reads names afresh
def private close_block(var lx : C11Lexer) {
    lx |> close_scope(SCOPE_BLOCK)
    lx.nests[length(lx.nests) - 1].typed = false
}

//! an enumerator, once its definition and value are read: an identifier of the innermost scope, a
//! parameter list's name when that scope is the list's
def private declare_enumerator(var lx : C11Lexer; name : string) {
    lx |> declare_kind(name, int(CTok.IDENTIFIER))
    let n = length(lx.scopes)
    if (n > 0 && lx.scopes[n - 1].y == SCOPE_PARAMS) {
        lx.params |> push(name)
    }
}

//! a declarator of the innermost open specifier list: under TYPEDEF its name lexes as a type next,
//! otherwise as an identifier, shadowing a typedef name of an outer scope
def private declare_name(var p : C11Parser; name : string) {
    if (!p.specifiers[length(p.specifiers) - 1]) {
        p.lexer |> declare_kind(name, int(CTok.IDENTIFIER))
    } elif (p.lexer |> declare_kind(name, int(CTok.TYPEDEF_NAME)) == int(CTok.IDENTIFIER)) {
        p.typedefs++
    }
}

//! a parameter's name, or an identifier list's: an identifier in the list's own scope
def private declare_param(var lx : C11Lexer; name : string) {
    if (!lx.nests[length(lx.nests) - 1].scoped) {
        lx |> open_scope(SCOPE_PARAMS)
        lx.nests[length(lx.nests) - 1].scoped = true
    }
    lx |> declare_kind(name, int(CTok.IDENTIFIER))
    lx.params |> push(name)
}

//! a function declarator's list is read: a declarator name's own list carries its names out to the
//! level the name was declared in
def private arm_params(var lx : C11Lexer; knr : bool) {
    let top = length(lx.nests) - 1
    return if (!lx.nests[top].own)
    let from = lx.nests[top].names
    lx.held := lx.params[from..length(lx.params)]
    lx.held_knr = knr
    lx |> hold_at(top - 1)
}

//! the own list's names reach `level`: a parenthesis holds them until it closes; outside one they
//! wait for a body, and after an identifier list a typedef name starts a K&R declaration
def private hold_at(var lx : C11Lexer; level : int) {
    lx.held_at = 0
    if (lx.nests[level].paren) {
        lx.held_at = level
        return
    }
    lx.pending := lx.held
    lx.armed = true
    if (lx.held_knr) {
        lx.nests[level].typed = false
    }
}

//! a declaration ended: a parameter list it read waits for no body
def private end_declaration(var p : C11Parser) {
    p |> close_specifiers()
    p.lexer.armed = false
}

//! the declarator just reduced: at file level it says whether a declaration list may follow; with
//! `=` held, an init-declarator, whose name is in scope from the end of the declarator, before its
//! initializer
def private declare_initialized(var p : C11Parser; name : string) : C11Refusal {
    var no : C11Refusal
    p.decl_end = p.lexer.prev_end
    if (length(p.specifiers) == 1 && length(p.lexer.nests) == 1) {
        p.head_end = p.lexer.prev_end
        p.knr_list = p.lexer.armed && p.lexer.held_knr
        p.storage_at = int2(0, 0)
        p.knr_seen |> clear()
        p.knr_ids |> clear()
        if (p.own_outer) {
            p.knr_ids <- p.own_ids
        }
    } elif (p |> in_knr_list()) {
        no = empty(p.own_ids) ? p |> knr_declared(name) : p |> unclaimed_ids(false)
    }
    if (p.lexer.last == '=') {
        p |> declare_name(name)
    }
    return no
}

//! the declarator just read is one of a K&R definition's declaration list
def private in_knr_list(p : C11Parser) : bool => p.knr_list && length(p.specifiers) == 2 && length(p.lexer.nests) == 1

//! a declarator of a K&R definition's declaration list: refused as clang refuses it - a storage
//! class but `register`, a name the identifier list lacks, a name declared twice
def private knr_declared(var p : C11Parser; name : string) : C11Refusal {
    if (p.storage_at.x > 0) {
        return C11Refusal(text = "invalid storage class specifier in function declarator", at = p.storage_at)
    }
    if (!has_ident(p.knr_ids, name)) {
        return C11Refusal(text = "parameter named '{name}' is missing", at = p.name_at)
    }
    if (find_index(p.knr_seen, name) >= 0) {
        return C11Refusal(text = "redefinition of parameter '{name}'", at = p.name_at)
    }
    p.knr_seen |> push(name)
    return C11Refusal()
}

def private has_ident(ids : array<C11Ident>; name : string) : bool {
    for (id in ids) {
        return true if (id.name == name)
    }
    return false
}

//! a function definition is read: an identifier list of a declarator in it that is not the
//! definition's own is refused at its first name, and a name of its own identifier list its
//! declaration list did not declare is refused, as clang refuses implicit int
def private knr_undeclared(var p : C11Parser) : C11Refusal {
    if (p.own_outer && !empty(p.own_ids)) {
        p.knr_ids <- p.own_ids
        p.knr_seen |> clear()
    }
    var no = p |> unclaimed_ids(false)
    for (id in p.knr_ids) {
        if (empty(no.text) && find_index(p.knr_seen, id.name) < 0) {
            no = C11Refusal(text = "parameter '{id.name}' was not declared, defaults to 'int'; ISO C99 and later do not support implicit int", at = id.at)
        }
    }
    p.knr_ids |> clear()
    p.knr_seen |> clear()
    return no
}

//! an identifier list no definition claims - a declarator's own list, or in a declaration
//! (`declared`) the file-level declarator's: refused at its first name
def private unclaimed_ids(var p : C11Parser; declared : bool) : C11Refusal {
    if (!empty(p.own_ids)) {
        let at = p.own_ids[0].at
        p.own_ids |> clear()
        return C11Refusal(text = NO_TYPES, at = at)
    }
    if (declared && !empty(p.knr_ids) && length(p.specifiers) == 1 && length(p.lexer.nests) == 1) {
        return C11Refusal(text = NO_TYPES, at = p.knr_ids[0].at)
    }
    return C11Refusal()
}

//! the parameter list just read sits in grouping parentheses only, not in another parameter list
def private outer_list(lx : C11Lexer) : bool {
    for (i in range(1, length(lx.nests) - 1)) {
        return false if (!lx.nests[i].group)
    }
    return true
}

//! a name of an identifier list: a parameter of the list's scope, kept with its position
def private read_ident(var p : C11Parser; t : FlexToken) {
    let name = text(p.lexer.flex, t)
    p.lexer |> declare_param(name)
    p.idents |> push(C11Ident(name = name, at = int2(t.line, t.col)))
}

//! a storage class specifier but `register`: the first one's position is kept for a K&R
//! declaration list, which allows only `register`
def private saw_storage(var p : C11Parser; t : FlexToken; is_typedef : bool) : bool {
    if (p.storage_at.x == 0) {
        p.storage_at = int2(t.line, t.col)
    }
    return is_typedef
}

let private NO_TYPES = "a parameter list without types is only allowed in a function definition"


let private GNU_WITH_ARGS <- fixed_array("__attribute__", "__asm__", "__asm", "__typeof__")
let private GNU_DROPPED <- fixed_array("__extension__", "__inline", "__inline__", "__restrict", "__restrict__")

//! skip a GNU construct's parenthesized argument: through the `)` that balances the first `(`
def private skip_parens(var lx : FlexLexer) {
    var depth = 0
    while (c_next(lx)) {
        if (lx.tok.kind == '(') {
            depth++
        } elif (lx.tok.kind == ')') {
            depth--
            return if (depth == 0)
        }
    }
}

//! where the lexer stands: rewinding to it reads the same tokens again
struct private FlexMark {
    tok : FlexToken
    pos : int
    line : int
    col : int
    cond : int
}

def private flex_mark(lx : FlexLexer) : FlexMark => FlexMark(tok = lx.tok, pos = lx.pos, line = lx.line, col = lx.col, cond = lx.cond)

def private flex_rewind(var lx : FlexLexer; m : FlexMark) {
    lx.tok = m.tok
    lx.pos = m.pos
    lx.line = m.line
    lx.col = m.col
    lx.cond = m.cond
    lx.failed = false
    lx.emitted = true
}

//! extend the string literal in `lx.tok` over the string literals right after it
def private join_strings(var lx : FlexLexer) {
    while (true) {
        let m = flex_mark(lx)
        if (c_next(lx) && lx.tok.kind == int(CTok.STRING_LITERAL)) {
            let next = lx.tok
            lx.tok = m.tok
            lx.tok.len = next.start + next.len - m.tok.start
            continue
        }
        lx |> flex_rewind(m)
        return
    }
}

//! The parser's lexer: `c_next`, with the GNU extensions dropped and adjacent strings joined.
def c11_tokens(var lx : FlexLexer) : bool {
    while (c_next(lx)) {
        if (is_word(lx.tok.kind)) {
            let word = text(lx, lx.tok)
            if (has_value(GNU_WITH_ARGS, word)) {
                skip_parens(lx)
                continue
            }
            continue if (has_value(GNU_DROPPED, word))
        }
        if (lx.tok.kind == int(CTok.STRING_LITERAL)) {
            join_strings(lx)
        }
        return true
    }
    return false
}

//! the kind of the token after `lx.tok`, the lexer left where it stands
def private peek_kind(var lx : FlexLexer) : int {
    let m = flex_mark(lx)
    let kind = c11_tokens(lx) ? lx.tok.kind : -1
    lx |> flex_rewind(m)
    return kind
}

//! the token before the word ends a statement or a label, inside a compound statement: a word
//! followed by `:` there is a label
def private at_statement_start(lx : C11Lexer) : bool {
    return false if (!lx.nests[length(lx.nests) - 1].compound)
    let b = lx.before
    return (b == '{' || b == ';' || b == '}' || b == ':' || b == int(CTok.ELSE) || b == int(CTok.DO)
        || (b == ')' && lx.closed_cond))
}

//! the kind of the word `tok` as the scopes have it now: a typedef name is an identifier where a
//! declarator's name, a tag, a member, a label or a goto's target stands
def c11_word_kind(lx : C11Lexer; tok : FlexToken) : int {
    return tok.kind if (!is_word(tok.kind))
    let kind = symbol_kind(lx.flex.syms, tok.sym)
    return kind if (kind != int(CTok.TYPEDEF_NAME))
    let b = lx.before
    let top = lx.nests[length(lx.nests) - 1]
    let named = ((top.typed && !top.init) || lx.labeled || b == int(CTok.STRUCT) || b == int(CTok.UNION)
        || b == int(CTok.ENUM) || b == '.' || b == int(CTok.PTR_OP) || b == int(CTok.GOTO))
    return named ? int(CTok.IDENTIFIER) : kind
}

//! the effects of the token the parser is done with, once every action it was held for ran: a `)`
//! closes its level (and a parameter list's scope), a `;` ends the level's declarator names
def private settle(var lx : C11Lexer) {
    lx.closed_list = false
    lx.closed_cond = false
    let level = length(lx.nests) - 1
    if (lx.last == ')' && level > 0 && lx.nests[level].paren) {
        let n = lx.nests[level]
        lx.nests |> pop()
        if (n.scoped) {
            lx |> close_scope(SCOPE_PARAMS)
        }
        lx.params |> resize(n.names)
        lx.nests[level - 1].tail = n.tail && !n.list
        lx.closed_list = n.list
        lx.closed_cond = n.cond && !n.dowhile
        if (n.group && n.named) {
            lx.nests[level - 1].named = true
        }
        if (lx.held_at == level) {
            if (n.list) {
                lx.held_at = 0
            } else {
                lx |> hold_at(level - 1)
            }
        }
    } elif (lx.last == ';') {
        lx.nests[level].typed = false
        lx.nests[level].init = false
        lx.nests[level].named = false
    }
}

//! the parentheses after `lx.tok` open a pointer declarator: the first token past them is `*`
def private leads_to_pointer(var lx : FlexLexer) : bool {
    let m = flex_mark(lx)
    var kind = '('
    while (kind == '(') {
        kind = c11_tokens(lx) ? lx.tok.kind : -1
    }
    lx |> flex_rewind(m)
    return kind == '*'
}

//! a `(`: a condition's opens its statement's scope, a parameter list of a declarator its own scope
//! at once, and a declarator's grouping parenthesis - before the level's name, and in a parameter's
//! declarator only around a pointer - reads names as its level does
def private enter_paren(var lx : C11Lexer) {
    let b = lx.before
    let top = lx.nests[length(lx.nests) - 1]
    let own = top.tail
    let list = own || b == ')'
    let cond = b == int(CTok.IF) || b == int(CTok.SWITCH) || b == int(CTok.WHILE) || b == int(CTok.FOR)
    let declaring = top.typed && !top.init && (!top.paren || top.group || top.scoped)
    let in_param = top.scoped || top.pgroup
    let group = (!list && declaring && !top.named && b != int(CTok.SIZEOF) && b != int(CTok.ALIGNOF)
        && b != int(CTok.ATOMIC) && b != int(CTok.ALIGNAS) && b != int(CTok.GENERIC) && b != int(CTok.STATIC_ASSERT)
        && (!in_param || leads_to_pointer(lx.flex)))
    lx.nests |> push(C11Nest(paren = true, names = length(lx.params), own = own, list = list, cond = cond,
                             group = group, typed = group, pgroup = group && in_param, dowhile = cond && lx.do_while))
    lx.do_while = false
    if (cond) {
        lx |> open_scope(SCOPE_COND)
    } elif (list && declaring) {
        lx |> open_scope(SCOPE_PARAMS)
        lx.nests[length(lx.nests) - 1].scoped = true
    }
}

//! a `{`: a compound statement's - where a statement starts, or after a function declarator's
//! `)` - opens a scope, which declares a waiting parameter list; an enumerator list's level reads
//! every name as an identifier; a struct body, an initializer and a compound literal open no scope
def private enter_brace(var lx : C11Lexer) {
    let b = lx.before
    let b2 = lx.before2
    let top = lx.nests[length(lx.nests) - 1]
    let in_enum = b == int(CTok.ENUM) || (b == int(CTok.IDENTIFIER) && b2 == int(CTok.ENUM))
    let after_statement = (b == '{' || b == ';' || b == '}' || b == ':' || b == int(CTok.ELSE) || b == int(CTok.DO)
        || (b == ')' && (lx.closed_list || lx.closed_cond)))
    let opens = after_statement && (length(lx.nests) == 1 || top.compound)
    lx.nests |> push(C11Nest(typed = in_enum, names = length(lx.params), compound = opens))
    return if (!opens)
    lx |> open_scope(SCOPE_BLOCK)
    if (lx.armed && lx.closed_list) {
        for (name in lx.pending) {
            lx |> declare_kind(name, int(CTok.IDENTIFIER))
        }
    }
    lx.armed = false
}

//! a substatement's scope opens at its first token; `else` closes the one before it, and a do's
//! `while` - read after the substatement's end at the `do`'s depth - closes the do's
def private enter_substatement(var lx : C11Lexer) {
    let k = lx.tok.kind
    let b = lx.before
    if (k == int(CTok.ELSE)) {
        lx |> close_scope(SCOPE_SUB)
    } elif (k == int(CTok.WHILE) && (b == ';' || b == '}')) {
        let n = length(lx.dos)
        if (n > 0 && lx.dos[n - 1] == length(lx.nests)) {
            lx.dos |> pop()
            lx |> close_scope(SCOPE_DO)
            lx.do_while = true
        }
    }
    if (b == int(CTok.ELSE) || (b == ')' && lx.closed_cond)) {
        lx |> open_scope(SCOPE_SUB)
    } elif (b == int(CTok.DO)) {
        lx |> open_scope(SCOPE_DO)
        lx.dos |> push(length(lx.nests))
    }
}

//! the effects of a token as it is read: `(` and `{` open a level, `}` closes its level, `=` starts
//! an initializer, `,` ends it, and in parentheses the level's declarator names
def private enter(var lx : C11Lexer) {
    let k = lx.tok.kind
    let top = length(lx.nests) - 1
    if (k != '(' && k != ')') {
        lx.nests[top].tail = k == int(CTok.IDENTIFIER)
    }
    if (k == int(CTok.IDENTIFIER) && lx.nests[top].typed && !lx.nests[top].init) {
        lx.nests[top].named = true
    }
    if (k == '(') {
        lx |> enter_paren()
    } elif (k == '{') {
        lx |> enter_brace()
    } elif (k == '}') {
        if (top > 0 && !lx.nests[top].paren) {
            lx.nests |> pop()
        }
    } elif (k == '=') {
        lx.nests[top].init = true
    } elif (k == ',') {
        lx.nests[top].init = false
        lx.nests[top].named = false
        lx.nests[top].typed = lx.nests[top].typed && !lx.nests[top].paren
    }
}

//! The parser's scan: `c11_tokens`, each word classified by `c11_word_kind`. The word handed out
//! before is logged with the kind the parser took it as: the reclassify hook's, when it changed one.
def c11_scan(var lx : C11Lexer) : bool {
    if (is_word(lx.last)) {
        lx.last = lx.tok.kind
        if (lx.record) {
            lx.words[length(lx.words) - 1].kind = lx.tok.kind
        }
    }
    lx |> settle()
    lx.before2 = lx.before
    lx.before = lx.last
    lx.prev_end = int2(lx.tok.line, lx.tok.col + lx.tok.len)
    if (!c11_tokens(lx.flex)) {
        lx.failed = lx.flex.failed
        lx.err = lx.flex.err
        lx.line = lx.flex.line
        lx.col = lx.flex.col
        lx.last = -1
        return false
    }
    lx.tok = lx.flex.tok
    let sym_kind = is_word(lx.tok.kind) ? symbol_kind(lx.flex.syms, lx.tok.sym) : 0
    lx.labeled = sym_kind == int(CTok.TYPEDEF_NAME) && at_statement_start(lx) && peek_kind(lx.flex) == ':'
    lx.tok.kind = c11_word_kind(lx, lx.tok)
    lx.line = lx.flex.line
    lx.col = lx.flex.col
    lx.last = lx.tok.kind
    if (lx.record && is_word(lx.tok.kind)) {
        lx.words |> push(C11Word(text = text(lx.flex, lx.tok), kind = lx.tok.kind))
    }
    lx |> enter_substatement()
    lx |> enter()
    return true
}

//! The reclassify hook: the held token's kind once an action changed the scopes. It reads the
//! parser and changes nothing.
def c11_reclassify(p : C11Parser) : int => c11_word_kind(p.lexer, p.lexer.tok)

[bison(tokens = CTok, lexer = c11_scan, expected = 1, reclassify = c11_reclassify)]
def c11_parse(var p : C11Parser) : int {  // nolint:STYLE038 - a grammar is one rule list by construction
    prec_nonassoc("ATOMIC")
    prec_nonassoc("'('")
    rule("primary_expression", "IDENTIFIER")
    rule("primary_expression", "constant")
    rule("primary_expression", "string")
    rule("primary_expression", "'(' expression ')'")
    rule("primary_expression", "generic_selection")
    rule("constant", "I_CONSTANT")
    rule("constant", "F_CONSTANT")
    rule("constant", "ENUMERATION_CONSTANT")
    rule("enumeration_constant", "IDENTIFIER") <| $(t : FlexToken) => text(p.lexer.flex, t)
    rule("string", "STRING_LITERAL")
    rule("string", "FUNC_NAME")
    rule("generic_selection", "GENERIC '(' assignment_expression ',' generic_assoc_list ')'")
    rule("generic_assoc_list", "generic_association")
    rule("generic_assoc_list", "generic_assoc_list ',' generic_association")
    rule("generic_association", "type_name ':' assignment_expression")
    rule("generic_association", "DEFAULT ':' assignment_expression")
    rule("postfix_expression", "primary_expression")
    rule("postfix_expression", "postfix_expression '[' expression ']'")
    rule("postfix_expression", "postfix_expression '(' ')'")
    rule("postfix_expression", "postfix_expression '(' argument_expression_list ')'")
    rule("postfix_expression", "postfix_expression '.' IDENTIFIER")
    rule("postfix_expression", "postfix_expression PTR_OP IDENTIFIER")
    rule("postfix_expression", "postfix_expression INC_OP")
    rule("postfix_expression", "postfix_expression DEC_OP")
    rule("postfix_expression", "'(' type_name ')' '\{' initializer_list '\}'")
    rule("postfix_expression", "'(' type_name ')' '\{' initializer_list ',' '\}'")
    rule("argument_expression_list", "assignment_expression")
    rule("argument_expression_list", "argument_expression_list ',' assignment_expression")
    rule("unary_expression", "postfix_expression")
    rule("unary_expression", "INC_OP unary_expression")
    rule("unary_expression", "DEC_OP unary_expression")
    rule("unary_expression", "unary_operator cast_expression")
    rule("unary_expression", "SIZEOF unary_expression")
    rule("unary_expression", "SIZEOF '(' type_name ')'")
    rule("unary_expression", "ALIGNOF '(' type_name ')'")
    rule("unary_operator", "'&'")
    rule("unary_operator", "'*'")
    rule("unary_operator", "'+'")
    rule("unary_operator", "'-'")
    rule("unary_operator", "'~'")
    rule("unary_operator", "'!'")
    rule("cast_expression", "unary_expression")
    rule("cast_expression", "'(' type_name ')' cast_expression")
    rule("multiplicative_expression", "cast_expression")
    rule("multiplicative_expression", "multiplicative_expression '*' cast_expression")
    rule("multiplicative_expression", "multiplicative_expression '/' cast_expression")
    rule("multiplicative_expression", "multiplicative_expression '%' cast_expression")
    rule("additive_expression", "multiplicative_expression")
    rule("additive_expression", "additive_expression '+' multiplicative_expression")
    rule("additive_expression", "additive_expression '-' multiplicative_expression")
    rule("shift_expression", "additive_expression")
    rule("shift_expression", "shift_expression LEFT_OP additive_expression")
    rule("shift_expression", "shift_expression RIGHT_OP additive_expression")
    rule("relational_expression", "shift_expression")
    rule("relational_expression", "relational_expression '<' shift_expression")
    rule("relational_expression", "relational_expression '>' shift_expression")
    rule("relational_expression", "relational_expression LE_OP shift_expression")
    rule("relational_expression", "relational_expression GE_OP shift_expression")
    rule("equality_expression", "relational_expression")
    rule("equality_expression", "equality_expression EQ_OP relational_expression")
    rule("equality_expression", "equality_expression NE_OP relational_expression")
    rule("and_expression", "equality_expression")
    rule("and_expression", "and_expression '&' equality_expression")
    rule("exclusive_or_expression", "and_expression")
    rule("exclusive_or_expression", "exclusive_or_expression '^' and_expression")
    rule("inclusive_or_expression", "exclusive_or_expression")
    rule("inclusive_or_expression", "inclusive_or_expression '|' exclusive_or_expression")
    rule("logical_and_expression", "inclusive_or_expression")
    rule("logical_and_expression", "logical_and_expression AND_OP inclusive_or_expression")
    rule("logical_or_expression", "logical_and_expression")
    rule("logical_or_expression", "logical_or_expression OR_OP logical_and_expression")
    rule("conditional_expression", "logical_or_expression")
    rule("conditional_expression", "logical_or_expression '?' expression ':' conditional_expression")
    rule("assignment_expression", "conditional_expression")
    rule("assignment_expression", "unary_expression assignment_operator assignment_expression")
    rule("assignment_operator", "'='")
    rule("assignment_operator", "MUL_ASSIGN")
    rule("assignment_operator", "DIV_ASSIGN")
    rule("assignment_operator", "MOD_ASSIGN")
    rule("assignment_operator", "ADD_ASSIGN")
    rule("assignment_operator", "SUB_ASSIGN")
    rule("assignment_operator", "LEFT_ASSIGN")
    rule("assignment_operator", "RIGHT_ASSIGN")
    rule("assignment_operator", "AND_ASSIGN")
    rule("assignment_operator", "XOR_ASSIGN")
    rule("assignment_operator", "OR_ASSIGN")
    rule("expression", "assignment_expression")
    rule("expression", "expression ',' assignment_expression")
    rule("constant_expression", "conditional_expression")
    rule("declaration", "declaration_specifiers ';'") <| $() {
        bison_refuse(p, "declaration does not declare a parameter", 1) if (p |> in_knr_list())
        p |> end_declaration()
    }
    rule("declaration", "declaration_specifiers init_declarator_list ';'") <| $() {
        p |> end_declaration()
    }
    rule("declaration", "static_assert_declaration") <| $() {
        bison_refuse(p, "expected identifier or '('", 1) if (p.knr_list && length(p.specifiers) == 1 && length(p.lexer.nests) == 1)
    }
    rule("declaration_specifiers", "storage_class_specifier declaration_specifiers") <| $(s, d : bool) => p |> widen_specifiers(s || d)
    rule("declaration_specifiers", "storage_class_specifier") <| $(s : bool) => p |> open_specifiers(s)
    rule("declaration_specifiers", "type_specifier declaration_specifiers")
    rule("declaration_specifiers", "type_specifier") <| $() => p |> open_specifiers(false)
    rule("declaration_specifiers", "type_qualifier declaration_specifiers")
    rule("declaration_specifiers", "type_qualifier") <| $() => p |> open_specifiers(false)
    rule("declaration_specifiers", "function_specifier declaration_specifiers")
    rule("declaration_specifiers", "function_specifier") <| $() => p |> open_specifiers(false)
    rule("declaration_specifiers", "alignment_specifier declaration_specifiers")
    rule("declaration_specifiers", "alignment_specifier") <| $() => p |> open_specifiers(false)
    rule("init_declarator_list", "init_declarator")
    rule("init_declarator_list", "init_declarator_list ',' init_declarator")
    rule("init_declarator", "declarator '=' initializer") <| $() {
        bison_refuse(p, "expected ';' at end of declaration", p.decl_end.x, p.decl_end.y) if (p |> in_knr_list())
        let no = p |> unclaimed_ids(true)
        bison_refuse(p, no.text, no.at.x, no.at.y) if (!empty(no.text))
    }
    rule("init_declarator", "declarator") <| $(name : string) {
        p |> declare_name(name)
        let no = p |> unclaimed_ids(true)
        bison_refuse(p, no.text, no.at.x, no.at.y) if (!empty(no.text))
    }
    rule("storage_class_specifier", "TYPEDEF") <| $(t : FlexToken) => p |> saw_storage(t, true)
    rule("storage_class_specifier", "EXTERN") <| $(t : FlexToken) => p |> saw_storage(t, false)
    rule("storage_class_specifier", "STATIC") <| $(t : FlexToken) => p |> saw_storage(t, false)
    rule("storage_class_specifier", "THREAD_LOCAL") <| $(t : FlexToken) => p |> saw_storage(t, false)
    rule("storage_class_specifier", "AUTO") <| $(t : FlexToken) => p |> saw_storage(t, false)
    rule("storage_class_specifier", "REGISTER") <| $() => false
    rule("type_specifier", "VOID") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "CHAR") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "SHORT") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "INT") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "LONG") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "FLOAT") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "DOUBLE") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "SIGNED") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "UNSIGNED") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "BOOL") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "COMPLEX") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "IMAGINARY") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "atomic_type_specifier") <| $() {
        p.lexer |> saw_type_closed()
    }
    rule("type_specifier", "struct_or_union_specifier") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "enum_specifier") <| $() {
        p.lexer |> saw_type()
    }
    rule("type_specifier", "TYPEDEF_NAME") <| $() {
        p.lexer |> saw_type()
    }
    rule("struct_or_union_specifier", "struct_or_union '\{' struct_declaration_list '\}'")
    rule("struct_or_union_specifier", "struct_or_union IDENTIFIER '\{' struct_declaration_list '\}'")
    rule("struct_or_union_specifier", "struct_or_union IDENTIFIER")
    rule("struct_or_union", "STRUCT")
    rule("struct_or_union", "UNION")
    rule("struct_declaration_list", "struct_declaration")
    rule("struct_declaration_list", "struct_declaration_list struct_declaration")
    rule("struct_declaration", "specifier_qualifier_list ';'")
    rule("struct_declaration", "specifier_qualifier_list struct_declarator_list ';'")
    rule("struct_declaration", "static_assert_declaration")
    rule("specifier_qualifier_list", "type_specifier specifier_qualifier_list")
    rule("specifier_qualifier_list", "type_specifier")
    rule("specifier_qualifier_list", "type_qualifier specifier_qualifier_list")
    rule("specifier_qualifier_list", "type_qualifier")
    rule("struct_declarator_list", "struct_declarator")
    rule("struct_declarator_list", "struct_declarator_list ',' struct_declarator")
    rule("struct_declarator", "':' constant_expression")
    rule("struct_declarator", "declarator ':' constant_expression") <| $() {
        let no = p |> unclaimed_ids(false)
        bison_refuse(p, no.text, no.at.x, no.at.y) if (!empty(no.text))
    }
    rule("struct_declarator", "declarator") <| $() {
        let no = p |> unclaimed_ids(false)
        bison_refuse(p, no.text, no.at.x, no.at.y) if (!empty(no.text))
    }
    rule("enum_specifier", "ENUM '\{' enumerator_list '\}'")
    rule("enum_specifier", "ENUM '\{' enumerator_list ',' '\}'")
    rule("enum_specifier", "ENUM IDENTIFIER '\{' enumerator_list '\}'")
    rule("enum_specifier", "ENUM IDENTIFIER '\{' enumerator_list ',' '\}'")
    rule("enum_specifier", "ENUM IDENTIFIER")
    rule("enumerator_list", "enumerator")
    rule("enumerator_list", "enumerator_list ',' enumerator")
    rule("enumerator", "enumeration_constant '=' constant_expression") <| $(name : string) {
        p.lexer |> declare_enumerator(name)
    }
    rule("enumerator", "enumeration_constant") <| $(name : string) {
        p.lexer |> declare_enumerator(name)
    }
    rule("atomic_type_specifier", "ATOMIC '(' type_name ')'")
    rule("type_qualifier", "CONST")
    rule("type_qualifier", "RESTRICT")
    rule("type_qualifier", "VOLATILE")
    rule("type_qualifier", "ATOMIC")
    rule("function_specifier", "INLINE")
    rule("function_specifier", "NORETURN")
    rule("alignment_specifier", "ALIGNAS '(' type_name ')'")
    rule("alignment_specifier", "ALIGNAS '(' constant_expression ')'")
    rule("declarator", "pointer direct_declarator") <| $(name : string) : string {
        let no = p |> declare_initialized(name)
        bison_refuse(p, no.text, no.at.x, no.at.y) if (!empty(no.text))
        return name
    }
    rule("declarator", "direct_declarator") <| $(name : string) : string {
        let no = p |> declare_initialized(name)
        bison_refuse(p, no.text, no.at.x, no.at.y) if (!empty(no.text))
        return name
    }
    rule("direct_declarator", "IDENTIFIER") <| $(t : FlexToken) : string {
        p.name_at = int2(t.line, t.col)
        return text(p.lexer.flex, t)
    }
    rule("direct_declarator", "'(' declarator ')'")
    rule("direct_declarator", "direct_declarator '[' ']'")
    rule("direct_declarator", "direct_declarator '[' '*' ']'")
    rule("direct_declarator", "direct_declarator '[' STATIC type_qualifier_list assignment_expression ']'") <| $(name : string; static_kw : FlexToken) => name
    rule("direct_declarator", "direct_declarator '[' STATIC assignment_expression ']'") <| $(name : string; static_kw : FlexToken) => name
    rule("direct_declarator", "direct_declarator '[' type_qualifier_list '*' ']'")
    rule("direct_declarator", "direct_declarator '[' type_qualifier_list STATIC assignment_expression ']'") <| $(name : string; static_kw : FlexToken) => name
    rule("direct_declarator", "direct_declarator '[' type_qualifier_list assignment_expression ']'")
    rule("direct_declarator", "direct_declarator '[' type_qualifier_list ']'")
    rule("direct_declarator", "direct_declarator '[' assignment_expression ']'")
    rule("direct_declarator", "direct_declarator '(' parameter_type_list ')'") <| $(name : string) : string {
        p.lexer |> arm_params(false)
        return name
    }
    rule("direct_declarator", "direct_declarator '(' ')'") <| $(name : string) : string {
        p.lexer |> arm_params(false)
        return name
    }
    rule("direct_declarator", "direct_declarator '(' identifier_list ')'") <| $(name : string) : string {
        if (!p.lexer.nests[length(p.lexer.nests) - 1].own) {
            bison_refuse(p, NO_TYPES, 3)
        }
        p.own_ids <- p.idents
        p.own_outer = p.lexer |> outer_list()
        p.lexer |> arm_params(true)
        return name
    }
    rule("pointer", "'*' type_qualifier_list pointer")
    rule("pointer", "'*' type_qualifier_list")
    rule("pointer", "'*' pointer")
    rule("pointer", "'*'")
    rule("type_qualifier_list", "type_qualifier")
    rule("type_qualifier_list", "type_qualifier_list type_qualifier")
    rule("parameter_type_list", "parameter_list ',' ELLIPSIS")
    rule("parameter_type_list", "parameter_list")
    rule("parameter_list", "parameter_declaration")
    rule("parameter_list", "parameter_list ',' parameter_declaration")
    rule("parameter_declaration", "declaration_specifiers declarator") <| $(s : bool; name : string) {
        p.lexer |> declare_param(name)
        p |> close_specifiers()
    }
    rule("parameter_declaration", "declaration_specifiers abstract_declarator") <| $() {
        p |> close_specifiers()
    }
    rule("parameter_declaration", "declaration_specifiers") <| $() {
        p |> close_specifiers()
    }
    rule("identifier_list", "IDENTIFIER") <| $(t : FlexToken) {
        p |> read_ident(t)
    }
    rule("identifier_list", "identifier_list ',' IDENTIFIER") <| $(t : FlexToken) {
        p |> read_ident(t)
    }
    rule("type_name", "specifier_qualifier_list abstract_declarator")
    rule("type_name", "specifier_qualifier_list")
    rule("abstract_declarator", "pointer direct_abstract_declarator")
    rule("abstract_declarator", "pointer")
    rule("abstract_declarator", "direct_abstract_declarator")
    rule("direct_abstract_declarator", "'(' abstract_declarator ')'")
    rule("direct_abstract_declarator", "'[' ']'")
    rule("direct_abstract_declarator", "'[' '*' ']'")
    rule("direct_abstract_declarator", "'[' STATIC type_qualifier_list assignment_expression ']'")
    rule("direct_abstract_declarator", "'[' STATIC assignment_expression ']'")
    rule("direct_abstract_declarator", "'[' type_qualifier_list STATIC assignment_expression ']'")
    rule("direct_abstract_declarator", "'[' type_qualifier_list assignment_expression ']'")
    rule("direct_abstract_declarator", "'[' type_qualifier_list ']'")
    rule("direct_abstract_declarator", "'[' assignment_expression ']'")
    rule("direct_abstract_declarator", "direct_abstract_declarator '[' ']'")
    rule("direct_abstract_declarator", "direct_abstract_declarator '[' '*' ']'")
    rule("direct_abstract_declarator", "direct_abstract_declarator '[' STATIC type_qualifier_list assignment_expression ']'")
    rule("direct_abstract_declarator", "direct_abstract_declarator '[' STATIC assignment_expression ']'")
    rule("direct_abstract_declarator", "direct_abstract_declarator '[' type_qualifier_list assignment_expression ']'")
    rule("direct_abstract_declarator", "direct_abstract_declarator '[' type_qualifier_list STATIC assignment_expression ']'")
    rule("direct_abstract_declarator", "direct_abstract_declarator '[' type_qualifier_list ']'")
    rule("direct_abstract_declarator", "direct_abstract_declarator '[' assignment_expression ']'")
    rule("direct_abstract_declarator", "'(' ')'")
    rule("direct_abstract_declarator", "'(' parameter_type_list ')'")
    rule("direct_abstract_declarator", "direct_abstract_declarator '(' ')'")
    rule("direct_abstract_declarator", "direct_abstract_declarator '(' parameter_type_list ')'")
    rule("initializer", "'\{' initializer_list '\}'")
    rule("initializer", "'\{' initializer_list ',' '\}'")
    rule("initializer", "assignment_expression")
    rule("initializer_list", "designation initializer")
    rule("initializer_list", "initializer")
    rule("initializer_list", "initializer_list ',' designation initializer")
    rule("initializer_list", "initializer_list ',' initializer")
    rule("designation", "designator_list '='")
    rule("designator_list", "designator")
    rule("designator_list", "designator_list designator")
    rule("designator", "'[' constant_expression ']'")
    rule("designator", "'.' IDENTIFIER")
    rule("static_assert_declaration", "STATIC_ASSERT '(' constant_expression ',' STRING_LITERAL ')' ';'")
    rule("statement", "labeled_statement")
    rule("statement", "compound_statement")
    rule("statement", "expression_statement")
    rule("statement", "selection_statement")
    rule("statement", "iteration_statement")
    rule("statement", "jump_statement")
    rule("labeled_statement", "IDENTIFIER ':' statement")
    rule("labeled_statement", "CASE constant_expression ':' statement")
    rule("labeled_statement", "DEFAULT ':' statement")
    rule("compound_statement", "'\{' '\}'") <| $() {
        p.lexer |> close_block()
    }
    rule("compound_statement", "'\{' block_item_list '\}'") <| $() {
        p.lexer |> close_block()
    }
    rule("block_item_list", "block_item")
    rule("block_item_list", "block_item_list block_item")
    rule("block_item", "declaration")
    rule("block_item", "statement")
    rule("expression_statement", "';'")
    rule("expression_statement", "expression ';'")
    rule("selection_statement", "IF '(' expression ')' statement ELSE statement") <| $() {
        p.lexer |> close_statement()
    }
    rule("selection_statement", "IF '(' expression ')' statement") <| $() {
        p.lexer |> close_statement()
    }
    rule("selection_statement", "SWITCH '(' expression ')' statement") <| $() {
        p.lexer |> close_statement()
    }
    rule("iteration_statement", "WHILE '(' expression ')' statement") <| $() {
        p.lexer |> close_statement()
    }
    rule("iteration_statement", "DO statement WHILE '(' expression ')' ';'") <| $() {
        p.lexer |> close_scope(SCOPE_COND)
    }
    rule("iteration_statement", "FOR '(' expression_statement expression_statement ')' statement") <| $() {
        p.lexer |> close_statement()
    }
    rule("iteration_statement", "FOR '(' expression_statement expression_statement expression ')' statement") <| $() {
        p.lexer |> close_statement()
    }
    rule("iteration_statement", "FOR '(' declaration expression_statement ')' statement") <| $() {
        p.lexer |> close_statement()
    }
    rule("iteration_statement", "FOR '(' declaration expression_statement expression ')' statement") <| $() {
        p.lexer |> close_statement()
    }
    rule("jump_statement", "GOTO IDENTIFIER ';'")
    rule("jump_statement", "CONTINUE ';'")
    rule("jump_statement", "BREAK ';'")
    rule("jump_statement", "RETURN ';'")
    rule("jump_statement", "RETURN expression ';'")
    rule("translation_unit", "external_declaration") <| $() => 1
    rule("translation_unit", "translation_unit external_declaration") <| $(n : int) => n + 1
    rule("external_declaration", "function_definition")
    rule("external_declaration", "declaration")
    rule("function_definition", "declaration_specifiers declarator declaration_list compound_statement") <| $() {
        let no = p |> knr_undeclared()
        bison_refuse(p, no.text, no.at.x, no.at.y) if (!empty(no.text))
        p |> close_specifiers()
    }
    rule("function_definition", "declaration_specifiers declarator compound_statement") <| $() {
        let no = p |> knr_undeclared()
        bison_refuse(p, no.text, no.at.x, no.at.y) if (!empty(no.text))
        p |> close_specifiers()
    }
    rule("declaration_list", "declaration") <| $() {
        bison_refuse(p, "expected ';' after top level declarator", p.head_end.x, p.head_end.y) if (!p.knr_list)
    }
    rule("declaration_list", "declaration_list declaration")
    root("translation_unit")
}

//! Parse the preprocessed C source `src` (`file` names it in the error); `__builtin_va_list` is a
//! typedef name from the start, as GCC's headers assume.
def parse_c11(src : string; file : string = "") : C11Result {
    var p : C11Parser
    return c11_run(p, src, file)
}

//! `parse_c11`, and every word the parser took with the kind it took it as.
def parse_c11_words(src : string; file : string = "") : tuple<res : C11Result; words : array<C11Word>> {
    var p : C11Parser
    p.lexer.record = true
    let res = c11_run(p, src, file)
    return <- (res = res, words <- p.lexer.words)
}

def private c11_run(var p : C11Parser; src, file : string) : C11Result {
    flex_open(p.lexer.flex, src, file)
    p.lexer.file = file
    p.lexer.nests |> push(C11Nest())
    c_typedef(p.lexer.flex.syms, "__builtin_va_list")
    let decls = c11_parse(p)
    return C11Result(accepted = !p.failed, decls = decls, typedefs = p.typedefs, err = p.err)
}

//! How many tokens the parser reads from `src`: the stream of `c11_tokens`.
def c11_token_count(src : string) : int {
    var lx : FlexLexer
    flex_open(lx, src)
    var n = 0
    while (c11_tokens(lx)) {
        n++
    }
    return n
}
