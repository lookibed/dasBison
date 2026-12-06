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
}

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
    scopes : array<int>             //!< per open scope: the length of `undo` when it opened
    undo : array<int2>              //!< a symbol and its kind before a scope changed it
    params : array<string>          //!< the names of the parameter lists being read
    pending : array<string>         //!< the parameters the next `{` declares
    armed : bool                    //!< `pending` is waiting for a function body
    knr : bool                      //!< `pending` is an identifier list: its declarations keep it
    held : array<string>            //!< an own list's names on their way out to the file level
    held_knr : bool
    held_at : int                   //!< the parenthesis level `held` waits in, 0 when none
    closed_list : bool              //!< the token before is the `)` of a file-level declarator's list
    last : int                      //!< the kind of the token handed out last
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

def private open_scope(var lx : C11Lexer) {
    lx.scopes |> push(length(lx.undo))
}

//! every kind the innermost scope changed goes back
def private close_scope(var lx : C11Lexer) {
    let mark = lx.scopes[length(lx.scopes) - 1]
    lx.scopes |> pop()
    while (length(lx.undo) > mark) {
        let u = lx.undo[length(lx.undo) - 1]
        set_symbol_kind(lx.flex.syms, u.x, u.y)
        lx.undo |> pop()
    }
}

//! a type specifier was read: a typedef name at this level now names a declarator
def private saw_type(var lx : C11Lexer) {
    lx.nests[length(lx.nests) - 1].typed = true
}

//! a compound statement is done: its scope closes, and the level it sat in reads names afresh
def private close_block(var lx : C11Lexer) {
    lx |> close_scope()
    lx.nests[length(lx.nests) - 1].typed = false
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
        lx |> open_scope()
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

//! the own list's names reach `level`: at the file level they wait for a body (an identifier list's
//! through the K&R declarations too, after which a typedef name starts a declaration); a block or
//! struct body has no function definition; a parenthesis holds them until it closes
def private hold_at(var lx : C11Lexer; level : int) {
    lx.held_at = 0
    if (level == 0) {
        lx.pending := lx.held
        lx.armed = true
        lx.knr = lx.held_knr
        if (lx.knr) {
            lx.nests[0].typed = false
        }
    } elif (lx.nests[level].paren) {
        lx.held_at = level
    }
}

//! a declaration ended: a parameter list it read waits for no body, a K&R one excepted
def private end_declaration(var p : C11Parser) {
    p |> close_specifiers()
    p.lexer.armed = p.lexer.armed && p.lexer.knr
}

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

//! extend the string literal in `lx.tok` over the string literals right after it
def private join_strings(var lx : FlexLexer) {
    while (true) {
        let tok = lx.tok
        let pos = lx.pos
        let line = lx.line
        let col = lx.col
        let cond = lx.cond
        if (c_next(lx) && lx.tok.kind == int(CTok.STRING_LITERAL)) {
            let next = lx.tok
            lx.tok = tok
            lx.tok.len = next.start + next.len - tok.start
            continue
        }
        lx.tok = tok
        lx.pos = pos
        lx.line = line
        lx.col = col
        lx.cond = cond
        lx.failed = false
        lx.emitted = true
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

//! the kind of the word `tok` as the scopes have it now: a typedef name is an identifier where a
//! declarator's name, a tag, a member or a label stands
def c11_word_kind(lx : C11Lexer; tok : FlexToken) : int {
    return tok.kind if (!is_word(tok.kind))
    let kind = symbol_kind(lx.flex.syms, tok.sym)
    return kind if (kind != int(CTok.TYPEDEF_NAME))
    let b = lx.before
    let named = (lx.nests[length(lx.nests) - 1].typed || b == int(CTok.STRUCT) || b == int(CTok.UNION)
        || b == int(CTok.ENUM) || b == '.' || b == int(CTok.PTR_OP) || b == int(CTok.GOTO))
    return named ? int(CTok.IDENTIFIER) : kind
}

//! the effects of the token the parser is done with, once every action it was held for ran: a `)`
//! closes its level (and a parameter list's scope), a `;` ends the level's declarator names
def private settle(var lx : C11Lexer) {
    lx.closed_list = false
    if (lx.last == ')') {
        let level = length(lx.nests) - 1
        let n = lx.nests[level]
        lx.nests |> pop()
        if (n.scoped) {
            lx |> close_scope()
        }
        lx.params |> resize(n.names)
        lx.nests[level - 1].tail = n.tail && !n.list
        lx.closed_list = n.list && level == 1
        if (lx.held_at == level) {
            if (n.list) {
                lx.held_at = 0
            } else {
                lx |> hold_at(level - 1)
            }
        }
    } elif (lx.last == ';') {
        lx.nests[length(lx.nests) - 1].typed = false
    }
}

//! the effects of a token as it is read: `(` opens a level, the scope of an if, switch, while or
//! for with it; `{` opens a level and a scope that declares a waiting parameter list, an
//! enumerator list's level reading every name as an identifier; `}` closes its level; `,` in
//! parentheses ends the level's declarator names
def private enter(var lx : C11Lexer) {
    let k = lx.tok.kind
    let b = lx.before
    if (k != '(' && k != ')') {
        lx.nests[length(lx.nests) - 1].tail = k == int(CTok.IDENTIFIER)
    }
    if (k == '(') {
        let own = lx.nests[length(lx.nests) - 1].tail
        lx.nests |> push(C11Nest(paren = true, names = length(lx.params), own = own, list = own || b == ')'))
        if (b == int(CTok.IF) || b == int(CTok.SWITCH) || b == int(CTok.WHILE) || b == int(CTok.FOR)) {
            lx |> open_scope()
        }
    } elif (k == '{') {
        let in_enum = b == int(CTok.ENUM) || (b == int(CTok.IDENTIFIER) && lx.before2 == int(CTok.ENUM))
        lx.nests |> push(C11Nest(typed = in_enum, names = length(lx.params)))
        return if (in_enum)
        lx |> open_scope()
        if (lx.armed && length(lx.nests) == 2 && (lx.closed_list || (lx.knr && b == ';'))) {
            for (name in lx.pending) {
                lx |> declare_kind(name, int(CTok.IDENTIFIER))
            }
            lx.armed = false
            lx.knr = false
        }
    } elif (k == '}') {
        lx.nests |> pop()
    } elif (k == ',' && lx.nests[length(lx.nests) - 1].paren) {
        lx.nests[length(lx.nests) - 1].typed = false
    }
}

//! The parser's scan: `c11_tokens`, each word classified by `c11_word_kind`.
def c11_scan(var lx : C11Lexer) : bool {
    lx |> settle()
    lx.before2 = lx.before
    lx.before = lx.last
    if (!c11_tokens(lx.flex)) {
        lx.failed = lx.flex.failed
        lx.err = lx.flex.err
        lx.line = lx.flex.line
        lx.col = lx.flex.col
        lx.last = -1
        return false
    }
    lx.tok = lx.flex.tok
    lx.tok.kind = c11_word_kind(lx, lx.tok)
    lx.line = lx.flex.line
    lx.col = lx.flex.col
    lx.last = lx.tok.kind
    if (lx.record && is_word(lx.tok.kind)) {
        lx.words |> push(C11Word(text = text(lx.flex, lx.tok), kind = lx.tok.kind))
    }
    lx |> enter()
    return true
}

//! The reclassify hook: the held token's kind once an action changed the scopes.
def c11_reclassify(var p : C11Parser) : int {
    let kind = c11_word_kind(p.lexer, p.lexer.tok)
    if (p.lexer.record && is_word(kind)) {
        p.lexer.words[length(p.lexer.words) - 1].kind = kind
    }
    return kind
}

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
    rule("enumeration_constant", "IDENTIFIER") <| $(t : FlexToken) {
        p.lexer |> declare_kind(text(p.lexer.flex, t), int(CTok.IDENTIFIER))
    }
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
    rule("postfix_expression", "'(' type_name ')' '\{' initializer_list '\}'") <| $() {
        p.lexer |> close_scope()
    }
    rule("postfix_expression", "'(' type_name ')' '\{' initializer_list ',' '\}'") <| $() {
        p.lexer |> close_scope()
    }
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
        p |> end_declaration()
    }
    rule("declaration", "declaration_specifiers init_declarator_list ';'") <| $() {
        p |> end_declaration()
    }
    rule("declaration", "static_assert_declaration")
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
    rule("init_declarator", "declarator '=' initializer") <| $(name : string) {
        p |> declare_name(name)
    }
    rule("init_declarator", "declarator") <| $(name : string) {
        p |> declare_name(name)
    }
    rule("storage_class_specifier", "TYPEDEF") <| $() => true
    rule("storage_class_specifier", "EXTERN") <| $() => false
    rule("storage_class_specifier", "STATIC") <| $() => false
    rule("storage_class_specifier", "THREAD_LOCAL") <| $() => false
    rule("storage_class_specifier", "AUTO") <| $() => false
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
        p.lexer |> saw_type()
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
    rule("struct_or_union_specifier", "struct_or_union '\{' struct_declaration_list '\}'") <| $() {
        p.lexer |> close_scope()
    }
    rule("struct_or_union_specifier", "struct_or_union IDENTIFIER '\{' struct_declaration_list '\}'") <| $() {
        p.lexer |> close_scope()
    }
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
    rule("struct_declarator", "declarator ':' constant_expression")
    rule("struct_declarator", "declarator")
    rule("enum_specifier", "ENUM '\{' enumerator_list '\}'")
    rule("enum_specifier", "ENUM '\{' enumerator_list ',' '\}'")
    rule("enum_specifier", "ENUM IDENTIFIER '\{' enumerator_list '\}'")
    rule("enum_specifier", "ENUM IDENTIFIER '\{' enumerator_list ',' '\}'")
    rule("enum_specifier", "ENUM IDENTIFIER")
    rule("enumerator_list", "enumerator")
    rule("enumerator_list", "enumerator_list ',' enumerator")
    rule("enumerator", "enumeration_constant '=' constant_expression")
    rule("enumerator", "enumeration_constant")
    rule("atomic_type_specifier", "ATOMIC '(' type_name ')'")
    rule("type_qualifier", "CONST")
    rule("type_qualifier", "RESTRICT")
    rule("type_qualifier", "VOLATILE")
    rule("type_qualifier", "ATOMIC")
    rule("function_specifier", "INLINE")
    rule("function_specifier", "NORETURN")
    rule("alignment_specifier", "ALIGNAS '(' type_name ')'")
    rule("alignment_specifier", "ALIGNAS '(' constant_expression ')'")
    rule("declarator", "pointer direct_declarator")
    rule("declarator", "direct_declarator") <| $(name : string) => name
    rule("direct_declarator", "IDENTIFIER") <| $(t : FlexToken) => text(p.lexer.flex, t)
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
        p.lexer |> declare_param(text(p.lexer.flex, t))
    }
    rule("identifier_list", "identifier_list ',' IDENTIFIER") <| $(t : FlexToken) {
        p.lexer |> declare_param(text(p.lexer.flex, t))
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
    rule("initializer", "'\{' initializer_list '\}'") <| $() {
        p.lexer |> close_scope()
    }
    rule("initializer", "'\{' initializer_list ',' '\}'") <| $() {
        p.lexer |> close_scope()
    }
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
        p.lexer |> close_scope()
    }
    rule("selection_statement", "IF '(' expression ')' statement") <| $() {
        p.lexer |> close_scope()
    }
    rule("selection_statement", "SWITCH '(' expression ')' statement") <| $() {
        p.lexer |> close_scope()
    }
    rule("iteration_statement", "WHILE '(' expression ')' statement") <| $() {
        p.lexer |> close_scope()
    }
    rule("iteration_statement", "DO statement WHILE '(' expression ')' ';'") <| $() {
        p.lexer |> close_scope()
    }
    rule("iteration_statement", "FOR '(' expression_statement expression_statement ')' statement") <| $() {
        p.lexer |> close_scope()
    }
    rule("iteration_statement", "FOR '(' expression_statement expression_statement expression ')' statement") <| $() {
        p.lexer |> close_scope()
    }
    rule("iteration_statement", "FOR '(' declaration expression_statement ')' statement") <| $() {
        p.lexer |> close_scope()
    }
    rule("iteration_statement", "FOR '(' declaration expression_statement expression ')' statement") <| $() {
        p.lexer |> close_scope()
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
        p |> close_specifiers()
    }
    rule("function_definition", "declaration_specifiers declarator compound_statement") <| $() {
        p |> close_specifiers()
    }
    rule("declaration_list", "declaration")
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
