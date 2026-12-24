options gen2
options indenting = 4
options strict_smart_pointers = true
options no_unused_block_arguments = false
options no_unused_function_arguments = false

module bison_macro shared public

require daslib/ast_boost
require daslib/templates_boost
require math
require daslib/strings_boost

require bison/lalr
require bison/core_tables
require bison/prec
require bison/grammar_text
require bison/bison_parser public
require bison/bison_reader public

// `[bison(tokens = Enum, lexer = scan)]` on `def name(var p : Parser) : T { rule(...) ... }` - or a
// parser struct of another lexer with the same field names - reads the grammar at compile time,
// builds and resolves its LALR(1) tables, stores them as private module globals, turns every
// action into a private function and rewrites the body into the driver.

//! One `rule(...)` call: its text, its action block (null for none) and what the action yields.
struct private BisonRule {
    site : Expression const?
    lhs : string
    rhs : string
    action : ExprBlock?             //!< the action's block, null when the rule has none
    yields : bool                   //!< the action returns a value
    refuses : bool                  //!< the action calls `bison_refuse`
    named : array<bool>             //!< per argument of the action: its body names it
}

struct private BisonSpec {
    func_name : string
    tables : string                 //!< the prefix of the table globals and action functions the driver uses: `func_name`, or the annotated function's for a `counted` twin
    param : string
    rules : array<BisonRule>
    precs : array<TextPrec>
    prec_sites : array<Expression const?>
    root : string
    err : string
    err_site : Expression const?
    reclassify : string             //!< the `reclassify` hook's name, "" when absent
    on_error : string               //!< the `on_error` hook's name, "" when absent
    state_items : string            //!< the global of every state's kernel items in words, "" when not asked
    refuses : bool                  //!< some action calls `bison_refuse`
    positions : bool                //!< the driver keeps a position per stack entry: some action refuses, or `positions = true`
    hook_positions : bool           //!< the refusal record carries the read-time positions: the position stack and an `on_error` hook, unless `positions = false`
    stacks : array<string>          //!< the driver's stacks, each kept between parses in a field of the context `<func>`Stacks`
    room : array<string>            //!< the value stacks in the shift's room (`room_stacks`)
    stack_reserve : int             //!< the capacity every stack is reserved to when the context is made, 0 when not asked
    counters : bool                 //!< `counters = true`: the driver adds up `BisonCount` in its context's `counts`
    end_before : bool               //!< `end_before = true`: a token the end of input can stand for ends the parse before it
    kind_count : int                //!< one past the largest kind of the token enum
    chains : bool                   //!< some state takes a free unit's reduce: the driver runs held-token unit chains (`unit_chain`)
}

//! with `counters = true`, the statement that adds one to counter `c` of the parse context, at `at`; none
//! otherwise, so the driver of a grammar without counters is the one it would be without the option.
//! A driver tick takes no `at`: the template it is spliced into gives it the template's position.
[arch(at="../ARCHITECTURE_STACKS.md#op-counters")]
def private tick(spec : BisonSpec; c : BisonCount; at : LineInfo = LineInfo()) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (!spec.counters)
    var counts = new ExprField(at = at, value = var_node("bison`s", at), name := "counts")
    var cell = new ExprAt(at = at, subexpr = counts, index = new ExprConstInt(at = at, value = int(c)))
    var inc : ExpressionPtr = new ExprOp1(at = at, op := "++", subexpr = cell)
    return <- [inc]
}

//! the write of `value` into slot `index` of the kept stack `stack`, in place; a slot past the
//! stack's length grows it first, the cold path (`bison_grow`). With `move` the value is moved in.
//! Slot 0, a parse's start, is past the length only of an empty stack.
[arch(at="../ARCHITECTURE_STACKS.md#stack-tops")]
def private slot_write(spec : BisonSpec; stack : string; index : ExpressionPtr; var value : ExpressionPtr; move : bool) : array<ExpressionPtr> {
    let at = value.at
    let first = index is ExprConstInt && (index as ExprConstInt).value == 0
    var past : ExpressionPtr
    if (first) {
        past = call_node("$::empty", [var_node(stack, at)], at)
    } else {
        past = new ExprOp2(at = at, op := ">=", left = clone_expression(index),
                           right = call_node("$::length", [var_node(stack, at)], at))
    }
    var grow = new ExprBlock(at = at)
    grow.list |> append_all <| tick(spec, BisonCount.stack_grows, at)
    grow.list |> push <| call_node("bison_parser::bison_grow", [var_node(stack, at), clone_expression(index)], at)
    var keep : ExpressionPtr
    if (move) {
        var other = new ExprBlock(at = at)
        other.list |> push <| drop_value(new ExprAt(at = at, subexpr = var_node(stack, at), index = clone_expression(index)))
        keep = other
    }
    var target = new ExprAt(at = at, subexpr = var_node(stack, at), index = clone_expression(index))
    var write : ExpressionPtr
    if (move) {
        write = new ExprMove(at = at, op := "<-", left = target, right = value)
    } else {
        write = new ExprCopy(at = at, op := "=", left = target, right = value)
    }
    var gate : ExpressionPtr = new ExprIfThenElse(at = at, cond = past, if_true = grow, if_false = keep)
    return <- [gate, write]
}

//! the stacks a shift writes in slot `sp`: the state and token stacks, with positions the position stack
def private shift_stacks(spec : BisonSpec) : array<string> => <- spec.positions ? ["bison`states", "bison`toks", "bison`at"] : ["bison`states", "bison`toks"]

//! the stacks a reduce keeps the read-time states in: `saved`, with the hook's read-time positions `saved_at`
def private keep_stacks(spec : BisonSpec) : array<string> => <- spec.hook_positions ? ["bison`saved", "bison`saved_at"] : ["bison`saved"]

//! the name of the cold function that grows the room's stacks and answers the room
def private room_grow_name(spec : BisonSpec) : string => "{spec.func_name}`bison`room_grow"

//! the cold function `room_grow_name`: every stack of the room - the shift's and `spec.room` - whose
//! length slot `bison`i` is past grown (`bison_grow`), then the shortest of their lengths, each one,
//! kept in the context's `bison`room` field and answered: a panic between two grows leaves the stacks
//! unequal and the field at its last value. One function per driver, so the room's terms are emitted
//! once, not at every gate
[arch(at="../ARCHITECTURE_STACKS.md#stack-tops")]
def private add_room_grow(spec : BisonSpec; at : LineInfo; var errors : das_string) : bool {
    var blk = new ExprBlock(at = at)
    let index = var_node("bison`i", at)
    var stacks <- shift_stacks(spec)
    stacks |> push_from(keep_stacks(spec), spec.room)
    for (stack in stacks) {
        var gate <- slot_write(spec, stack, index, new ExprConstInt(at = at, value = 0), false)
        blk.list |> push(gate[0])
    }
    blk.list |> push <| local_node("bison`room", call_node("$::length", [var_node("bison`states", at)], at), false, false, at)
    for (i, stack in count(), stacks) {
        continue if (i == 0)
        blk.list |> push <| room_less(stack, at)
    }
    blk.list |> push <| new ExprCopy(at = at, op := "=", left = room_field(at), right = var_node("bison`room", at))
    blk.list |> push <| new ExprReturn(at = at, subexpr = var_node("bison`room", at))
    var fn <- new Function(at = at, atDecl = at, name := room_grow_name(spec), flags = FunctionFlags.privateFunction)
    var ctx <- new Variable(at = at, name := "bison`s", _type <- context_type(spec, at))
    ctx.flags.generated = true
    fn.arguments |> emplace(ctx)
    var idx <- new Variable(at = at, name := "bison`i", _type <- new TypeDecl(at = at, baseType = Type.tInt))
    idx.flags.generated = true
    fn.arguments |> emplace(idx)
    fn.result = new TypeDecl(at = at, baseType = Type.tInt)
    var body : ExpressionPtr = blk
    stack_fields(spec, body)
    force_generated(body, true)
    fn.body = body
    fn |> append_annotation("$", "cold_path")
    if (!(compiling_module() |> add_function(fn))) {
        errors := "can't add the function {room_grow_name(spec)}"
        return false
    }
    return true
}

//! the context's field `bison`room`: the room the cold function answered last, after all its grows
def private room_field(at : LineInfo) : ExpressionPtr => new ExprField(at = at, value = var_node("bison`s", at), name := "bison`room")

//! `bison`room` set at a parse's start from the context's field, one read: the field is written only at
//! the end of the cold function, after every grow, and stacks only grow, so it is at most every room
//! stack's length; a new context holds 0
def private room_set(at : LineInfo) : array<ExpressionPtr> {
    var set : ExpressionPtr = new ExprCopy(at = at, op := "=", left = var_node("bison`room", at), right = room_field(at))
    return <- [set]
}

//! `bison`room` lowered to the length of `stack` when that is shorter
def private room_less(stack : string; at : LineInfo) : ExpressionPtr {
    var len = call_node("$::length", [var_node(stack, at)], at)
    var less = new ExprOp2(at = at, op := "<", left = clone_expression(len), right = var_node("bison`room", at))
    var set = new ExprCopy(at = at, op := "=", left = var_node("bison`room", at), right = len)
    return new ExprIfThenElse(at = at, cond = less, if_true = set)
}

//! the one guard of the writes in slot `index` of the room's stacks: `bison`room`, the shortest of
//! their lengths, a local set at every parse's start; past it, the cold function `room_grow_name`
//! grows each room stack the slot is past - a reduce's too, the token stack among them - and answers
//! the room again
[arch(at="../ARCHITECTURE_STACKS.md#stack-tops")]
def private room_gate(spec : BisonSpec; index : ExpressionPtr) : ExpressionPtr {
    let at = index.at
    var grow = new ExprBlock(at = at)
    grow.list |> append_all <| tick(spec, BisonCount.room_resets, at)
    var call = call_node(room_grow_name(spec), [var_node("bison`s", at), clone_expression(index)], at)
    grow.list |> push <| new ExprCopy(at = at, op := "=", left = var_node("bison`room", at), right = call)
    var past = new ExprOp2(at = at, op := ">=", left = clone_expression(index), right = var_node("bison`room", at))
    return new ExprIfThenElse(at = at, cond = past, if_true = grow)
}

//! the write of `value` into slot `index` of `stack` with no guard: a slot `room_gate` holds
def private slot_store(stack : string; index : ExpressionPtr; var value : ExpressionPtr) : ExpressionPtr {
    let at = value.at
    var target = new ExprAt(at = at, subexpr = var_node(stack, at), index = clone_expression(index))
    return new ExprCopy(at = at, op := "=", left = target, right = value)
}

//! the move of `value` into slot `index` of the value stack `stack` with no guard, what the slot held
//! finalized first: a slot the reduce has read already, so within the stack's length
def private slot_move(stack : string; index : ExpressionPtr; var value : ExpressionPtr) : array<ExpressionPtr> {
    let at = value.at
    var drop = drop_value(new ExprAt(at = at, subexpr = var_node(stack, at), index = clone_expression(index)))
    var target = new ExprAt(at = at, subexpr = var_node(stack, at), index = clone_expression(index))
    var write : ExpressionPtr = new ExprMove(at = at, op := "<-", left = target, right = value)
    return <- [drop, write]
}

//! the write of production `i`'s value into slot `bison`depth` of `stack`: unguarded when the stack
//! is in the room (`room_stacks`) or the reduce reads a slot of that stack at or above it (`read_own`),
//! guarded otherwise
[arch(at="../ARCHITECTURE_STACKS.md#stack-tops")]
def private value_write(spec : BisonSpec; stack : string; read_own : bool; var value : ExpressionPtr) : array<ExpressionPtr> {
    let at = value.at
    return <- slot_move(stack, var_node("bison`depth", at), value) if (read_own || find_index(spec.room, stack) >= 0)
    return <- slot_write(spec, stack, var_node("bison`depth", at), value, true)
}

//! a read of the variable `name`, as one node
def private var_node(name : string; at : LineInfo) : ExpressionPtr => new ExprVar(at = at, name := name)

//! a call of `name` on `args`, as one node
def private call_node(name : string; var args : array<ExpressionPtr>; at : LineInfo) : ExpressionPtr {
    var call = new ExprCall(at = at, name := name)
    for (a in args) {
        call.arguments |> push(a)
    }
    return call
}

//! the finalization of the value `value` names (`bison_drop_value`), for a type that cannot be
//! copied and whose delete frees only what the value owns; no statement survives inference for any
//! other type
[arch(at="../ARCHITECTURE_STACKS.md#value-drops")]
def private drop_value(value : ExpressionPtr) : ExpressionPtr {
    let at = value.at
    var copies = new ExprOp1(at = at, op := "!", subexpr = new ExprTypeInfo(at = at, trait := "can_copy", subexpr = clone_expression(value)))
    var owns = new ExprTypeInfo(at = at, trait := "is_safe_to_delete", subexpr = clone_expression(value))
    var free = new ExprBlock(at = at)
    free.list |> push <| call_node("bison_parser::bison_drop_value", [clone_expression(value)], at)
    var gate = new ExprIfThenElse(at = at, cond = new ExprOp2(at = at, op := "&&", left = copies, right = owns), if_true = free)
    gate.if_flags.isStatic = true
    return gate
}

//! a failure the compile reports at the call it belongs to; the first one wins
def private fail_at(var spec : BisonSpec; msg : string; site : Expression const?) {
    if (empty(spec.err)) {
        spec.err = msg
        spec.err_site = site
    }
}

//! counts the `return <value>` statements of a block outside the blocks and lambdas nested in it
class private ReturnScan : AstVisitor {
    depth : int
    values : int
    def override preVisitExprMakeBlock(expr : ExprMakeBlock?) {
        depth++
    }
    def override visitExprMakeBlock(var expr : ExprMakeBlock?) : ExpressionPtr {
        depth--
        return expr
    }
    def override visitExprReturn(var expr : ExprReturn?) : ExpressionPtr {
        if (depth == 0 && expr.subexpr != null) {
            values++
        }
        return expr
    }
}

//! whether an action yields a value: its declared result type, else a `return <value>` in it
def private block_yields(var blk : ExprBlock?) : bool {
    if (blk.returnType != null && !blk.returnType.isAuto) {
        return !blk.returnType.isVoid
    }
    var scan = new ReturnScan()
    make_visitor(*scan) $(adapter) {
        for (s in blk.list) {
            visit_expression(s, adapter)
        }
    }
    let yields = scan.values > 0
    unsafe {
        delete scan
    }
    return yields
}

//! whether `e` is a call of `bison_refuse`, positional or named, or of the `bison`refuse` it is
//! renamed to - the spelling `RefuseRename` meets when it leaves a block whose calls it renamed
def private is_refusal(e : Expression const?) : bool {
    var name = ""
    if (e is ExprCall) {
        name = string((e as ExprCall).name)
    } elif (e is ExprNamedCall) {
        name = string((e as ExprNamedCall).name)
    }
    return name == "bison_refuse" || ends_with(name, "::bison_refuse") || ends_with(name, "bison`refuse")
}

//! the calls of `bison_refuse` in an action: their number, the first in a block or lambda nested in
//! it, the first of the action itself that is not a statement in a block's list
class private RefuseScan : AstVisitor {
    depth : int
    found : int
    nested : Expression const?
    loose : Expression const?
    statements : array<Expression const?>
    def override preVisitExprMakeBlock(expr : ExprMakeBlock?) {
        depth++
    }
    def override visitExprMakeBlock(var expr : ExprMakeBlock?) : ExpressionPtr {
        depth--
        return expr
    }
    def override preVisitExprCall(expr : ExprCall?) {
        take_call(expr)
    }
    def override preVisitExprNamedCall(expr : ExprNamedCall?) {
        take_call(expr)
    }
    def take_call(expr : Expression const?) {
        return if (!is_refusal(expr))
        found++
        if (depth > 0) {
            if (nested == null) {
                nested = expr
            }
        } elif (loose == null && find_index(statements, expr) < 0) {
            loose = expr
        }
    }
    def override preVisitExprBlock(blk : ExprBlock?) {
        return if (depth > 0)
        take_statements(blk.list)
    }
    def take_statements(list : dasvector`ptr`Expression) {
        for (s in list) {
            statements |> push(s) if (is_refusal(s))
        }
    }
}

//! renames every `bison_refuse` call of an action's body to `bison`refuse`, the spelling a call
//! outside an action does not reach, and puts `leave` - a return from the action - after each
class private RefuseRename : AstVisitor {
    leave : ExpressionPtr
    def override visitExprCall(var expr : ExprCall?) : ExpressionPtr {
        if (is_refusal(expr)) {
            expr.name := "bison_parser::bison`refuse"
        }
        return expr
    }
    def override visitExprNamedCall(var expr : ExprNamedCall?) : ExpressionPtr {
        if (is_refusal(expr)) {
            expr.name := "bison_parser::bison`refuse"
        }
        return expr
    }
    def override visitExprBlock(var blk : ExprBlock?) : ExpressionPtr {
        if (leave != null) {
            leave_after_refusals(blk.list, leave)
        }
        return blk
    }
}

//! `list` with a clone of `leave` after every statement that refuses
def private leave_after_refusals(var list : dasvector`ptr`Expression; leave : ExpressionPtr) {
    var refusals = 0
    for (s in list) {
        refusals += is_refusal(s) ? 1 : 0
    }
    return if (refusals == 0)
    var stmts : array<ExpressionPtr>
    stmts |> reserve(length(list) + refusals)
    for (s in list) {
        stmts |> push(s)
        stmts |> push(clone_expression(leave)) if (is_refusal(s))
    }
    list |> clear()
    for (s in stmts) {
        list |> push(s)
    }
}

//! renames the refusals of an action's body to `bison`refuse`; with `leave`, each is followed by it
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def private rename_refusals(var blk : ExprBlock?; var leave : ExpressionPtr) {
    var scan = new RefuseRename(leave = leave)
    make_visitor(*scan) $(adapter) {
        for (s in blk.list) {
            visit_expression(s, adapter)
        }
    }
    unsafe {
        delete scan
    }
    leave_after_refusals(blk.list, leave) if (leave != null)
}

//! whether an action can refuse the parse: it calls `bison_refuse` itself. A call in a block or
//! lambda nested in the action, or one that is not a statement in a block's list (an argument, a
//! returned value, a call in a `finally`), fails the compile at the call: the return that leaves
//! the action at the call would leave only the nested block, or has no place to stand
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def private block_refuses(var spec : BisonSpec; var blk : ExprBlock?) : bool {
    var scan = new RefuseScan()
    scan->take_statements(blk.list)
    make_visitor(*scan) $(adapter) {
        for (s in blk.list) {
            visit_expression(s, adapter)
        }
        for (s in blk.finalList) {
            visit_expression(s, adapter)
        }
    }
    if (scan.nested != null) {
        fail_at(spec, "bison_refuse must be called in the rule's action itself, not in a block, lambda, generator or match arm inside it: it leaves the action at once", scan.nested)
    } elif (scan.loose != null) {
        fail_at(spec, "bison_refuse must be a statement of its own in the rule's action, outside a finally block: it leaves the action at once", scan.loose)
    }
    let refuses = scan.found > 0
    unsafe {
        delete scan
    }
    return refuses
}

def private const_string(e : Expression const?) : tuple<ok : bool; value : string> {
    return (ok = false, value = "") if (!(e is ExprConstString))
    return (ok = true, value = string((e as ExprConstString).value))
}

//! the names of the variables the code it visits reads
class private NameScan : AstVisitor {
    names : table<string>
    def override preVisitExprVar(expr : ExprVar?) {
        names |> insert(string(expr.name))
    }
}

//! per argument of `blk`, whether its body names it; an argument no statement names is not loaded
//! from its slot and not passed to the action
[arch(at="../ARCHITECTURE_STACKS.md#value-slots")]
def private named_arguments(var blk : ExprBlock?) : array<bool> {
    var scan = new NameScan()
    make_visitor(*scan) $(adapter) {
        for (s in blk.list) {
            visit_expression(s, adapter)
        }
        for (s in blk.finalList) {
            visit_expression(s, adapter)
        }
    }
    var named <- [for (a in blk.arguments); key_exists(scan.names, string(a.name))]
    unsafe {
        delete scan
    }
    return <- named
}

def private collect_rule(var spec : BisonSpec; call : ExprCall?) {
    let nargs = length(call.arguments)
    let lhs = nargs >= 2 ? const_string(call.arguments[0]) : (ok = false, value = "")
    let rhs = nargs >= 2 ? const_string(call.arguments[1]) : (ok = false, value = "")
    let has_block = nargs == 3 && call.arguments[2] is ExprMakeBlock
    if (!lhs.ok || !rhs.ok || (nargs == 3 && !has_block) || nargs > 3) {
        fail_at(spec, "rule(\"lhs\", \"rhs\") or rule(\"lhs\", \"rhs\") <| $(values) \{ action \} expected", call)
        return
    }
    var r = BisonRule(site = call, lhs = lhs.value, rhs = rhs.value)
    if (has_block) {
        r.action = call.arguments[2] |> unquote_block
        r.yields = block_yields(r.action)
        r.refuses = block_refuses(spec, r.action)
        r.named <- named_arguments(r.action)
        spec.refuses ||= r.refuses
    }
    spec.rules |> emplace(r)
}

def private collect_prec(var spec : BisonSpec; call : ExprCall?) {
    var pl : TextPrec
    pl.assoc = call.name == "prec_left" ? PrecAssoc.left : (call.name == "prec_right" ? PrecAssoc.right : PrecAssoc.nonassoc)
    for (a in call.arguments) {
        let s = const_string(a)
        if (!s.ok) {
            fail_at(spec, "{call.name} takes token names as strings", call)
            return
        }
        pl.names |> push(s.value)
    }
    spec.precs |> emplace(pl)
    spec.prec_sites |> push(call)
}

def private collect_root(var spec : BisonSpec; call : ExprCall?) {
    let name = length(call.arguments) == 1 ? const_string(call.arguments[0]) : (ok = false, value = "")
    if (!name.ok) {
        fail_at(spec, "root takes a rule name literal: root(\"rule\")", call)
    } elif (!empty(spec.root)) {
        fail_at(spec, "root is named once; root(\"{spec.root}\") came first", call)
    } else {
        spec.root = name.value
    }
}

def private collect(var spec : BisonSpec; body : ExprBlock?) {
    for (st in body.list) {
        return if (!empty(spec.err))
        if (!(st is ExprCall)) {
            fail_at(spec, "only rule, prec_left, prec_right, prec_nonassoc and root calls belong in a [bison] body", st)
            return
        }
        let call = st as ExprCall
        if (call.name == "rule") {
            collect_rule(spec, call)
        } elif (call.name == "prec_left" || call.name == "prec_right"
                || call.name == "prec_nonassoc") {
            collect_prec(spec, call)
        } elif (call.name == "root") {
            collect_root(spec, call)
        } else {
            fail_at(spec, "only rule, prec_left, prec_right, prec_nonassoc and root calls belong in a [bison] body, not {call.name}", call)
        }
    }
}

//! what the grammar's values are: per rule whether it yields one and the action that types it, per
//! production the positions of its value symbols
struct private BisonValues {
    rule_yields : array<bool>
    rule_action : array<int>        //!< per rule: the production whose action types its values, -1
    values : array<array<int>>      //!< per production: the right-hand-side positions that carry values
    stack_of : array<int>           //!< per rule: the rule whose value stack it shares, itself for its own
    unit_free : array<bool>         //!< per production: a unit pass-through whose reduce moves no value
}

def private rule_name(spec : BisonSpec; i : int) : string =>
    "rule(\"{spec.rules[i].lhs}\", \"{spec.rules[i].rhs}\")"

// per production: which symbols carry a value - named tokens and rules that yield
def private value_positions(spec : BisonSpec; g : TextGrammar; var vals : BisonValues) {
    vals.values |> reserve(length(spec.rules))
    for (i in range(length(spec.rules))) {
        var inscope pos : array<int>
        for (j, s in count(), g.builder.prods[i].rhs) {
            if (sym_is_rule(s) ? vals.rule_yields[sym_rule_of(s)] : g.syms[i][j].ch < 0) {
                pos |> push(j)
            }
        }
        vals.values |> emplace(pos)
    }
}

// one production's action against its rule: the same kind of result as the rule's other actions,
// the argument count, typed arguments, and a pass-through where it has no action
def private check_action(var spec : BisonSpec; vals : BisonValues; lhs, i : int) {
    let r & = unsafe(spec.rules[i])
    let nvalues = length(vals.values[i])
    if (r.action == null) {
        if (vals.rule_yields[lhs] && nvalues != 1) {
            fail_at(spec, "{rule_name(spec, i)} needs an action: '{r.lhs}' yields a value and the right-hand side carries {nvalues} values to pass on, not one", r.site)
        }
        return
    }
    if (r.yields != vals.rule_yields[lhs]) {
        let first = vals.rule_action[lhs]
        fail_at(spec, "{rule_name(spec, i)}: the action returns no value, the one of {rule_name(spec, first)} does", r.site)
        return
    }
    let nargs = length(r.action.arguments)
    if (nargs != 0 && nargs != nvalues) {
        fail_at(spec, "{rule_name(spec, i)}: the action takes {nargs} arguments, the right-hand side carries {nvalues} values (named tokens and rules that yield)", r.site)
        return
    }
    for (a, named in r.action.arguments, r.named) {
        if (a._type == null || a._type.isAuto) {
            fail_at(spec, "{rule_name(spec, i)}: argument '{a.name}' needs a type", r.site)
            return
        }
        if (!named && a._type.flags.ref) {
            fail_at(spec, "{rule_name(spec, i)}: argument '{a.name}' is declared a reference; an action's argument is the value itself, moved out of its slot", r.site)
            return
        }
    }
}

def private plan_values(var spec : BisonSpec; g : TextGrammar) : BisonValues {
    var vals : BisonValues
    let nrules = length(g.builder.rule_names)
    vals.rule_yields |> resize(nrules)
    vals.rule_action |> resize(nrules)
    for (a in vals.rule_action) {
        a = -1
    }
    for (i, r in count(), spec.rules) {
        let lhs = g.builder.prods[i].lhs
        if (r.yields && vals.rule_action[lhs] < 0) {
            vals.rule_yields[lhs] = true
            vals.rule_action[lhs] = i
        }
    }
    value_positions(spec, g, vals)
    for (i in range(length(spec.rules))) {
        check_action(spec, vals, g.builder.prods[i].lhs, i)
    }
    share_unit_stacks(spec, g, vals)
    return <- vals
}

//! the rule whose stack rule `r` shares: the least rule of its class
def private stack_root(vals : BisonValues; r : int) : int {
    var k = r
    while (vals.stack_of[k] != k) {
        k = vals.stack_of[k]
    }
    return k
}

//! the result type an action declares as written, "" when it declares none
def private declared_result(rl : BisonRule) : string {
    let res = rl.action != null ? rl.action.returnType : null
    return res == null || res.isAuto ? "" : describe(res)
}

//! production `i`, `a: b`, has the action `$(x : T) => x` or `$(x : T) : T { return <- x }`: its one
//! statement returns its one argument, a value, and three types are one type as written - the
//! argument's (less the const a block argument has unless `var`), the action's result, and the value
//! of `b`, the result its rule's first action declares; a type left to inference, or any other
//! spelling, keeps the action called. The value of `a` is the gate's to check, as for any action
[arch(at="../ARCHITECTURE_STACKS.md#unit-reduce")]
def private passes_argument_on(spec : BisonSpec; vals : BisonValues; i, b : int) : bool {
    let rl & = unsafe(spec.rules[i])
    let act = rl.action
    return false if (act == null || length(act.arguments) != 1 || length(act.list) != 1 || length(act.finalList) != 0)
    let arg = act.arguments[0]
    return false if (arg._type == null || arg._type.flags.ref || !(act.list[0] is ExprReturn))
    let value = (act.list[0] as ExprReturn).subexpr
    return false if (value == null || !(value is ExprVar) || (value as ExprVar).name != arg.name)
    var passed <- clone_type(arg._type)
    passed.flags.constant = false
    let t = describe(passed)
    let res = declared_result(rl)
    return false if (!empty(res) && res != t)
    let kb = vals.rule_action[b]
    return kb >= 0 && declared_result(spec.rules[kb]) == t
}

//! the unit pass-throughs `a: b` - no action or one that passes its argument on, one right-hand
//! symbol, a rule, both rules yielding - whose reduce moves no value: `a` and `b` share one value stack
[arch(at="../ARCHITECTURE_STACKS.md#unit-reduce")]
def private share_unit_stacks(spec : BisonSpec; g : TextGrammar; var vals : BisonValues) {
    let nrules = length(vals.rule_yields)
    vals.stack_of |> reserve(nrules)
    for (r in range(nrules)) {
        vals.stack_of |> push(r)
    }
    vals.unit_free |> resize(length(spec.rules))
    for (i, rl in count(), spec.rules) {
        let prod & = unsafe(g.builder.prods[i])
        continue if (length(prod.rhs) != 1 || !sym_is_rule(prod.rhs[0]))
        let a = prod.lhs
        let b = sym_rule_of(prod.rhs[0])
        continue if (!vals.rule_yields[a] || !vals.rule_yields[b] || (rl.action != null && !passes_argument_on(spec, vals, i, b)))
        let ra = stack_root(vals, a)
        let rb = stack_root(vals, b)
        vals.stack_of[max(ra, rb)] = min(ra, rb)
        vals.unit_free[i] = true
    }
    for (r in range(nrules)) {
        vals.stack_of[r] = stack_root(vals, r)
    }
}

//! the `to_array_move` call `convert_to_expression` builds an array with, spelled `builtin::to_array_move`
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private qualify_array_move(var e : ExpressionPtr) {
    if (e is ExprCall && (e as ExprCall).name == "to_array_move") {
        (e as ExprCall).name := "builtin::to_array_move"
    }
}

//! the private global `name` initialized as `to_array_move([vals...])`
def private table_global(name : string; vals : array<auto>; at : LineInfo; var errors : das_string) : bool {
    var init = convert_to_expression(vals, at)
    qualify_array_move(init)
    if (!(compiling_module() |> add_global_private_var(name, at, init))) {
        errors := "can't add the global {name}"
        return false
    }
    return true
}

//! the longest chunk of a packed table, in bytes: under the 16,380 bytes MSVC takes in one string
//! literal of an AOT build
let BISON_TABLE_CHUNK = 4096

//! An int table as `bison_int_table` reads it: `fill` the cell a `zN` run repeats, `chunks` the text.
struct BisonPacked {
    fill : int
    chunks : array<string>
}

//! the cell `cells` holds most often, the least such cell on a tie; 0 for no cell
def private most_frequent(cells : array<int>) : int {
    var sorted := cells
    sort(sorted)
    var best = 0
    var seen = 0
    var run = 0
    for (c, i in sorted, count()) {
        run = i > 0 && sorted[i - 1] == c ? run + 1 : 1
        if (run > seen) {
            best = c
            seen = run
        }
    }
    return best
}

//! `cells` as `bison_int_table`'s text: each cell in decimal ended by `,`, a run of N cells of the most
//! frequent value as `zN,`, cut at cell ends into chunks of at most `BISON_TABLE_CHUNK` bytes
[arch(at="../ARCHITECTURE_MACRO.md#compile-time-tables")]
def bison_pack_ints(cells : array<int>) : BisonPacked {
    var out = BisonPacked(fill = most_frequent(cells))
    var cuts : array<int>
    let text = build_string() $(var w) {
        var pos = 0
        var start = 0
        var run = 0
        let n = length(cells)
        for (i in range(n + 1)) {
            if (i < n && cells[i] == out.fill) {
                run++
                continue
            }
            for (tok in [run > 0 ? "z{run}," : "", i < n ? "{cells[i]}," : ""]) {
                continue if (empty(tok))
                if (pos + length(tok) - start > BISON_TABLE_CHUNK) {
                    cuts |> push(pos)
                    start = pos
                }
                w |> write(tok)
                pos += length(tok)
            }
            run = 0
        }
        cuts |> push(pos)
    }
    peek_data(text) $(bytes) {
        var from = 0
        for (c in cuts) {
            out.chunks |> push(slice(bytes, from, c)) if (c > from)
            from = c
        }
    }
    return <- out
}

//! the private global `name` of the int table `cells`, initialized as `bison_int_table(n, fill,
//! [chunks])`, or as `set_fn(<that>)`: a node per chunk, not per cell
[arch(at="../ARCHITECTURE_MACRO.md#compile-time-tables")]
def private int_table_global(name : string; cells : array<int>; at : LineInfo;
                             var errors : das_string; set_fn : string = "") : bool {
    var packed <- bison_pack_ints(cells)
    var chunks = convert_to_expression(packed.chunks, at)
    qualify_array_move(chunks)
    var init : ExpressionPtr = qmacro(bison_parser::bison_int_table($v(length(cells)), $v(packed.fill), $e(chunks)))
    if (!empty(set_fn)) {
        init = qmacro($c(set_fn)($e(init)))
    }
    if (!(compiling_module() |> add_global_private_var(name, at, init))) {
        errors := "can't add the global {name}"
        return false
    }
    return true
}

//! the name of the private function production `i`'s action becomes
def private action_name(spec : BisonSpec; i : int) : string => "{spec.tables}`bison`act`{i}"

//! the value stack of rule `r`: its class's, named after the class's least rule
def private stack_name(vals : BisonValues; r : int) : string => "bison`v`{vals.stack_of[r]}"

//! production `i`'s action as a private function: the parser, then the action's arguments, each
//! `var` - the value is the action's own, popped off its stack. A refusing action leaves at each
//! refusal (`action_leave`).
def private add_action(spec : BisonSpec; i : int; parser_type : TypeDeclPtr;
                       var errors : das_string) : bool {
    let r & = unsafe(spec.rules[i])
    var leave : ExpressionPtr
    if (r.refuses) {
        let declared = r.action.returnType != null && !r.action.returnType.isAuto
        if (r.yields && !declared) {
            return false if (!add_action_fn(spec, i, type_probe_name(spec, i), parser_type, null, errors))
        }
        leave = action_leave(spec, i, parser_type)
    }
    return add_action_fn(spec, i, action_name(spec, i), parser_type, leave, errors)
}

//! the name of the never-called copy of production `i`'s action whose result type a refusal of
//! the action returns when the action declares none
def private type_probe_name(spec : BisonSpec; i : int) : string => "{spec.tables}`bison`act`{i}`type"

//! the statement a refusal of production `i`'s action is followed by: a return from the action, of
//! a default value of its result type when it yields one - the declared type, else the type of its
//! never-called copy (`type_probe_name`)
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def private action_leave(spec : BisonSpec; i : int; parser_type : TypeDeclPtr) : ExpressionPtr {
    let r & = unsafe(spec.rules[i])
    let at = r.site.at
    if (!r.yields) {
        return qmacro_expr() {
            return
        }
    }
    var tp : TypeDeclPtr
    if (r.action.returnType != null && !r.action.returnType.isAuto) {
        tp = clone_type(r.action.returnType)
    } else {
        let none : array<string>
        var probe = action_call(spec, i, none, true, at, parser_type) as ExprCall
        probe.name := type_probe_name(spec, i)
        tp = qmacro_type(type<typedecl($e(probe))>)
    }
    tp.flags.constant = false
    tp.flags.ref = false
    return qmacro_expr() {
        {
            var bison`refused : $t(tp)
            return <- bison`refused
        }
    }
}

//! production `i`'s action as the private function `name`, `leave` after each refusal when not null
def private add_action_fn(spec : BisonSpec; i : int; name : string; parser_type : TypeDeclPtr; var leave : ExpressionPtr;
                          var errors : das_string) : bool {
    let r & = unsafe(spec.rules[i])
    let at = r.site.at
    var fn <- new Function(at = at, atDecl = at, name := name,
                           flags = FunctionFlags.privateFunction)
    var pvar <- new Variable(at = at, name := spec.param, _type <- clone_type(parser_type))
    pvar.flags.generated = true
    fn.arguments |> emplace(pvar)
    for (a, named in r.action.arguments, r.named) {
        continue if (!named)
        var arg <- clone_variable(a)
        arg._type.flags.constant = false
        arg._type.flags.removeConstant = true
        arg.flags.generated = true
        fn.arguments |> emplace(arg)
    }
    let declared = r.action.returnType != null && !r.action.returnType.isAuto
    let inferred = r.yields ? Type.autoinfer : Type.tVoid
    fn.result = declared ? clone_type(r.action.returnType) : new TypeDecl(at = at,
        baseType = inferred,
        flags = TypeDeclFlags.removeConstant | TypeDeclFlags.removeRef)
    var body = clone_expression(r.action) as ExprBlock
    body.arguments |> clear
    body.returnType = null
    body.blockFlags.isClosure = false
    body.genFlags.generated = true
    rename_refusals(body, leave) if (r.refuses)
    fn.body = body
    if (!(compiling_module() |> add_function(fn))) {
        errors := "can't add the action function of {rule_name(spec, i)}"
        return false
    }
    return true
}

//! a call to production `i`'s action: on the parser and on `args`, or with `for_type` on default
//! values of the action's argument types (a call `typedecl` reads and never runs)
def private action_call(spec : BisonSpec; i : int; args : array<string>; for_type : bool;
                        at : LineInfo; parser_type : TypeDeclPtr) : ExpressionPtr {
    var call = new ExprCall(at = at, name := action_name(spec, i))
    if (parser_type == null) {
        call.arguments |> emplace_new <| new ExprVar(at = at, name := spec.param)
    } else {
        var tp <- clone_type(parser_type)
        tp.flags.constant = false
        tp.flags.ref = false
        var mk = new ExprMakeStruct(at = at, makeType <- tp)
        mk.makeStructFlags.useInitializer = true
        mk.makeStructFlags.alwaysUseInitializer = true
        call.arguments |> emplace(mk)
    }
    if (!for_type) {
        for (a in args) {
            call.arguments |> emplace_new <| new ExprVar(at = at, name := a)
        }
    } else {
        for (a, named in spec.rules[i].action.arguments, spec.rules[i].named) {
            continue if (!named)
            var tp <- clone_type(a._type)
            tp.flags.constant = false
            tp.flags.ref = false
            var mk = new ExprMakeStruct(at = at, makeType <- tp)
            mk.makeStructFlags.useInitializer = true
            mk.makeStructFlags.alwaysUseInitializer = true
            call.arguments |> emplace(mk)
        }
    }
    return call
}

//! the driver's stacks: the states, the tokens, the read-time states, with positions the position
//! stacks, and one value stack per rule that yields
def private driver_stacks(spec : BisonSpec; vals : BisonValues) : array<string> {
    var out <- ["bison`states", "bison`toks", "bison`saved"]
    if (spec.positions) {
        out |> push("bison`at")
    }
    if (spec.hook_positions) {
        out |> push("bison`saved_at")
    }
    if (!empty(spec.on_error)) {
        out |> push("bison`refusal")
    }
    if (spec.end_before) {
        out |> push("bison`probe")
    }
    for (r, k in count(), vals.rule_action) {
        continue if (k < 0 || vals.stack_of[r] != r)
        out |> push(stack_name(vals, r))
    }
    return <- out
}

//! the value stacks in the shift's room: those whose values are of a type the driver never finalizes
//! (`may_finalize` false; not a smart pointer, not a reference), as the macro reads it before inference
//! from the types written for the stack's class (`class_types`): at least one, all one type as written
[arch(at="../ARCHITECTURE_STACKS.md#stack-tops")]
def private room_stacks(spec : BisonSpec; g : TextGrammar; vals : BisonValues) : array<string> {
    var out : array<string>
    for (r, k in count(), vals.rule_action) {
        continue if (k < 0 || vals.stack_of[r] != r)
        let decls <- class_types(spec, g, vals, r)
        continue if (empty(decls))
        let first = decls[0]
        continue if (first.flags.ref || first.flags.smartPtr || may_finalize(first))
        let text = type_text(first)
        var agree = true
        for (d in decls) {
            agree = agree && !d.flags.ref && type_text(d) == text
        }
        if (agree) {
            out |> push(stack_name(vals, r))
        }
    }
    return <- out
}

//! a type as written: the text two declarations of one type share
def private type_text(t : TypeDeclPtr) : string => describe(t)

//! every type written for the values of the class whose least rule is `root`: each result an action of
//! a rule of the class declares, and each argument an action declares at a right-hand-side position of
//! a rule of the class, less the const a block argument has
def private class_types(spec : BisonSpec; g : TextGrammar; vals : BisonValues; root : int) : array<TypeDeclPtr> {
    var out : array<TypeDeclPtr>
    for (i, rl in count(), spec.rules) {
        continue if (rl.action == null)
        let lhs = g.builder.prods[i].lhs
        if (vals.rule_yields[lhs] && stack_root(vals, lhs) == root) {
            let res = rl.action.returnType
            if (res != null && !res.isAuto) {
                out |> push <| clone_type(res)
            }
        }
        for (k, j in count(), vals.values[i]) {
            let s = g.builder.prods[i].rhs[j]
            continue if (!sym_is_rule(s) || k >= length(rl.action.arguments))
            let r = sym_rule_of(s)
            if (vals.rule_yields[r] && stack_root(vals, r) == root) {
                var arg <- clone_type(rl.action.arguments[k]._type)
                arg.flags.constant = false
                out |> push(arg)
            }
        }
    }
    return <- out
}

//! the public struct a parse's kept stacks live in, one field per stack
def private context_name(spec : BisonSpec) : string => "{spec.func_name}`Stacks"

//! the parse over a context the caller holds: `<func>_with(p, stacks)`
def private context_parse_name(spec : BisonSpec) : string => "{spec.func_name}_with"

//! the private global context the one-argument parse uses
def private context_global(spec : BisonSpec) : string => "{spec.func_name}`stacks"

//! the type of kept stack `name`: an `array<T>` per rule that yields, `T` the type its first action
//! returns; `stack` walks the rules that yield
def private stack_type(spec : BisonSpec; vals : BisonValues; parser_type : TypeDeclPtr; at : LineInfo;
                       name : string; var stack : int&) : TypeDeclPtr {
    let none : array<string>
    var tp <- clone_type(parser_type)
    tp.flags.constant = false
    tp.flags.ref = false
    if (name == "bison`toks") {
        var mk = new ExprMakeStruct(at = at, makeType <- clone_type(tp))
        mk.makeStructFlags.useInitializer = true
        mk.makeStructFlags.alwaysUseInitializer = true
        return <- qmacro_type(type<array<typedecl($e(mk).lexer.tok) -const -&>>)
    } elif (name == "bison`at" || name == "bison`saved_at") {
        return <- qmacro_type(type<array<BisonPos>>)
    } elif (name == "bison`states" || name == "bison`saved" || name == "bison`probe") {
        return <- qmacro_type(type<array<int>>)
    } elif (name == "bison`refusal") {
        return <- qmacro_type(type<BisonRefusal>)
    }
    while (vals.rule_action[stack] < 0 || vals.stack_of[stack] != stack) {
        stack++
    }
    var call = action_call(spec, vals.rule_action[stack], none, true, at, tp)
    stack++
    return <- qmacro_type(type<array<typedecl($e(call)) -const>>)
}

//! the parse context: the public struct `<func>`Stacks` with a field per kept stack and the in-use
//! mark, `make_<func>_stacks(reserve)` that reserves each stack, `release_<func>_stacks(ctx)` and
//! `<func>_release()` that clear the mark a panic out of an action left set, and the private global
//! the one-argument parse uses, reserved to `stack_reserve` when the context starts
[arch(at="../ARCHITECTURE_STACKS.md#macro-stacks")]
def private add_stack_context(spec : BisonSpec; vals : BisonValues; parser_type : TypeDeclPtr; at : LineInfo;
                              var errors : das_string) : bool {
    var st = new Structure(at = at, name := context_name(spec))
    var stack = 0
    for (name in spec.stacks) {
        st |> add_structure_field(name, stack_type(spec, vals, parser_type, at, name, stack), default<ExpressionPtr>)
    }
    st |> add_structure_field("bison`busy", qmacro_type(type<bool>), default<ExpressionPtr>)
    st |> add_structure_field("bison`room", qmacro_type(type<int>), default<ExpressionPtr>)
    if (spec.counters) {
        st |> add_structure_field("counts", qmacro_type(type<BisonCounts>), default<ExpressionPtr>)
    }
    var sttype = new TypeDecl(at = at, baseType = Type.tStructure, structType = st)
    var reserves : array<ExpressionPtr>
    reserves |> reserve(length(spec.stacks))
    for (name in spec.stacks) {
        continue if (name == "bison`refusal")
        reserves |> push <| qmacro_expr() {
            bison`s.$f(name) |> builtin::reserve(bison`reserve)
        }
    }
    let maker = "make_{spec.func_name}_stacks"
    var fn = qmacro_function(maker) $(bison`reserve : int) : $t(sttype) {
        var bison`s : $t(sttype)
        $b(reserves)
        return <- bison`s
    }
    fn.flags.generated = true
    fn.body |> force_at(at)
    compiling_module() |> add_structure(st)
    if (!(compiling_module() |> add_function(fn))) {
        errors := "can't add {maker}"
        return false
    }
    var init = (spec.stack_reserve > 0 ? qmacro($c(maker)($v(spec.stack_reserve))) : qmacro(default<$t(sttype)>))
    if (!(compiling_module() |> add_global_private_var(context_global(spec), at, init))) {
        errors := "can't add the global {context_global(spec)}"
        return false
    }
    return add_release(spec, sttype, at, errors) && add_counts_reader(spec, at, errors)
}

//! `release_<func>_stacks(ctx)` and `<func>_release()`: the in-use mark of a context, or of the
//! global one, cleared - what a caller that recovers from a panic out of an action calls before it
//! parses over that context again
[arch(at="../ARCHITECTURE_STACKS.md#macro-stacks")]
def private add_release(spec : BisonSpec; sttype : TypeDeclPtr; at : LineInfo; var errors : das_string) : bool {
    let releaser = "release_{spec.func_name}_stacks"
    var fn = qmacro_function(releaser) $(var bison`ctx : $t(sttype)) {
        bison`ctx.bison`busy = false
    }
    let global_releaser = "{spec.func_name}_release"
    let g = context_global(spec)
    var gfn = qmacro_function(global_releaser) $() {
        $i(g).bison`busy = false
    }
    fn.flags.generated = true
    fn.body |> force_at(at)
    gfn.flags.generated = true
    gfn.body |> force_at(at)
    if (!(compiling_module() |> add_function(fn)) || !(compiling_module() |> add_function(gfn))) {
        errors := "can't add {releaser} or {global_releaser}"
        return false
    }
    return true
}

//! with `counters = true`, the public `<func>_counts()`: the counts of the global context the
//! one-argument parse uses
[arch(at="../ARCHITECTURE_STACKS.md#op-counters")]
def private add_counts_reader(spec : BisonSpec; at : LineInfo; var errors : das_string) : bool {
    return true if (!spec.counters)
    let reader = "{spec.func_name}_counts"
    let g = context_global(spec)
    var fn = qmacro_function(reader) $() : BisonCounts {
        return $i(g).counts
    }
    fn.flags.generated = true
    fn.body |> force_at(at)
    if (!(compiling_module() |> add_function(fn))) {
        errors := "can't add {reader}"
        return false
    }
    return true
}

//! the private function the driver's body runs in: the parser, the context and every table the driver
//! reads as arguments, under `table_ref`'s names
def private drive_name(spec : BisonSpec) : string => "{spec.func_name}`bison`drive"

//! the parse over a context: `<func>_with(var p : P; var bison`s : <func>`Stacks)`, which fills the
//! reduce table while it is empty and calls the drive - the driver's body, working on the context's
//! stacks in place - with the tables; the annotated function's own body becomes that call on the
//! global context
[arch(at="../ARCHITECTURE_STACKS.md#macro-stacks")]
def private add_context_parse(spec : BisonSpec; vals : BisonValues; t : LalrTables; var func : FunctionPtr; var body : ExpressionPtr;
                              var errors : das_string) : bool {
    let at = func.at
    return false if (!add_stack_context(spec, vals, func.arguments[0]._type, at, errors))
    let tables <- driver_tables(spec, t)
    let dname = drive_name(spec)
    var drive <- new Function(at = at, atDecl = at, name := dname)
    drive.flags |= FunctionFlags.privateFunction | FunctionFlags.generated
    var with_fn <- new Function(at = at, atDecl = at, name := context_parse_name(spec))
    for (f in [drive, with_fn]) {
        var pvar <- clone_variable(func.arguments[0])
        f.arguments |> emplace(pvar)
        var ctx <- new Variable(at = at, name := "bison`s",
                                _type <- new TypeDecl(at = at, baseType = Type.alias, alias := context_name(spec)))
        f.arguments |> emplace(ctx)
        f.result = clone_type(func.result)
        f.result.flags.constant = false
    }
    let p = spec.param
    var args <- [qmacro($i(p)), qmacro(bison`s)]
    args |> reserve(length(args) + length(tables))
    for (tab in tables) {
        let global = tab.global
        var ttype <- qmacro_type(type<typedecl($i(global))>)
        ttype.flags.constant = true
        var arg <- new Variable(at = at, name := table_ref(tab.col), _type <- ttype)
        drive.arguments |> emplace(arg)
        args |> push <| qmacro($i(global))
    }
    stack_fields(spec, body)
    drive.body = body
    let g_reduce = reduce_table(spec)
    let fill = reduce_fill(spec)
    var reduce_empty = call_node("$::empty", [var_node(g_reduce, at)], at)
    var args2 <- [for (a in args); clone_expression(a)]
    var with_body = qmacro_block() {
        if ($e(reduce_empty)) {
            $c(fill)()
        }
        static_if (typeinfo can_copy($c(dname)($a(args)))) {
            return $c(dname)($a(args2))
        } else {
            return <- $c(dname)($a(args2))
        }
    }
    force_generated(with_body, true)
    with_fn.body = with_body
    if (!(compiling_module() |> add_function(drive))) {
        errors := "can't add {dname}"
        return false
    }
    if (!(compiling_module() |> add_function(with_fn))) {
        errors := "can't add {context_parse_name(spec)}"
        return false
    }
    let fname = context_parse_name(spec)
    let g = context_global(spec)
    var call = qmacro_block() {
        static_if (typeinfo can_copy($c(fname)($i(p), $i(g)))) {
            return $c(fname)($i(p), $i(g))
        } else {
            return <- $c(fname)($i(p), $i(g))
        }
    }
    force_generated(call, true)
    func.body = call
    return true
}

//! a parse's start on its context: a context in use - a parse started inside an action of a running
//! one over it - is left alone and the parse runs on a fresh context of its own; else the context is
//! marked in use; the driver names its stacks as the context's fields (`stack_fields`), written in
//! place - no stack is moved or cleared, the parse resets its integer tops
[arch(at="../ARCHITECTURE_STACKS.md#macro-stacks")]
def private make_stacks(spec : BisonSpec; at : LineInfo) : array<ExpressionPtr> {
    let p = spec.param
    let fname = context_parse_name(spec)
    var ctype <- new TypeDecl(at = at, baseType = Type.alias, alias := context_name(spec))
    var frees : array<ExpressionPtr>
    for (name in spec.stacks) {
        if (name == "bison`refusal") {
            frees |> push <| qmacro_expr() {
                bison_parser::bison_free_refusal(bison`fresh.$f(name))
            }
        } else {
            frees |> push <| qmacro_expr() {
                bison_parser::bison_free_stack(bison`fresh.$f(name))
            }
        }
    }
    var out <- qmacro_block_to_array() {
        if (bison`s.bison`busy) {
            var bison`fresh : $t(ctype)
            try {
                static_if (typeinfo can_copy($c(fname)($i(p), bison`fresh))) {
                    var bison`nested = $c(fname)($i(p), bison`fresh)
                    $b(frees)
                    return bison`nested
                } else {
                    var bison`nested <- $c(fname)($i(p), bison`fresh)
                    $b(frees)
                    return <- bison`nested
                }
            } recover {
                $b(frees)
                bison_parser::bison_panic_again()
            }
        }
        bison`s.bison`busy = true
    }
    return <- out
}

//! before every return of the driver: the context's in-use mark released for the next parse
[arch(at="../ARCHITECTURE_STACKS.md#macro-stacks")]
def private make_release() : array<ExpressionPtr> {
    return <- qmacro_block_to_array() {
        bison`s.bison`busy = false
    }
}

//! the type checks a typed stack cannot make itself readable, and their conjunction
struct private TypeChecks {
    asserts : array<ExpressionPtr>
    agree : ExpressionPtr           //!< the checks joined `a ? b : false`, each node made once - an `&&` of two folded checks is LINT007; null with no check
    flag : string                   //!< the private global `agree` initializes, "" with no check
}

//! the name of the private global that holds whether the type checks of `spec`'s grammar agree
def private agree_name(spec : BisonSpec) : string => "{spec.tables}`bison`types_agree"

//! the type checks: every action of a rule returns the type of its first, a pass-through passes a
//! value of the rule's type; `agree` gates the driver's run (`ARCHITECTURE_STACKS.md#unit-reduce`)
def private make_type_checks(spec : BisonSpec; g : TextGrammar; vals : BisonValues;
                             parser_type : TypeDeclPtr) : TypeChecks {
    var out : TypeChecks
    let none : array<string>
    var tp <- clone_type(parser_type)
    tp.flags.constant = false
    tp.flags.ref = false
    var joined : table<string>
    for (i, rl in count(), spec.rules) {
        let lhs = g.builder.prods[i].lhs
        let k = vals.rule_action[lhs]
        if (rl.action != null) {
            add_unnamed_checks(spec, g, vals, i, tp, out, joined)
        }
        continue if (k < 0 || k == i)
        let at = rl.site.at
        var theirs = action_call(spec, k, none, true, at, tp)
        var cond : ExpressionPtr
        var msg = ""
        if (rl.action != null) {
            var mine = action_call(spec, i, none, true, at, tp)
            msg = "[bison] {rule_name(spec, i)}: the action returns another type than the one of {rule_name(spec, k)}"
            cond = qmacro(typeinfo stripped_typename($e(mine)) == typeinfo stripped_typename($e(theirs)))
        } else {
            let s = g.builder.prods[i].rhs[vals.values[i][0]]
            msg = "[bison] {rule_name(spec, i)}: the value passed on is not of the type of {rule_name(spec, k)}"
            if (sym_is_rule(s)) {
                var from = action_call(spec, vals.rule_action[sym_rule_of(s)], none, true, at, tp)
                cond = qmacro(typeinfo stripped_typename($e(from)) == typeinfo stripped_typename($e(theirs)))
            } else {
                var mk = new ExprMakeStruct(at = at, makeType <- clone_type(tp))
                mk.makeStructFlags.useInitializer = true
                mk.makeStructFlags.alwaysUseInitializer = true
                cond = qmacro(typeinfo stripped_typename($e(mk).lexer.tok) == typeinfo stripped_typename($e(theirs)))
            }
        }
        var check = qmacro(static_assert($e(cond), $v(msg)))
        check.at = at
        out.asserts |> push(check)
        let key = describe(cond)
        continue if (joined |> key_exists(key))
        joined |> insert(key)
        if (out.agree == null) {
            out.agree = cond
        } else {
            out.agree = new ExprOp3(at = at, op := "?", subexpr = out.agree, left = cond, right = new ExprConstBool(at = at, value = false))
        }
    }
    out.flag = out.agree != null ? agree_name(spec) : ""
    return <- out
}

//! `cond` asserted at `at` with `msg`, and joined once into the checks' conjunction
def private add_check(var out : TypeChecks; var joined : table<string>; var cond : ExpressionPtr; msg : string; at : LineInfo) {
    var check = qmacro(static_assert($e(cond), $v(msg)))
    check.at = at
    out.asserts |> push(check)
    let key = describe(cond)
    return if (joined |> key_exists(key))
    joined |> insert(key)
    if (out.agree == null) {
        out.agree = cond
    } else {
        out.agree = new ExprOp3(at = at, op := "?", subexpr = out.agree, left = cond, right = new ExprConstBool(at = at, value = false))
    }
}

//! a check per action argument of production `i` the body does not name: its declared type is the
//! type of the value it takes, as the action's own call checks a named one
[arch(at="../ARCHITECTURE_MACRO.md#values")]
def private add_unnamed_checks(spec : BisonSpec; g : TextGrammar; vals : BisonValues; i : int; tp : TypeDeclPtr;
                               var out : TypeChecks; var joined : table<string>) {
    let rl & = unsafe(spec.rules[i])
    let none : array<string>
    let at = rl.site.at
    return if (length(rl.action.arguments) != length(vals.values[i]))
    for (a, named, j in rl.action.arguments, rl.named, vals.values[i]) {
        continue if (named)
        let s = g.builder.prods[i].rhs[j]
        var value : ExpressionPtr
        if (sym_is_rule(s)) {
            value = action_call(spec, vals.rule_action[sym_rule_of(s)], none, true, at, tp)
        } else {
            var mk = new ExprMakeStruct(at = at, makeType <- clone_type(tp))
            mk.makeStructFlags.useInitializer = true
            mk.makeStructFlags.alwaysUseInitializer = true
            value = qmacro($e(mk).lexer.tok)
        }
        var decl <- clone_type(a._type)
        decl.flags.constant = false
        let msg = "[bison] {rule_name(spec, i)}: argument '{a.name}' is declared {describe(decl)}, the value it takes is of another type"
        var cond = qmacro(typeinfo stripped_typename(type<$t(decl)>) == typeinfo stripped_typename($e(value)))
        add_check(out, joined, cond, msg, at)
    }
}

//! the private constant `checks.flag`, the checks' conjunction, which every gate reads by name: a
//! gate holds one variable, not a copy of every check
[arch(at="../ARCHITECTURE_MACRO.md#values")]
def private add_types_agree(checks : TypeChecks; at : LineInfo; var errors : das_string) : bool {
    return true if (checks.agree == null)
    if (!(compiling_module() |> add_global_private_let(checks.flag, at, clone_expression(checks.agree)))) {
        errors := "can't add the global {checks.flag}"
        return false
    }
    return true
}

//! `var name = init` - with `move` `var name <- init`, with `ref` `var name & = init` - as one node
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private local_node(name : string; var init : ExpressionPtr; ref, move : bool; at : LineInfo) : ExpressionPtr {
    var tp = new TypeDecl(at = at, baseType = Type.autoinfer)
    tp.flags.ref = ref
    tp.flags.removeConstant = !ref
    tp.flags.removeRef = !ref
    var v = new Variable(at = at, name := name, _type = tp, init = init)
    v.flags.init_via_move = move
    var e = new ExprLet(at = at, atInit = at)
    e.variables |> emplace(v)
    return e
}

//! whether a value of the declared type `t` may be one the driver finalizes: anything but a basic
//! value type, a string, a pointer or a function value - those are copyable, and a reduce reads none
//! of them for an argument the action does not name
[arch(at="../ARCHITECTURE_STACKS.md#value-drops")]
def private may_finalize(t : TypeDecl const?) : bool {
    return !(t.isWorkhorseType || t.baseType == Type.tString || t.baseType == Type.tPointer
        || t.baseType == Type.tFunction || t.baseType == Type.tLambda || t.baseType == Type.tBlock)
}

//! whether production `i`'s reduce moves the value at right-hand-side position `j` out for its
//! action: a value position whose action argument the action's body names, or the one value a rule
//! without an action passes on
def private takes_value(spec : BisonSpec; vals : BisonValues; i, j : int) : bool {
    let k = find_index(vals.values[i], j)
    return false if (k < 0)
    let rl & = unsafe(spec.rules[i])
    return rl.action == null || rl.named[k]
}

//! whether production `i`'s action takes the symbol at right-hand-side position `j` in its slot instead
//! of having it moved out into a local: a value of a declared type the driver never finalizes
//! (`may_finalize`), which the call copies into its parameter; a token, and an argument declared as a
//! reference, is always moved
def private read_in_place(spec : BisonSpec; vals : BisonValues; prod : Production; i, j : int) : bool {
    let rl & = unsafe(spec.rules[i])
    return false if (rl.action == null)
    let k = find_index(vals.values[i], j)
    return false if (k < 0 || k >= length(rl.action.arguments))
    let decl = rl.action.arguments[k]._type
    return !decl.flags.ref && sym_is_rule(prod.rhs[j]) && !may_finalize(decl)
}

//! the stack right-hand-side position `j` of `prod` lives in: its rule's value stack or the token stack
def private rhs_stack(vals : BisonValues; prod : Production; j : int) : string {
    let s = prod.rhs[j]
    return sym_is_rule(s) ? stack_name(vals, sym_rule_of(s)) : "bison`toks"
}


//! the reads of production `i`'s right-hand side, last symbol first: a value or token the action
//! takes and names moved out of its slot - `bison`depth` plus its position - into `bison`a<position>`,
//! unless it is passed in place (`read_in_place`), which only counts it;
//! a value it takes and does not name stays in its slot and is finalized there, as a moved-out one
//! the action did not move on is; a symbol no action takes is left in its slot, which the next write
//! over it drops
[arch(at="../ARCHITECTURE_STACKS.md#value-slots")]
def private make_reads(spec : BisonSpec; vals : BisonValues; prod : Production; i : int;
                       pass_args : bool; at : LineInfo) : array<ExpressionPtr> {
    var reads : array<ExpressionPtr>
    return <- reads if (!pass_args)
    let nrhs = length(prod.rhs)
    for (k in range(nrhs)) {
        let j = nrhs - 1 - k
        let s = prod.rhs[j]
        continue if (find_index(vals.values[i], j) < 0)
        let from = rhs_stack(vals, prod, j)
        var slot = rhs_slot(from, j, at)
        if (!takes_value(spec, vals, i, j)) {
            let arg = find_index(vals.values[i], j)
            if (sym_is_rule(s) && may_finalize(spec.rules[i].action.arguments[arg]._type)) {
                reads |> push <| call_node("bison_parser::bison_drop_slot", [var_node(from, at), clone_expression(slot.index)], at)
            }
            continue
        }
        reads |> push_from <| tick(spec, sym_is_rule(s) ? BisonCount.value_reads : BisonCount.token_reads, at)
        continue if (read_in_place(spec, vals, prod, i, j))
        reads |> push <| local_node("bison`a{j}", slot, false, true, at)
    }
    return <- reads
}

//! slot `bison`depth + j` of the stack `from`, the slot of right-hand-side position `j`
def private rhs_slot(from : string; j : int; at : LineInfo) : ExprAt? {
    return new ExprAt(at = at, subexpr = new ExprVar(at = at, name := from),
        index = new ExprOp2(at = at, op := "+", left = new ExprVar(at = at, name := "bison`depth"),
                            right = new ExprConstInt(at = at, value = j)))
}

//! `call` with each argument `bison`a<j>` of a symbol read in place (`placed`) replaced by its slot
def private placed_args(var call : ExpressionPtr; vals : BisonValues; prod : Production; placed : array<int>;
                        at : LineInfo) : ExpressionPtr {
    var c = call as ExprCall
    for (k in range(length(c.arguments))) {
        let e = c.arguments[k]
        continue if (!(e is ExprVar))
        for (j in placed) {
            if ((e as ExprVar).name == "bison`a{j}") {
                c.arguments[k] = rhs_slot(rhs_stack(vals, prod, j), j, at)
            }
        }
    }
    return call
}

//! whether `reads`, a reduce's reads (`make_reads`), move a value out of a slot of the value stack
//! `stack`: an indexed read of a slot at `bison`depth` or above, so a write of slot `bison`depth` of
//! that stack after it needs no guard; a `bison_drop_slot` of a copyable value reads no slot and counts not
def private reads_stack(reads : array<ExpressionPtr>; stack : string) : bool {
    for (r in reads) {
        continue if (!(r is ExprLet))
        let init = (r as ExprLet).variables[0].init
        continue if (!(init is ExprAt))
        let from = (init as ExprAt).subexpr
        return true if (from is ExprVar && (from as ExprVar).name == stack)
    }
    return false
}

//! production `i`'s value: its action's result, the one value passed on, or the action run for its
//! effect; written in slot `bison`depth` of the stack of `lhs` when the rule yields, unguarded when
//! the reduce read that stack (`read_own`)
def private make_reduce(spec : BisonSpec; vals : BisonValues; prod : Production; i : int; args : array<string>;
                        placed : array<int>; read_own : bool; at : LineInfo) : array<ExpressionPtr> {
    let rl & = unsafe(spec.rules[i])
    let lhs = prod.lhs
    let lhs_stack = stack_name(vals, lhs)
    var reduce : array<ExpressionPtr>
    let held <- [for (j in placed); "bison`a{j}"]
    var drops <- [for (a in args); drop_value(var_node(a, at)); where find_index(held, a) < 0]
    if (rl.action == null) {
        if (!vals.rule_yields[lhs]) {
            reduce |> push_from(drops)
        } else {
            let a = args[0]
            reduce |> push_from <| tick(spec, BisonCount.value_writes, at)
            reduce |> push_from <| value_write(spec, lhs_stack, read_own, var_node(a, at))
        }
    } elif (rl.yields && rl.refuses) {
        let p = spec.param
        var call = placed_args(action_call(spec, i, args, false, at, null), vals, prod, placed, at)
        reduce |> push_from <| tick(spec, BisonCount.action_calls, at)
        reduce |> push <| local_node("bison`r", call, false, false, at)
        var drop_r = drop_value(var_node("bison`r", at))
        reduce |> push_from(drops)
        reduce |> push <| qmacro_expr() {
            if ($i(p).failed) {
                $e(drop_r)
                return true
            }
        }
        reduce |> push_from <| tick(spec, BisonCount.value_writes, at)
        reduce |> push_from <| value_write(spec, lhs_stack, read_own, var_node("bison`r", at))
    } elif (rl.yields) {
        var call = placed_args(action_call(spec, i, args, false, at, null), vals, prod, placed, at)
        reduce |> push_from <| tick(spec, BisonCount.action_calls, at)
        reduce |> push_from <| tick(spec, BisonCount.value_writes, at)
        reduce |> push <| local_node("bison`r", call, false, false, at)
        reduce |> push_from(drops)
        reduce |> push_from <| value_write(spec, lhs_stack, read_own, var_node("bison`r", at))
    } else {
        var call = placed_args(action_call(spec, i, args, false, at, null), vals, prod, placed, at)
        reduce |> push_from <| tick(spec, BisonCount.action_calls, at)
        reduce |> push(call)
        reduce |> push_from(drops)
    }
    return <- reduce
}

//! production `i`'s reads and its value, none for a unit reduce that moves no value
[arch(at="../ARCHITECTURE_STACKS.md#unit-reduce")]
def private make_values(spec : BisonSpec; vals : BisonValues; prod : Production; i : int;
                        at : LineInfo) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (vals.unit_free[i])
    let rl & = unsafe(spec.rules[i])
    let pass_args = rl.action == null || !empty(rl.action.arguments)
    var out <- make_reads(spec, vals, prod, i, pass_args, at)
    let args <- [for (j in vals.values[i]); "bison`a{j}"; where pass_args && takes_value(spec, vals, i, j)]
    let placed <- [for (j in vals.values[i]); j; where pass_args && takes_value(spec, vals, i, j) && read_in_place(spec, vals, prod, i, j)]
    let lhs_stack = stack_name(vals, prod.lhs)
    let own_placed = find_index_if(placed) $(j) => rhs_stack(vals, prod, j) == lhs_stack
    let read_own = reads_stack(out, lhs_stack) || own_placed >= 0
    out |> push_from <| make_reduce(spec, vals, prod, i, args, placed, read_own, at)
    return <- out
}

//! appends the expressions of `part` to the end of `list`, in order
def private append_all(var list : dasvector`ptr`Expression; part : array<ExpressionPtr>) {
    for (e in part) {
        list |> push(e)
    }
}

//! the name of the private function production `i`'s reduce work becomes
def private reduce_name(spec : BisonSpec; i : int) : string => "{spec.func_name}`bison`red`{i}"

//! the global of every table production's reduce function, null for production 0 and a free unit
def private reduce_table(spec : BisonSpec) : string => "{spec.func_name}`bison`reduce"

//! the name of the cold function that fills the reduce table on a context's first parse
def private reduce_fill(spec : BisonSpec) : string => "{spec.func_name}`bison`reduce`fill"

//! the global that says per table production whether it has an action, emitted with a `reclassify` hook
def private acts_table(spec : BisonSpec) : string => "{spec.func_name}`bison`acts"

//! the context's struct type, once `add_stack_context` has added it
def private context_type(spec : BisonSpec; at : LineInfo) : TypeDeclPtr {
    var st = compiling_module() |> module_find_structure(context_name(spec))
    return <- new TypeDecl(at = at, baseType = Type.tStructure, structType = st)
}

//! rewrites every name of a stack in the code it visits into the field of the context argument
//! `bison`s` the stack is, so a stack read or write is one node off the argument
class private StackFields : AstVisitor {
    names : array<string>
    def override visitExprVar(var expr : ExprVar?) : Expression? {
        let name = string(expr.name)
        return expr if (find_index(names, name) < 0)
        expr.name := "bison`s"
        return new ExprField(at = expr.at, value = expr, name := name)
    }
}

//! the stacks `code` names, read and written as fields of the context argument in place
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private stack_fields(spec : BisonSpec; var code : Expression?) {
    var vis = new StackFields(names := spec.stacks)
    make_visitor(*vis) $(adapter) {
        visit_expression(code, adapter)
    }
    unsafe {
        delete vis
    }
}

//! the argument of the drive the driver reads the table `col` through (`driver_tables`)
def private table_ref(col : string) : string => "bison`tab`{col}"

//! the tables the driver reads - each its column name and its global - which the drive takes as
//! arguments: `no_default` only where a `%nonassoc` cell, an `on_error` hook or `end_before` reads
//! it, `acts` only with a `reclassify` hook
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private driver_tables(spec : BisonSpec; t : LalrTables) : array<tuple<col : string; global : string>> {
    let f = spec.tables
    var tables <- [for (col in ["action", "goto", "kind_terms", "names", "kind_names", "lhs", "len", "defred", "no_read"]);
                   (col = col, global = "{f}`bison`{col}")]
    if (!empty(t.no_default) || !empty(spec.on_error) || spec.end_before) {
        tables |> push((col = "no_default", global = "{f}`bison`no_default"))
    }
    tables |> push((col = "reduce", global = reduce_table(spec)))
    if (spec.chains) {
        tables |> push((col = "unit_act", global = "{f}`bison`unit_act"))
        tables |> push((col = "unit_lhs", global = "{f}`bison`unit_lhs"))
    }
    if (!empty(spec.reclassify)) {
        tables |> push((col = "acts", global = acts_table(spec)))
    }
    return <- tables
}

//! the end of production `i`'s reduce function when some action refuses: whether its own did;
//! nothing otherwise
def private reduce_answer(spec : BisonSpec; i : int) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (!spec.refuses)
    let p = spec.param
    if (i >= 0 && spec.rules[i].refuses) {
        return <- qmacro_block_to_array() {
            return $i(p).failed
        }
    }
    return <- qmacro_block_to_array() {
        return false
    }
}

//! `static_if (flag) { yes } else { no }` as one node, the statements of `yes` and `no` moved into
//! its blocks
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private static_gate(flag : string; var yes, no : array<ExpressionPtr>; at : LineInfo) : array<ExpressionPtr> {
    var yes_blk = new ExprBlock(at = at)
    yes_blk.list |> append_all(yes)
    var no_blk = new ExprBlock(at = at)
    no_blk.list |> append_all(no)
    var gate = new ExprIfThenElse(at = at, cond = new ExprVar(at = at, name := flag), if_true = yes_blk, if_false = no_blk)
    gate.if_flags.isStatic = true
    var out : array<ExpressionPtr>
    out |> push(gate)
    return <- out
}

//! a reduce function's work under a `static_if` on the type checks' conjunction, as the driver's
//! run is (`gated_run`); with a refusing action in the grammar the other branch answers no refusal
def private gated_reduce(spec : BisonSpec; checks : TypeChecks; var work : array<ExpressionPtr>; at : LineInfo) : array<ExpressionPtr> {
    return <- work if (empty(checks.flag))
    var fallback <- reduce_answer(spec, -1)
    return <- static_gate(checks.flag, work, fallback, at)
}

//! production `i`'s reduce work as the private function `reduce_name`: read the right-hand side's
//! values out of their slots, run the action or pass the one value on, write the result; with some refusing action it
//! answers whether this one refused. Its body runs under the type checks' gate, as the driver's.
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private add_reduce(spec : BisonSpec; checks : TypeChecks; i : int;
                       var param : VariablePtr; var values : array<ExpressionPtr>; var errors : das_string) : bool {
    let at = spec.rules[i].site.at
    var work <- values
    work |> push_from <| reduce_answer(spec, i)
    var gated <- gated_reduce(spec, checks, work, at)
    var fn <- new Function(at = at, atDecl = at, name := reduce_name(spec, i), flags = FunctionFlags.privateFunction)
    param.flags.generated = true
    fn.arguments |> emplace(param)
    var ctx <- new Variable(at = at, name := "bison`s", _type <- context_type(spec, at))
    ctx.flags.generated = true
    fn.arguments |> emplace(ctx)
    var depth <- new Variable(at = at, name := "bison`depth", _type <- new TypeDecl(at = at, baseType = Type.tInt))
    depth.flags.generated = true
    fn.arguments |> emplace(depth)
    fn.result = new TypeDecl(at = at, baseType = spec.refuses ? Type.tBool : Type.tVoid)
    var blk = new ExprBlock(at = at)
    blk.list |> append_all(gated)
    var body : ExpressionPtr = blk
    stack_fields(spec, body)
    force_generated(body, true)
    fn.body = body
    if (!(compiling_module() |> add_function(fn))) {
        errors := "can't add the reduce function of {rule_name(spec, i)}"
        return false
    }
    return true
}

//! every production's reduce function, and the global `reduce_table` the driver reads one entry of
//! per reduce: indexed by table production, null for a production whose reduce moves no value and
//! runs nothing - the goto is its whole reduce - and for production 0, never reduced; the entries'
//! type is the functions' own; with a `reclassify` hook, `acts_table` too
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private add_reduces(spec : BisonSpec; g : TextGrammar; vals : BisonValues; checks : TypeChecks; parser : VariablePtr;
                        at : LineInfo; var errors : das_string) : bool {
    var works : array<array<ExpressionPtr>>
    works |> reserve(length(spec.rules))
    var first = -1
    for (i in range(length(spec.rules))) {
        works |> emplace <| make_values(spec, vals, g.builder.prods[i], i, spec.rules[i].site.at)
        first = first < 0 && !empty(works[i]) ? i : first
    }
    var probe = new ExprAddr(at = at, target := reduce_name(spec, max(first, 0)))
    var fntype <- qmacro_type(type<typedecl($e(probe))>)
    var fns = new ExprMakeArray(at = at, makeType = clone_type(fntype))
    fns.values |> emplace_new <| qmacro(default<$t(fntype)>)
    for (i, work in count(), works) {
        if (empty(work)) {
            fns.values |> emplace_new <| qmacro(default<$t(fntype)>)
            continue
        }
        var param <- clone_variable(parser)
        return false if (!add_reduce(spec, checks, i, param, work, errors))
        fns.values |> emplace_new <| new ExprAddr(at = at, target := reduce_name(spec, i))
    }
    let n = length(fns.values)
    fns.makeType = make_fixed_array_type(n, fns.makeType)
    let g_reduce = reduce_table(spec)
    if (!(compiling_module() |> add_global_private_var(g_reduce, at, qmacro(default<array<$t(fntype)>>)))) {
        errors := "can't add the global {g_reduce}"
        return false
    }
    let fill_name = reduce_fill(spec)
    var fill = qmacro_function(fill_name) $() {
        $i(g_reduce) <- builtin::to_array_move($e(fns))
    }
    fill.flags |= FunctionFlags.privateFunction | FunctionFlags.generated
    fill |> append_annotation("$", "cold_path")
    let init_name = "{g_reduce}`init"
    var reduce_empty = call_node("$::empty", [var_node(g_reduce, at)], at)
    var init = qmacro_function(init_name) $() {
        if ($e(reduce_empty)) {
            $c(fill_name)()
        }
    }
    init.flags |= FunctionFlags.init | FunctionFlags.privateFunction | FunctionFlags.generated
    if (!(compiling_module() |> add_function(fill)) || !(compiling_module() |> add_function(init))) {
        errors := "can't add {fill_name}"
        return false
    }
    return true if (empty(spec.reclassify))
    var acts <- [for (i in range(n)); i > 0 && spec.rules[i - 1].action != null]
    return table_global(acts_table(spec), acts, at, errors)
}

//! the check after a reduce function that answers its action refused: the parse stops with the
//! action's text at its position; empty when no action refuses
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def private make_refusal(spec : BisonSpec; eof : int) : array<ExpressionPtr> {
    let p = spec.param
    var release <- make_release()
    return <- qmacro_block_to_array() {
        bison_parser::bison_refused($i(p), bison`at, bison`depth, bison`n, bison`term != -1 && bison`term != $v(eof))
        $b(release)
        return <- bison`none
    }
}

//! the call of the reduce function `bison`fn`, the check of its answer when some action refuses
def private make_call(spec : BisonSpec; t : LalrTables) : array<ExpressionPtr> {
    let p = spec.param
    if (spec.refuses) {
        var refusal <- make_refusal(spec, t.eof)
        return <- qmacro_block_to_array() {
            if (invoke(bison`fn, $i(p), bison`s, bison`depth)) {
                $b(refusal)
            }
        }
    }
    return <- qmacro_block_to_array() {
        invoke(bison`fn, $i(p), bison`s, bison`depth)
    }
}

//! the read of the reduce table at `bison`prod` and the call of a non-null entry; with counters a
//! null entry counts a free unit reduce
def private make_reduce_call(spec : BisonSpec; t : LalrTables) : array<ExpressionPtr> {
    let tab_reduce = table_ref("reduce")
    var call <- make_call(spec, t)
    var free <- tick(spec, BisonCount.free_units)
    if (empty(free)) {
        return <- qmacro_block_to_array() {
            let bison`fn = $i(tab_reduce)[bison`prod]
            if (bison`fn != null) {
                $b(call)
            }
        }
    }
    return <- qmacro_block_to_array() {
        let bison`fn = $i(tab_reduce)[bison`prod]
        if (bison`fn != null) {
            $b(call)
        } else {
            $b(free)
        }
    }
}

//! the reduce by table production `bison`prod`, its length `bison`n` read: one read of the reduce
//! table, the call of the entry unless it is null, the positions, the goto and the retag; no test
//! of the production's number
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private make_reduce_step(spec : BisonSpec; t : LalrTables; var retag : array<ExpressionPtr>) : array<ExpressionPtr> {
    let tab_acts = table_ref("acts")
    var dispatch : array<ExpressionPtr>
    dispatch |> push <| room_gate(spec, qmacro(bison`depth))
    dispatch |> push_from <| make_reduce_call(spec, t)
    dispatch |> push_from <| make_reduce_at(spec, t.eof)
    dispatch |> push_from <| make_goto(spec, t)
    if (!empty(retag)) {
        dispatch |> push_from <| qmacro_block_to_array() {
            if ($i(tab_acts)[bison`prod]) {
                $b(retag)
            }
        }
    }
    return <- dispatch
}

//! the goto after a reduce to the left-hand side of `bison`prod`: the state in the slot of the
//! right-hand side's first and in the top state's local, the stack's top just above it
[arch(at="../ARCHITECTURE_STACKS.md#stack-tops")]
def private make_goto(spec : BisonSpec; t : LalrTables) : array<ExpressionPtr> {
    let tab_goto = table_ref("goto")
    let tab_lhs = table_ref("lhs")
    var reads <- tick(spec, BisonCount.goto_reads)
    var writes <- tick(spec, BisonCount.state_writes)
    var write = slot_store("bison`states", qmacro(bison`depth), qmacro(bison`top))
    return <- qmacro_block_to_array() {
        $b(reads)
        bison`top = int($i(tab_goto)[bison`states[bison`depth - 1] * $v(t.nrules) + $i(tab_lhs)[bison`prod]])
        $b(writes)
        $e(write)
        bison`sp = bison`depth + 1
    }
}

//! the positions after a reduce, kept only with the position stack: the left-hand side's is its
//! right-hand side's first, already in its slot; an empty right-hand side's is the held token's, else
//! the lexer's, written in the slot it takes
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
def private make_reduce_at(spec : BisonSpec; eof : int) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (!spec.positions)
    let p = spec.param
    var write = slot_store("bison`at", qmacro(bison`depth), qmacro(bison`pos))
    return <- qmacro_block_to_array() {
        if (bison`n == 0) {
            let bison`pos = bison_parser::bison_rhs_at(bison`at, bison`depth, 0, 0, $i(p), bison`term != -1 && bison`term != $v(eof))
            $e(write)
        }
    }
}

//! `bison`term` set to the terminal of the token kind `kind` through the kind map of `kinds` entries,
//! -2 for a kind the grammar does not know - `bison_terminal`'s rule, written at the site with the map's
//! length a constant
def private terminal_set(tab_kind_terms : string; var kind : ExpressionPtr; kinds : int) : array<ExpressionPtr> {
    return <- qmacro_block_to_array() {
        let bison`kind_read = int($e(kind))
        bison`term = uint(bison`kind_read) < $v(uint(kinds)) ? int($i(tab_kind_terms)[bison`kind_read]) : -2
    }
}

//! the kind map's length: the largest token kind the grammar names, plus one - the length the map
//! is built with and the constant the driver's terminal reads compare with
def private kind_count(g : TextGrammar) : int {
    var top = -1
    for (k in g.term_kinds) {
        top = max(top, k)
    }
    return top + 1
}

//! the driver's read, made with no lookahead held: the lexer's token through the kind map, its `false`
//! as the end of input or its error, and the read-time stack marked, its kept states emptied
def private make_read(spec : BisonSpec; lexer, tab_kind_terms : string; kinds, eof : int) : array<ExpressionPtr> {
    let p = spec.param
    var release <- make_release()
    var calls <- tick(spec, BisonCount.lexer_calls)
    var terminal <- terminal_set(tab_kind_terms, qmacro($i(p).lexer.tok.kind), kinds)
    return <- qmacro_block_to_array() {
        $b(calls)
        if ($c(lexer)($i(p).lexer)) {
            $b(terminal)
        } elif ($i(p).lexer.failed) {
            bison_parser::bison_lexer_failed($i(p))
            $b(release)
            return <- bison`none
        } else {
            bison`term = $v(eof)
        }
        bison`low = bison`sp
        bison`nsaved = 0
    }
}

//! the `reclassify` hook's call after an action: with a token held, the hook's kind becomes the
//! token's and its terminal, and a changed kind counts as a read; empty when there is no hook
[arch(at="../ARCHITECTURE_MACRO.md#reclassify-hook")]
def private make_retag(p, hook, tab_kind_terms : string; kinds, eof : int) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (empty(hook))
    var terminal <- terminal_set(tab_kind_terms, qmacro(bison`kind), kinds)
    return <- qmacro_block_to_array() {
        if (bison`term != -1 && bison`term != $v(eof)) {
            let bison`kind = $c(hook)($i(p))
            if (bison`kind != $i(p).lexer.tok.kind) {
                $i(p).lexer.tok.kind = bison`kind
                $b(terminal)
                bison`low = bison`sp
                bison`nsaved = 0
            }
        }
    }
}

//! with the position stack, the refusal's read-time positions
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
def private make_refusal_at(positions : bool) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (!positions)
    return <- qmacro_block_to_array() {
        bison_parser::bison_refusal_at(bison`refusal, bison`at, bison`low, bison`saved_at, bison`nsaved)
    }
}

//! the refusal of a parse that took a terminal in the held token's place - a hook's answer or
//! `end_before`'s end of input: the token's kind restored, the default message at the token, read
//! from the stack it was read on; empty for a grammar that takes no terminal in a token's place
[arch(at="../ARCHITECTURE_ERRORS.md#end-before")]
def private make_restore(spec : BisonSpec; t : LalrTables; tab_names : string) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (empty(spec.on_error) && !spec.end_before)
    let p = spec.param
    let tab_action = table_ref("action")
    let tab_goto = table_ref("goto")
    let tab_lhs = table_ref("lhs")
    let tab_len = table_ref("len")
    let tab_kind_names = table_ref("kind_names")
    var release <- make_release()
    return <- qmacro_block_to_array() {
        if (bison`subbed) {
            $i(p).lexer.tok.kind = bison`orig_kind
            bison_parser::bison_error_at($i(p), bison`orig == $v(t.eof), -1, -1,
                           bison_parser::bison_default_text_at_read($i(p), $i(tab_names), $i(tab_kind_names), bison`orig,
                                                      $i(tab_action), $i(tab_goto), $i(tab_lhs), $i(tab_len), $v(t.nterms), $v(t.nrules),
                                                      bison`states, bison`low, bison`saved, bison`nsaved))
            $b(release)
            return <- bison`none
        }
    }
}

//! the driver's refusal of the held token: the default message, or with an `on_error` hook the
//! hook's answer - its text and position, or a terminal taken in place of the token
[arch(at="../ARCHITECTURE_ERRORS.md#error-hook")]
def private make_refused(spec : BisonSpec; t : LalrTables; tab_names, tab_kind_terms : string; var recell : array<ExpressionPtr>) : array<ExpressionPtr> {
    let p = spec.param
    let tab_action = table_ref("action")
    let tab_goto = table_ref("goto")
    let tab_lhs = table_ref("lhs")
    let tab_len = table_ref("len")
    let tab_defred = table_ref("defred")
    let tab_no_default = table_ref("no_default")
    let tab_kind_names = table_ref("kind_names")
    var release <- make_release()
    var restore <- make_restore(spec, t, tab_names)
    let here = LineInfo()
    var ans_text : ExpressionPtr = new ExprField(at = here, value = var_node("bison`ans", here), name := "text")
    var no_text = call_node("$::empty", [ans_text], here)
    if (empty(spec.on_error)) {
        return <- qmacro_block_to_array() {
            $b(restore)
            bison_parser::bison_error_at($i(p), bison`term == $v(t.eof), -1, -1,
                           bison_parser::bison_default_text_at_read($i(p), $i(tab_names), $i(tab_kind_names), bison`term,
                                                      $i(tab_action), $i(tab_goto), $i(tab_lhs), $i(tab_len), $v(t.nterms), $v(t.nrules),
                                                      bison`states, bison`low, bison`saved, bison`nsaved))
            $b(release)
            return <- bison`none
        }
    }
    let hook = spec.on_error
    var read_at <- make_refusal_at(spec.hook_positions)
    return <- qmacro_block_to_array() {
        $b(restore)
        let bison`bound = bison`act != 0
        bison_parser::bison_refusal(bison`refusal, $i(p), $i(tab_names), $i(tab_kind_names), bison`term, $v(t.eof), bison`bound,
                      bison`states, bison`sp, bison`low, bison`saved, bison`nsaved,
                      $i(tab_action), $i(tab_goto), $i(tab_lhs), $i(tab_len), $v(t.nterms), $v(t.nrules))
        $b(read_at)
        var bison`ans = $c(hook)($i(p), bison`refusal, $() : array<int> {
            return <- bison_parser::bison_expected($i(tab_action), $i(tab_goto), $i(tab_lhs), $i(tab_len), $v(t.nterms), $v(t.nrules),
                                     bison`states, bison`low, bison`saved, bison`nsaved)
        })
        let bison`sub = bison`bound ? -1 : bison_parser::bison_substitute($i(tab_kind_terms), $v(t.eof), bison`ans)
        if (bison`sub >= 0 && bison_parser::bison_action($i(tab_action), $i(tab_defred), $i(tab_no_default), $v(t.nterms),
                                           bison`top, bison`sub) != 0) {
            bison`subbed = true
            bison`orig = bison`term
            bison`orig_kind = $i(p).lexer.tok.kind
            if (bison`sub != $v(t.eof)) {
                $i(p).lexer.tok.kind = bison`ans.kind
            }
            bison`term = bison`sub
            $b(recell)
            continue
        }
        if ($e(no_text)) {
            bison`ans.text = bison_parser::bison_default_text_at_read($i(p), $i(tab_names), $i(tab_kind_names), bison`term,
                                                        $i(tab_action), $i(tab_goto), $i(tab_lhs), $i(tab_len), $v(t.nterms), $v(t.nrules),
                                                        bison`states, bison`low, bison`saved, bison`nsaved)
        }
        bison_parser::bison_error_at($i(p), bison`term == $v(t.eof), bison`ans.line, bison`ans.col, bison`ans.text, bison`ans.file)
        $b(release)
        return <- bison`none
    }
}

//! with `end_before = true`, the end of a parse before the held token its state cannot take: when
//! the tables take the end of input from the stack the token was read on, the end of input stands
//! in for it as a hook's `end_input` answer does - no refusal record, no hook, no name; the parse
//! that then cannot take it fails with the default message. Empty without the argument.
[arch(at="../ARCHITECTURE_ERRORS.md#end-before")]
def private make_end_before(spec : BisonSpec; t : LalrTables; var refuse : array<ExpressionPtr>; var recell : array<ExpressionPtr>) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (!spec.end_before)
    let p = spec.param
    let tab_action = table_ref("action")
    let tab_goto = table_ref("goto")
    let tab_lhs = table_ref("lhs")
    let tab_len = table_ref("len")
    let tab_defred = table_ref("defred")
    let tab_no_default = table_ref("no_default")
    let tab_names = table_ref("names")
    let tab_kind_names = table_ref("kind_names")
    var release <- make_release()
    var ends <- end_mark(spec)
    return <- qmacro_block_to_array() {
        if (bison`act == 0 && !bison`subbed && bison`term != $v(t.eof)
                && bison_parser::bison_takes_end($i(tab_action), $i(tab_goto), $i(tab_lhs), $i(tab_len), $v(t.nterms), $v(t.nrules),
                                    bison`states, bison`low, bison`saved, bison`nsaved, bison`probe, $v(t.eof))) {
            if (bison_parser::bison_action($i(tab_action), $i(tab_defred), $i(tab_no_default), $v(t.nterms), bison`top, $v(t.eof)) != 0) {
                $b(ends)
                bison`subbed = true
                bison`orig = bison`term
                bison`orig_kind = $i(p).lexer.tok.kind
                bison`term = $v(t.eof)
                $b(recell)
                continue
            }
            $b(refuse)
            bison_parser::bison_error_at($i(p), bison`term == $v(t.eof), -1, -1,
                           bison_parser::bison_default_text_at_read($i(p), $i(tab_names), $i(tab_kind_names), bison`term,
                                                      $i(tab_action), $i(tab_goto), $i(tab_lhs), $i(tab_len), $v(t.nterms), $v(t.nrules),
                                                      bison`states, bison`low, bison`saved, bison`nsaved))
            $b(release)
            return <- bison`none
        }
    }
}

//! the position stack's code, kept only when some action refuses or `positions = true`: the start
//! state's entry, a shift's write, and the read-time position of a state a reduce removes kept
struct private PositionCode {
    init : array<ExpressionPtr>
    shift : array<ExpressionPtr>
    keep : array<ExpressionPtr>
}

//! with read-time positions for the hook, the kept position of a state a reduce removes; none otherwise
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
def private make_keep_at(spec : BisonSpec) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (!spec.hook_positions)
    return <- [slot_store("bison`saved_at", qmacro(bison`nsaved), qmacro(bison`at[bison`low]))]
}

[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
def private make_positions(spec : BisonSpec) : PositionCode {
    var none : PositionCode
    return <- none if (!spec.positions)
    let p = spec.param
    var init <- slot_write(spec, "bison`at", qmacro(0), qmacro(bison_parser::BisonPos()), false)
    var shift <- qmacro_block_to_array() {
        let bison`pos = bison_parser::BisonPos(line = $i(p).lexer.tok.line, col = $i(p).lexer.tok.col, file = $i(p).lexer.file)
    }
    shift |> push <| slot_store("bison`at", qmacro(bison`sp), qmacro(bison`pos))
    return <- PositionCode(init <- init, shift <- shift, keep <- make_keep_at(spec))
}

//! with `end_before = true` and counters, the mark of a parse that took the end of input before a
//! token: the accept counts it in `ends_before`, a refusal after it does not; none otherwise
def private end_mark(spec : BisonSpec) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (!spec.end_before || !spec.counters)
    return <- qmacro_block_to_array() {
        bison`ended = true
    }
}

//! the end mark's local, false at a parse's start; none without the mark
def private end_decl(spec : BisonSpec) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (!spec.end_before || !spec.counters)
    return <- qmacro_block_to_array() {
        var bison`ended = false
    }
}

//! with an `on_error` hook, a substitution's code: a shift ends it, an end-of-input one that reaches
//! the accept leaves the token pending; with `end_before = true` and counters, the end mark's local
//! and its count at the accept
struct private SubstitutionCode {
    shift : array<ExpressionPtr>
    accept : array<ExpressionPtr>
    decl : array<ExpressionPtr>
}

[arch(at="../ARCHITECTURE_ERRORS.md#error-hook")]
def private make_substitution(spec : BisonSpec) : SubstitutionCode {
    var none : SubstitutionCode
    return <- none if (empty(spec.on_error) && !spec.end_before)
    let p = spec.param
    var shift <- qmacro_block_to_array() {
        bison`subbed = false
    }
    var accept <- qmacro_block_to_array() {
        $i(p).pending = bison`subbed
    }
    if (!empty(end_mark(spec))) {
        var ends <- tick(spec, BisonCount.ends_before)
        accept |> push_from <| qmacro_block_to_array() {
            if (bison`ended) {
                $b(ends)
            }
        }
    }
    return <- SubstitutionCode(shift <- shift, accept <- accept, decl <- end_decl(spec))
}

//! a parse's start on a parser whose last parse left the lexer's token pending: that token is held,
//! as if just read
[arch(at="../ARCHITECTURE_ERRORS.md#error-hook")]
def private make_resume(spec : BisonSpec; tab_kind_terms : string; kinds : int; var recell : array<ExpressionPtr>) : array<ExpressionPtr> {
    let p = spec.param
    var terminal <- terminal_set(tab_kind_terms, qmacro($i(p).lexer.tok.kind), kinds)
    return <- qmacro_block_to_array() {
        if ($i(p).pending) {
            $i(p).pending = false
            $b(terminal)
            bison`low = bison`sp
            $b(recell)
        }
    }
}

//! the accept: a parse an action marked failed by hand fails at the end of input, else the root's
//! value is returned; the stacks moved back either way
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def private make_accept(spec : BisonSpec; root_stack : string; var pending : array<ExpressionPtr>) : array<ExpressionPtr> {
    let p = spec.param
    var release <- make_release()
    var release_failed <- make_release()
    return <- qmacro_block_to_array() {
        if ($i(p).failed) {
            bison_parser::bison_failed_at_accept($i(p))
            $b(release_failed)
            return <- bison`none
        }
        $b(pending)
        var bison`root <- $i(root_stack)[bison`sp - 1]
        $b(release)
        return <- bison`root
    }
}

//! before a reduce cuts the stacks to `depth`: the read-time states and positions the cut removes
//! kept in `saved[0 .. nsaved)`, as `lr_keep_popped` keeps them, each write in a slot the room holds
[arch(at="../ARCHITECTURE.md#driver")]
def private make_keep(spec : BisonSpec; var keep_at : array<ExpressionPtr>) : array<ExpressionPtr> {
    var writes <- tick(spec, BisonCount.saved_writes)
    var write <- [slot_store("bison`saved", qmacro(bison`nsaved), qmacro(bison`states[bison`low]))]
    return <- qmacro_block_to_array() {
        while (bison`low > bison`depth) {
            $b(writes)
            bison`low--
            $b(write)
            $b(keep_at)
            bison`nsaved++
        }
    }
}

//! where `make_cell` is spelled: after a read or a terminal set (a known or an unknown kind), at the end of
//! a reduce (no terminal held as well), or where the terminal is known to have a cell
enum private CellForm {
    read
    held
    known
}

//! the cell's action on the held terminal, `lr_action`'s rule: the cell, or at an empty cell the default
//! reduce unless the cell is a `%nonassoc` error (looked up only in a grammar that has one); a kind the
//! grammar does not know, which has no cell, takes the default reduce alone, else 0. `known` is the
//! statements after a known terminal's action; `form` says which terminals reach it; `sfx` names the
//! locals, so the rule is spelled at several places of one function
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private make_cell(spec : BisonSpec; t : LalrTables; sfx : string; form : CellForm; var known : array<ExpressionPtr>) : array<ExpressionPtr> {
    let tab_action = table_ref("action")
    let tab_defred = table_ref("defred")
    let tab_no_default = table_ref("no_default")
    let cell = "bison`cell{sfx}"
    let defn = "bison`def{sfx}"
    var cells <- tick(spec, BisonCount.action_reads)
    var on_empty <- tick(spec, BisonCount.defred_reads)
    var on_unknown <- tick(spec, BisonCount.defred_reads)
    var may_default = qmacro($i(defn) >= 0)
    if (!empty(t.no_default)) {
        may_default = qmacro($e(may_default) && !($i(tab_no_default) |> builtin::key_exists($i(cell))))
    }
    var on_known <- qmacro_block_to_array() {
        $b(cells)
        let $i(cell) = bison`top * $v(t.nterms) + bison`term
        bison`act = int($i(tab_action)[$i(cell)])
        if (bison`act == 0) {
            $b(on_empty)
            let $i(defn) = int($i(tab_defred)[bison`top])
            if ($e(may_default)) {
                bison`act = $i(defn) == 0 ? $v(LALR_ACCEPT) : -1 - $i(defn)
            }
        }
    }
    on_known |> push_from(known)
    var unknown <- qmacro_block_to_array() {
        $b(on_unknown)
        let $i(defn) = int($i(tab_defred)[bison`top])
        bison`act = $i(defn) < 0 ? 0 : ($i(defn) == 0 ? $v(LALR_ACCEPT) : -1 - $i(defn))
    }
    return <- on_known if (form == CellForm.known)
    if (form == CellForm.held) {
        return <- qmacro_block_to_array() {
            if (bison`term >= 0) {
                $b(on_known)
            } elif (bison`term != -1) {
                $b(unknown)
            }
        }
    }
    return <- qmacro_block_to_array() {
        if (bison`term >= 0) {
            $b(on_known)
        } else {
            $b(unknown)
        }
    }
}

//! with a token held after a reduce, the free-unit reduces the new top takes on it, each where the loop
//! would take it - the bound tested, the goto read and written in the slot the unit's symbol keeps
//! (`depth`, as for any reduce of one symbol) - with the cell of each new top read; none for a grammar
//! no state of which takes a free unit's reduce. With a `reclassify` hook only while `low <= depth`: a
//! changed kind counts as a read, which puts the reduce's own state below `low`, and its unit then runs
//! as a loop turn, whose keep saves that state
[arch(at="../ARCHITECTURE_STACKS.md#unit-chain")]
def private make_chain(spec : BisonSpec; t : LalrTables) : array<ExpressionPtr> {
    var none : array<ExpressionPtr>
    return <- none if (!spec.chains)
    let tab_unit_act = table_ref("unit_act")
    let tab_unit_lhs = table_ref("unit_lhs")
    let tab_goto = table_ref("goto")
    var counts <- tick(spec, BisonCount.reductions)
    counts |> push_from <| tick(spec, BisonCount.free_units)
    counts |> push_from <| tick(spec, BisonCount.goto_reads)
    var writes <- tick(spec, BisonCount.state_writes)
    var write = slot_store("bison`states", qmacro(bison`depth), qmacro(bison`top))
    var cell <- make_cell(spec, t, "u", CellForm.known, none)
    var chain <- qmacro_block_to_array() {
        while (bison`act == int($i(tab_unit_act)[bison`top])) {
            if (bison`reduces >= $v(LR_MAX_REDUCES)) {
                break
            }
            $b(counts)
            bison`reduces++
            bison`top = int($i(tab_goto)[bison`states[bison`depth - 1] * $v(t.nrules) + $i(tab_unit_lhs)[bison`top]])
            $b(writes)
            $e(write)
            $b(cell)
        }
    }
    return <- chain if (empty(spec.reclassify))
    return <- qmacro_block_to_array() {
        if (bison`low <= bison`depth) {
            $b(chain)
        }
    }
}

//! the loop head on the top state's local: with no token held, `no_read[top]` - `lr_no_read_action`'s
//! answer at the state, evaluated by the macro: a defaulted state's reduce, else 0 - and on 0 the read
//! and the cell's action (`make_cell`); a held token's cell is read where it is set
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private make_look(spec : BisonSpec; t : LalrTables; var read : array<ExpressionPtr>) : array<ExpressionPtr> {
    let tab_no_read = table_ref("no_read")
    var counted <- tick(spec, BisonCount.defaulted_reads)
    var none : array<ExpressionPtr>
    var cell <- make_cell(spec, t, "", CellForm.read, none)
    return <- qmacro_block_to_array() {
        if (bison`term == -1) {
            $b(counted)
            bison`act = int($i(tab_no_read)[bison`top])
            if (bison`act == 0) {
                $b(read)
                $b(cell)
            }
        }
    }
}

//! with `counters = true`, the counts the driver loop makes itself; all empty otherwise
struct private LoopTicks {
    turn : array<ExpressionPtr>
    state_write : array<ExpressionPtr>
    shift : array<ExpressionPtr>
    accept : array<ExpressionPtr>
    refuse : array<ExpressionPtr>
    reduce : array<ExpressionPtr>
}

def private make_loop_ticks(spec : BisonSpec) : LoopTicks {
    var turn <- tick(spec, BisonCount.turns)
    var shift <- tick(spec, BisonCount.shifts)
    shift |> push_from <| tick(spec, BisonCount.token_writes)
    return <- LoopTicks(turn <- turn,
                        state_write <- tick(spec, BisonCount.state_writes), shift <- shift,
                        accept <- tick(spec, BisonCount.accepts), refuse <- tick(spec, BisonCount.refusals),
                        reduce <- tick(spec, BisonCount.reductions))
}

//! the shift of the held token: its state and the token written in slot `sp`, the lookahead dropped
def private make_shift(spec : BisonSpec; var at : array<ExpressionPtr>; var subst : array<ExpressionPtr>;
                       var c : LoopTicks) : array<ExpressionPtr> {
    let p = spec.param
    var room = room_gate(spec, qmacro(bison`sp))
    var state = slot_store("bison`states", qmacro(bison`sp), qmacro(bison`top))
    var token = slot_store("bison`toks", qmacro(bison`sp), qmacro($i(p).lexer.tok))
    return <- qmacro_block_to_array() {
        $b(c.shift)
        $b(c.state_write)
        bison`top = bison`act - 1
        $e(room)
        $e(state)
        $e(token)
        $b(at)
        bison`sp++
        bison`term = -1
        bison`reduces = 0
        $b(subst)
        continue
    }
}

//! the driver's run, under a `static_if` on the type checks' conjunction when there are checks, so a
//! class whose types disagree is reported by its check alone (`ARCHITECTURE_STACKS.md#unit-reduce`)
def private gated_run(checks : TypeChecks; var run : array<ExpressionPtr>; at : LineInfo) : array<ExpressionPtr> {
    return <- run if (empty(checks.flag))
    var none <- qmacro_block_to_array() {
        return <- bison`none
    }
    return <- static_gate(checks.flag, run, none, at)
}

//! a reduce below the bound: the production, its length and cut, the read-time states it removes kept,
//! the reduce step, then with a token held the next cell and the unit chain it starts
def private make_reduce_turn(spec : BisonSpec; t : LalrTables; kinds : int; var keep_at : array<ExpressionPtr>;
                             var counted : array<ExpressionPtr>) : array<ExpressionPtr> {
    let tab_len = table_ref("len")
    var retag <- make_retag(spec.param, spec.reclassify, table_ref("kind_terms"), kinds, t.eof)
    var reduce <- make_reduce_step(spec, t, retag)
    var keep <- make_keep(spec, keep_at)
    var reduced <- make_cell(spec, t, "r", CellForm.held, make_chain(spec, t))
    return <- qmacro_block_to_array() {
        $b(counted)
        bison`reduces++
        let bison`prod = -1 - bison`act
        let bison`n = int($i(tab_len)[bison`prod])
        let bison`depth = bison`sp - bison`n
        $b(keep)
        $b(reduce)
        $b(reduced)
        continue
    }
}

//! the parser function's body: the value stacks, then the loop that reduces by default in a
//! defaulted state, else reads a token when it needs one and shifts, reduces, accepts or fails on
//! its action
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def private make_driver(spec : BisonSpec; g : TextGrammar; t : LalrTables; vals : BisonValues; var checks : TypeChecks;
                        lexer : string; result_type : TypeDeclPtr; at : LineInfo) : ExpressionPtr {
    let tab_kind_terms = table_ref("kind_terms")
    let tab_names = table_ref("names")
    let root_stack = stack_name(vals, g.root)
    var stacks <- make_stacks(spec, at)
    var positions <- make_positions(spec)
    let kinds = kind_count(g)
    var rtype <- clone_type(result_type)
    var none : array<ExpressionPtr>
    var look <- make_look(spec, t, make_read(spec, lexer, tab_kind_terms, kinds, t.eof))
    var bound_read <- make_read(spec, lexer, tab_kind_terms, kinds, t.eof)
    bound_read |> push_from <| make_cell(spec, t, "b", CellForm.read, none)
    var refused <- make_refused(spec, t, tab_names, tab_kind_terms, make_cell(spec, t, "s", CellForm.read, none))
    var end_refuse <- tick(spec, BisonCount.refusals)
    var end_before <- make_end_before(spec, t, end_refuse, make_cell(spec, t, "e", CellForm.read, none))
    var head <- qmacro_block_to_array() {
        var bison`none : $t(rtype)
    }
    var subst <- make_substitution(spec)
    var resume <- make_resume(spec, tab_kind_terms, kinds, make_cell(spec, t, "p", CellForm.read, none))
    var c <- make_loop_ticks(spec)
    var reduce <- make_reduce_turn(spec, t, kinds, positions.keep, c.reduce)
    var shift <- make_shift(spec, positions.shift, subst.shift, c)
    var accept <- make_accept(spec, root_stack, subst.accept)
    var start <- slot_write(spec, "bison`states", qmacro(0), qmacro(0), false)
    var room <- room_set(at)
    var run <- qmacro_block_to_array() {
        $b(start)
        var bison`sp = 1
        var bison`nsaved = 0
        $b(positions.init)
        var bison`term = -1
        var bison`reduces = 0
        var bison`low = 0
        var bison`subbed = false
        var bison`orig = -1
        var bison`orig_kind = 0
        var bison`top = 0
        var bison`room = 0
        var bison`act = 0
        $b(room)
        $b(resume)
        while (true) {
            $b(c.turn)
            $b(look)
            if (bison`act < 0) {
                if (bison`reduces < $v(LR_MAX_REDUCES)) {
                    $b(reduce)
                } elif (bison`term == -1) {
                    $b(bound_read)
                }
            }
            if (bison`act > 0) {
                if (bison`act != $v(LALR_ACCEPT)) {
                    $b(shift)
                }
                $b(c.accept)
                $b(accept)
            }
            $b(end_before)
            $b(c.refuse)
            $b(refused)
        }
    }
    var blk = new ExprBlock(at = at)
    blk.list |> append_all(head)
    blk.list |> append_all(subst.decl)
    blk.list |> append_all(stacks)
    blk.list |> append_all(checks.asserts)
    blk.list |> append_all(gated_run(checks, run, at))
    var body : ExpressionPtr = blk
    force_generated(body, true)
    return body
}

//! the annotation's string argument `name`, or `absent`
def private string_arg(args : AnnotationArgumentList; name, absent : string) : string {
    let arg = find_arg(args, name)
    return arg is tString ? arg as tString : absent
}

//! The annotation's arguments: the token enum, the lexer, `expected` and `expected_rr` (-1 when
//! absent), `default_reduction` (`most` when absent), the `reclassify` and `on_error` hooks ("" when
//! absent), whether the dasLR1 core builds the tables (`builder`) and whether both builders do (`builder_check`).
struct private BisonArgs {
    tokens : string
    lexer : string
    reclassify : string
    on_error : string
    state_items : string
    counted : string
    positions : bool
    no_hook_positions : bool
    stack_reserve : int
    counters : bool
    end_before : bool
    expected : int
    expected_rr : int
    default_reduction : DefaultReduction
    core : bool
    builder_check : bool
    err : string
}

//! the `builder` and `builder_check` arguments, `err` when one has a value it does not take
def private builder_args(args : AnnotationArgumentList) : tuple<core : bool; check : bool; err : string> {
    let builder_arg = find_arg(args, "builder")
    let check_arg = find_arg(args, "builder_check")
    let builder = string_arg(args, "builder", "")
    var err = ""
    if (!(builder_arg is nothing) && builder != "lalr" && builder != "dasLR1") {
        err = "[bison] builder names what builds the tables: \"lalr\" or \"dasLR1\""
    } elif (!(check_arg is nothing) && !(check_arg is tBool)) {
        err = "[bison] builder_check = true builds the tables with both builders and compares them, a bool"
    }
    return (core = builder == "dasLR1", check = check_arg is tBool && check_arg as tBool, err = err)
}

//! the annotation's arguments; `err` when `tokens` or `lexer` is missing or `expected` is not an
//! int of 0 or more
def private bison_args(args : AnnotationArgumentList) : BisonArgs {
    var ba = BisonArgs(tokens = string_arg(args, "tokens", ""),
                       lexer = string_arg(args, "lexer", ""),
                       reclassify = string_arg(args, "reclassify", ""),
                       on_error = string_arg(args, "on_error", ""),
                       state_items = string_arg(args, "state_items", ""),
                       counted = string_arg(args, "counted", ""))
    let by = builder_args(args)
    ba.core = by.core
    ba.builder_check = by.check
    ba.err = by.err
    let expected_arg = find_arg(args, "expected")
    ba.expected = expected_arg is tInt ? expected_arg as tInt : -1
    let rr_arg = find_arg(args, "expected_rr")
    ba.expected_rr = rr_arg is tInt ? rr_arg as tInt : -1
    let hook_arg = find_arg(args, "reclassify")
    let on_error_arg = find_arg(args, "on_error")
    let items_arg = find_arg(args, "state_items")
    let positions_arg = find_arg(args, "positions")
    let reserve_arg = find_arg(args, "stack_reserve")
    ba.stack_reserve = reserve_arg is tInt ? reserve_arg as tInt : 0
    ba.positions = positions_arg is tBool && positions_arg as tBool
    ba.no_hook_positions = positions_arg is tBool && !(positions_arg as tBool)
    let counted_arg = find_arg(args, "counted")
    let counters_arg = find_arg(args, "counters")
    ba.counters = counters_arg is tBool && counters_arg as tBool
    let end_before_arg = find_arg(args, "end_before")
    ba.end_before = end_before_arg is tBool && end_before_arg as tBool
    if (empty(ba.tokens) || empty(ba.lexer)) {
        ba.err = "[bison] needs tokens = <the token enum> and lexer = <the scan function>"
    } elif (!(expected_arg is nothing) && ba.expected < 0) {
        ba.err = "[bison] expected = N takes the number of shift/reduce conflicts, an int of 0 or more"
    } elif (!(rr_arg is nothing) && ba.expected_rr < 0) {
        ba.err = "[bison] expected_rr = N takes the number of reduce/reduce conflicts, an int of 0 or more"
    } elif (!(hook_arg is nothing) && empty(ba.reclassify)) {
        ba.err = "[bison] reclassify = fn names the function that re-decides the held token's kind"
    } elif (!(on_error_arg is nothing) && empty(ba.on_error)) {
        ba.err = "[bison] on_error = fn names the function that words a refused token's error"
    } elif (!(items_arg is nothing) && empty(ba.state_items)) {
        ba.err = "[bison] state_items = \"name\" names the global the state -> kernel items table is emitted as"
    } elif (!(positions_arg is nothing) && !(positions_arg is tBool)) {
        ba.err = "[bison] positions = true keeps the position of every stack entry for the on_error hook, positions = false keeps none for it: a bool"
    } elif (!(counted_arg is nothing) && empty(ba.counted)) {
        ba.err = "[bison] counted = \"name\" names a second parse function over the same rules that counts its operations"
    } elif (!(counters_arg is nothing) && !(counters_arg is tBool)) {
        ba.err = "[bison] counters = true adds up the driver's operations in its context's counts, a bool"
    } elif (!(end_before_arg is nothing) && !(end_before_arg is tBool)) {
        ba.err = "[bison] end_before = true ends the parse before a token the end of input can stand for, a bool"
    } elif (ba.positions && empty(ba.on_error)) {
        ba.err = "[bison] positions = true keeps the stack's positions for the on_error hook, which needs on_error = fn"
    } elif (!(reserve_arg is nothing) && !(reserve_arg is tInt && ba.stack_reserve > 0)) {
        ba.err = "[bison] stack_reserve = N reserves every driver stack to N entries when the context starts, an int above 0"
    }
    let dr_arg = find_arg(args, "default_reduction")
    let dr = dr_arg is tString ? dr_arg as tString : ""
    if (dr == "consistent") {
        ba.default_reduction = DefaultReduction.consistent
    } elif (dr == "accepting") {
        ba.default_reduction = DefaultReduction.accepting
    } elif (!(dr_arg is nothing) && dr != "most" && empty(ba.err)) {
        ba.err = "[bison] default_reduction is bison's lr.default-reduction: \"most\", \"consistent\" or \"accepting\""
    }
    return ba
}

//! enum `name` as the compiling module sees it: its own, else the one module it requires (directly
//! or through a public require) that declares it; `err` when none or several do
def private visible_enum(name : string) : tuple<en : Enumeration?; err : string> {
    let here = compiling_module()
    var en : Enumeration? = here |> module_find_enumeration(name)
    return (en = en, err = "") if (en != null)
    var inscope owners : array<string>
    for_each_module(get_ptr(compiling_program())) $(m) {
        if (m != here && is_visible_directly(here, m)) {
            var found : Enumeration? = m |> module_find_enumeration(name)
            if (found != null) {
                en = found
                owners |> push(string(m.name))
            }
        }
    }
    if (length(owners) > 1) {
        return (en = null,
                err = "[bison] tokens = {name}: ambiguous, an enum of {join(owners, " and ")}")
    }
    return (en = en,
            err = en == null ? "[bison] tokens = {name}: no such enum the module sees" : "")
}

//! the members of enum `name` and their values, the token kinds; `err` when the module sees no
//! such enum or several, or a member's value is not a constant the parse gives
def private enum_kinds(name : string) : tuple<by_name : table<string; int>; err : string> {
    var res : tuple<by_name : table<string; int>; err : string>
    let vis = visible_enum(name)
    if (vis.en == null) {
        res.err = vis.err
        return <- res
    }
    let en = vis.en
    var next = 0l
    for (e in en.list) {
        var v = next
        if (e.value != null) {
            let lit = integer_literal(e.value)
            if (!lit.ok) {
                res.err = "[bison] tokens = {name}: the value of {e.name} is not an integer literal"
                return <- res
            }
            v = lit.value
        }
        if (v < -2147483648l || v > 2147483647l) {
            res.err = "[bison] tokens = {name}: {e.name} = {v} does not fit a token kind, an int"
            return <- res
        }
        res.by_name[string(e.name)] = int(v)
        next = v + 1l
    }
    return <- res
}

//! the value of an integer literal of any width or sign, `-` before one included
def private integer_literal(e : Expression const?) : tuple<ok : bool; value : int64> {
    if (e is ExprOp1 && (e as ExprOp1).op == "-") {
        let inner = integer_literal((e as ExprOp1).subexpr)
        return (ok = inner.ok, value = -inner.value)
    }
    return (ok = true, value = int64((e as ExprConstInt).value)) if (e is ExprConstInt)
    return (ok = true, value = int64((e as ExprConstInt8).value)) if (e is ExprConstInt8)
    return (ok = true, value = int64((e as ExprConstInt16).value)) if (e is ExprConstInt16)
    return (ok = true, value = (e as ExprConstInt64).value) if (e is ExprConstInt64)
    return (ok = true, value = int64((e as ExprConstUInt).value)) if (e is ExprConstUInt)
    return (ok = true, value = int64((e as ExprConstUInt8).value)) if (e is ExprConstUInt8)
    return (ok = true, value = int64((e as ExprConstUInt16).value)) if (e is ExprConstUInt16)
    return (ok = true, value = int64((e as ExprConstUInt64).value)) if (e is ExprConstUInt64)
    return (ok = false, value = 0l)
}

//! a failure that belongs to one line is reported at it; the annotation fails with a pointer to it
def private fail_line(msg : string; at : LineInfo; var errors : das_string) : bool {
    compiling_program() |> macro_error(at, msg)
    errors := "line {int(at.line)}: {msg}"
    return false
}

//! a failure that belongs to one call is reported at its line
def private fail_rule(msg : string; site : Expression const?; var errors : das_string) : bool {
    if (site == null) {
        errors := msg
        return false
    }
    return fail_line(msg, site.at, errors)
}

//! whether the compiling module arms the style lint: it sees `daslib/style_lint`, whose lint macro
//! then reports into the compile
def private style_lint_armed() : bool {
    let here = compiling_module()
    var armed = false
    for_each_module(get_ptr(compiling_program())) $(m) {
        if (m.name == "style_lint" && is_visible_directly(here, m)) {
            armed = true
        }
    }
    return armed
}

//! a compile warning at `at`, the way the style lint's are given: into the compile when the style
//! lint is armed (`macro_style_warning`), to the log otherwise
[arch(at="../ARCHITECTURE_MACRO.md#compile-time-tables")]
def private bison_warning(msg : string; at : LineInfo) {
    if (style_lint_armed()) {
        compiling_program() |> macro_style_warning(at, msg)
    } else {
        log_line(msg, at)
    }
}

def private log_line(msg : string; at : LineInfo) {
    to_log(LOG_WARNING, "{at.fileInfo.name}:{int(at.line)}: {msg}")
}

def private build_tables(core : bool; g : TextGrammar; policy : DefaultReduction) : LalrTables {
    return <- build_lalr_core(g.builder, g.root, policy) if (core)
    return <- build_lalr(g.builder, g.root, policy)
}

//! with `builder_check`, `built` against the other builder's tables: a difference fails the compile, a note is logged and
//! never a style warning, which would fail it too
[arch(at="../ARCHITECTURE.md#builder-option")]
def private check_builders(ba : BisonArgs; g : TextGrammar; built : LalrTables; func : FunctionPtr; var errors : das_string) : bool {
    return true if (!ba.builder_check)
    let head = "[bison] {func.name}: builder_check"
    if (empty(g.builder.term_names)) {
        log_line("{head}: not checked, the grammar declares no terminal and build_lalr builds it under either name", func.at)
        return true
    }
    let other <- build_tables(!ba.core, g, ba.default_reduction)
    let diff <- ba.core ? compare_builders(other, built, g.builder) : compare_builders(built, other, g.builder)
    for (note in diff.notes) {
        log_line("{head}: note: {note}", func.at)
    }
    return empty(diff.failure) || fail_line("{head}: {diff.failure}", func.at, errors)
}

//! whether `built` passes `builder_check` and is no refusal, which is reported at the first production of its rule
def private check_built(ba : BisonArgs; spec : BisonSpec; g : TextGrammar; built : LalrTables; func : FunctionPtr;
                        var errors : das_string) : bool {
    return false if (!check_builders(ba, g, built, func, errors))
    return true if (empty(built.err))
    let rule = g.builder.rule_index?[built.err_rule] ?? -1
    let at_rule = find_index_if(g.builder.prods) $(pr) => pr.lhs == rule
    return fail_rule("[bison] {built.err}", at_rule >= 0 ? spec.rules[at_rule].site : null, errors)
}

//! the conflicts precedence left to yacc's default: an error at the function when `expected` or
//! `expected_rr` (-1 when absent) misses them, a warning for the shift/reduce ones when there is no
//! `expected`, for all of them when neither is given
def private check_conflicts(name : string; report : PrecReport; expected, expected_rr : int; at : LineInfo;
                            var errors : das_string) : bool {
    if (expected >= 0 || expected_rr >= 0) {
        let mismatch = conflict_mismatch(name, report, expected, expected_rr)
        return fail_line(mismatch, at, errors) if (!empty(mismatch))
        if (expected < 0) {
            let warning = conflict_warning(name, report)
            bison_warning(warning, at) if (report.shift_reduce > 0)
        }
    } else {
        let warning = conflict_warning(name, report)
        bison_warning(warning, at) if (!empty(warning))
    }
    return true
}

//! the largest token kind a grammar may use: the kind map is an array indexed by kind
let private BISON_MAX_KIND = 65535

//! one past the largest kind of the token enum the kind names cover, at most `BISON_MAX_KIND` + 1
def private enum_kind_count(by_name : table<string; int>) : int {
    var count = 0
    for (v in values(by_name)) {
        count = v < count || v > BISON_MAX_KIND ? count : v + 1
    }
    return count
}

//! the private globals the driver reads: the tables, the kind map, the terminal names, and the
//! left-hand side and length of every table production
def private add_tables(spec : BisonSpec; g : TextGrammar; t : LalrTables; uc : UnitChain; at : LineInfo;
                       var errors : das_string) : bool {
    let f = spec.func_name
    let max_kind = kind_count(g) - 1
    if (max_kind < 0) {
        let msg = "[bison] the grammar names no token: a parser reads at least one named or quoted token"
        return fail_rule(msg, spec.rules[0].site, errors)
    }
    if (max_kind > BISON_MAX_KIND) {
        errors := "[bison] token kind {max_kind} is past {BISON_MAX_KIND}, the largest the kind map holds"
        return false
    }
    var kind_terms : array<int>
    kind_terms |> resize(max_kind + 1)
    for (k in kind_terms) {
        k = -2
    }
    for (term, k in count(), g.term_kinds) {
        if (k >= 0) {
            kind_terms[k] = term
        }
    }
    var names := t.term_names
    names[t.eof] = "end of input"
    let nkinds = spec.kind_count > max_kind ? spec.kind_count : max_kind + 1
    var kind_names <- [for (k in range(nkinds)); "token kind {k}"]
    let cols <- prod_columns(t)
    let no_default <- [for (c in keys(t.no_default)); c]
    let no_read <- [for (s in range(t.nstates)); lr_no_read_action(t.defaulted, t.defred, s, false, 0)]
    return false if (!add_state_items(spec, t, at, errors))
    return ((!uc.any || (int_table_global("{f}`bison`unit_act", uc.act, at, errors) && int_table_global("{f}`bison`unit_lhs", uc.lhs, at, errors)))
        && int_table_global("{f}`bison`action", t.action, at, errors)
        && int_table_global("{f}`bison`goto", t.goto_nt, at, errors)
        && int_table_global("{f}`bison`kind_terms", kind_terms, at, errors)
        && table_global("{f}`bison`names", names, at, errors)
        && table_global("{f}`bison`kind_names", kind_names, at, errors)
        && int_table_global("{f}`bison`lhs", cols.lhs, at, errors)
        && int_table_global("{f}`bison`len", cols.len, at, errors)
        && int_table_global("{f}`bison`defred", t.defred, at, errors)
        && int_table_global("{f}`bison`no_read", no_read, at, errors)
        && int_table_global("{f}`bison`no_default", no_default, at, errors, "bison_parser::bison_cell_set"))
}

//! per state, the reduce of a free unit - a one-symbol unit reduce that moves no value and runs nothing
//! (`unit_free`), with a `reclassify` hook one without an action - its default or else a cell of its row
//! takes, encoded as an action, else `nstates + 1` (a shift to a state no table has), and that unit's
//! left-hand side
struct private UnitChain {
    act : array<int>
    lhs : array<int>
    any : bool
}

def private chains_unit(spec : BisonSpec; vals : BisonValues; t : LalrTables; p : int) : bool {
    return (p > 0 && length(t.prods[p].rhs) == 1 && vals.unit_free[p - 1]
        && (empty(spec.reclassify) || spec.rules[p - 1].action == null))
}

[arch(at="../ARCHITECTURE_STACKS.md#unit-chain")]
def private unit_chain(spec : BisonSpec; vals : BisonValues; t : LalrTables) : UnitChain {
    var uc : UnitChain
    uc.act |> resize(t.nstates)
    uc.lhs |> resize(t.nstates)
    for (s in range(t.nstates)) {
        var p = chains_unit(spec, vals, t, t.defred[s]) ? t.defred[s] : -1
        for (term in range(t.nterms)) {
            break if (p > 0)
            let a = t.action[s * t.nterms + term]
            p = a < 0 && chains_unit(spec, vals, t, -1 - a) ? -1 - a : -1
        }
        uc.act[s] = p > 0 ? -1 - p : t.nstates + 1
        uc.lhs[s] = p > 0 ? t.prods[p].lhs : 0
        uc.any = uc.any || p > 0
    }
    return <- uc
}

//! with `state_items = "name"` the private global `name`: per state, its kernel items in words
[arch(at="../ARCHITECTURE.md#state-items")]
def private add_state_items(spec : BisonSpec; t : LalrTables; at : LineInfo; var errors : das_string) : bool {
    return true if (empty(spec.state_items))
    var items <- [for (s in range(t.nstates)); [for (it in state_items(t, s)); describe_item(t, it)]]
    return table_global(spec.state_items, items, at, errors)
}

//! the structure `t` names, null for any other type and for a name the parse left unresolved
def private struct_of(t : TypeDeclPtr) : Structure const? =>
    t != null && t.baseType == Type.tStructure ? t.structType : null

//! the lexer's token, as far as the parser struct of `func` resolves before inference: `kind` is
//! an `int` and every field copies, since the driver keeps each shifted token on a stack
[arch(at="../ARCHITECTURE_MACRO.md#lexer-contract")]
def private check_token(func : FunctionPtr; var errors : das_string) : bool {
    let parser = struct_of(func.arguments[0]._type)
    let lexer = parser != null ? find_structure_field(parser, "lexer") : null
    let lexer_st = lexer != null ? struct_of(lexer._type) : null
    let tok = lexer_st != null ? find_structure_field(lexer_st, "tok") : null
    let tok_st = tok != null ? struct_of(tok._type) : null
    return true if (tok_st == null)
    let name = "[bison] {func.name}: the lexer's token type {tok_st.name}"
    let kind = find_structure_field(tok_st, "kind")
    if (kind != null && kind._type.baseType != Type.tInt && kind._type.baseType != Type.alias) {
        return fail_line("{name} has kind : {describe(kind._type)}; the driver reads tok.kind as an int", func.at, errors)
    }
    for (f in tok_st.fields) {
        if (f._type.baseType != Type.alias && !f._type.canCopy) {
            return fail_line("{name} is not copyable (field {f.name}); a token must be a plain value - keep arrays out of it", func.at, errors)
        }
    }
    return true
}

//! the driver as `<func>_with`, the annotated function's body as its call, and the reduce functions;
//! the driver asserts `checks` and every run is gated on its flag
def private add_parse(spec : BisonSpec; g : TextGrammar; t : LalrTables; vals : BisonValues; lexer : string;
                      var checks : TypeChecks; var func : FunctionPtr; var errors : das_string) : bool {
    let parser <- clone_variable(func.arguments[0])
    let gates = TypeChecks(flag = checks.flag)
    var driver = make_driver(spec, g, t, vals, checks, lexer, func.result, func.at)
    return false if (!add_context_parse(spec, vals, t, func, driver, errors) || !add_room_grow(spec, func.at, errors))
    return add_reduces(spec, g, vals, gates, parser, func.at, errors)
}

//! with `counted = "name"` (nothing without it), the public parse function `name` over the same rules with counters on:
//! its own reduce functions, context and driver over the annotated function's tables, action
//! functions and type gate - it asserts no check itself - so a test pins the counts of the grammar it ships;
//! called before the annotated function's body is rewritten, while the rules' action blocks live
[arch(at="../ARCHITECTURE_STACKS.md#op-counters")]
def private add_counted(var spec : BisonSpec; name : string; g : TextGrammar; t : LalrTables; vals : BisonValues;
                        lexer : string; flag : string; func : FunctionPtr; var errors : das_string) : bool {
    return true if (empty(name))
    var twin <- clone_function(func)
    twin.name := name
    twin.annotations |> clear()
    let own = spec.func_name
    let own_counters = spec.counters
    spec.func_name = name
    spec.counters = true
    var gates = TypeChecks(flag = flag)
    let ok = add_parse(spec, g, t, vals, lexer, gates, twin, errors)
    spec.func_name = own
    spec.counters = own_counters
    return false if (!ok)
    if (!(compiling_module() |> add_function(twin))) {
        errors := "can't add {name}"
        return false
    }
    return true
}

//! the type checks, built once, with the gate's constant; then the counted twin, which asserts none of
//! them and is gated on the constant, and the annotated function's parse
def private add_parses(var spec : BisonSpec; counted : string; g : TextGrammar; t : LalrTables; vals : BisonValues;
                       lexer : string; var func : FunctionPtr; var errors : das_string) : bool {
    var checks <- make_type_checks(spec, g, vals, func.arguments[0]._type)
    return false if (!add_types_agree(checks, func.at, errors))
    return (add_counted(spec, counted, g, t, vals, lexer, checks.flag, func, errors)
        && add_parse(spec, g, t, vals, lexer, checks, func, errors))
}

//! the annotated function takes one argument, a parser struct - not a generic, since the struct types
//! the stacks and the actions
def private check_parser_arg(func : FunctionPtr; var errors : das_string) : bool {
    if (length(func.arguments) != 1) {
        errors := "[bison] takes one argument: var p : Parser"
        return false
    }
    if (func.arguments[0]._type.isAuto) {
        errors := "[bison] {func.name}: the parser argument is generic; a [bison] parser takes one parser struct, which types its stacks and actions"
        return false
    }
    return true
}

[function_macro(name="bison")]
class BisonMacro : AstFunctionAnnotation {
    def override apply(var func : FunctionPtr; var group : ModuleGroup;
                       var args : AnnotationArgumentList;
                       var errors : das_string) : bool {
        return false if (!check_parser_arg(func, errors))
        let ba = bison_args(args)
        if (!empty(ba.err)) {
            errors := ba.err
            return false
        }
        return false if (!check_token(func, errors))
        let lexer = ba.lexer
        let tk = enum_kinds(ba.tokens)
        if (!empty(tk.err)) {
            errors := tk.err
            return false
        }
        var spec = BisonSpec(func_name = string(func.name), tables = string(func.name), param = string(func.arguments[0].name),
                             reclassify = ba.reclassify, on_error = ba.on_error, state_items = ba.state_items)
        collect(spec, func.body as ExprBlock)
        spec.positions = spec.refuses || ba.positions
        spec.hook_positions = spec.positions && !empty(ba.on_error) && !ba.no_hook_positions
        spec.end_before = ba.end_before
        spec.kind_count = enum_kind_count(tk.by_name)
        return fail_rule(spec.err, spec.err_site, errors) if (!empty(spec.err))
        var inscope text_rules <- [for (r in spec.rules); TextRule(lhs = r.lhs, rhs = r.rhs)]
        var g <- grammar_from_text(text_rules, spec.precs, spec.root, tk.by_name)
        if (!empty(g.err)) {
            let prec_site = g.err_prec >= 0 ? spec.prec_sites[g.err_prec] : null
            let site = g.err_rule >= 0 ? spec.rules[g.err_rule].site : prec_site
            return fail_rule("[bison] {g.err}", site, errors)
        }
        let built <- build_tables(ba.core, g, ba.default_reduction)
        return false if (!check_built(ba, spec, g, built, func, errors))
        let res <- resolve_precedence(built, g.builder)
        return false if (!check_conflicts(spec.func_name, res.report, ba.expected, ba.expected_rr, func.at, errors))
        let vals <- plan_values(spec, g)
        return fail_rule(spec.err, spec.err_site, errors) if (!empty(spec.err))
        if (!vals.rule_yields[g.root]) {
            errors := "[bison] the root rule '{g.builder.rule_names[g.root]}' yields no value"
            return false
        }
        let uc <- unit_chain(spec, vals, res.tables)
        spec.chains = uc.any
        return false if (!add_tables(spec, g, res.tables, uc, func.at, errors))
        for (i, r in count(), spec.rules) {
            continue if (r.action == null)
            return false if (!add_action(spec, i, func.arguments[0]._type, errors))
        }
        spec.stacks <- driver_stacks(spec, vals)
        spec.room <- room_stacks(spec, g, vals)
        spec.stack_reserve = ba.stack_reserve
        spec.counters = ba.counters
        return add_parses(spec, ba.counted, g, res.tables, vals, lexer, func, errors)
    }
}
