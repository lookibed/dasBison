options gen2
options indenting = 4

require ../daslr1/_pinned/lr1/lr1_core.das
require lr1/lr1
require daslib/rtti

//! the file the program's function `f` was compiled from
def file_of(f) : string {
    let at = get_function_address(get_function_mangled_name_hash(f), this_context())
    return string(unsafe(reinterpret<SimFunction const?>(at)).lineInfo.fileInfo.name)
}

[export]
def main() {
    var pinned : lr1_core::GrammarBuilder
    var shipped : lr1::GrammarBuilder
    print("ids: {lr1_core::term_id(pinned, "x")} {lr1_core::rule_id(pinned, "S")} {lr1::rule_id(shipped, "S")}\n")
    print("lr1_core: {file_of(@@lr1_core::rule_id)}\n")
    print("lr1: {file_of(@@lr1::rule_id)}\n")
}
