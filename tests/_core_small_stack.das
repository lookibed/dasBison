options gen2
options indenting = 4
options stack = 8192

require bison/core_tables
require bison/lalr

[export]
def main() {
    var ops : LalrBuilder
    let s = rule_id(ops, "S")
    let plus = term_id(ops, "+")
    add_production(ops, s, [rule_sym(s), plus, rule_sym(s)])
    add_production(ops, s, [term_id(ops, "x")])
    var none : LalrBuilder
    let nothing : array<int>
    add_production(none, rule_id(none, "S"), nothing)
    for (gb in [unsafe(addr(ops)), unsafe(addr(none))]) {
        let tb <- build_lalr_core(*gb, 0, DefaultReduction.most)
        print("{tb.nstates} states, {tb.conflicts} conflicts\n")
    }
}
