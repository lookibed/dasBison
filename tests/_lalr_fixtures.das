options gen2
options indenting = 4

module _lalr_fixtures shared public

require bison/lalr
require dastest/testing_boost
require daslib/apply
require daslib/strings_boost
require daslib/json_boost

//! `lhs ::= words` into `gb`: a word starting with an upper-case letter is a rule, any other a
//! terminal; the production's index in the builder
def prod(var gb : LalrBuilder; lhs : string; text : string) : int {
    var inscope rhs : array<int>
    var inscope words <- split(text, " ")
    for (w in words) {
        continue if (empty(w))
        let c = first_character(w)
        rhs |> push(c >= 'A' && c <= 'Z' ? rule_sym(rule_id(gb, w)) : term_sym(term_id(gb, w)))
    }
    add_production(gb, rule_id(gb, lhs), rhs)
    return length(gb.prods) - 1
}

//! the terminal ids of the words of `text`: a word that is no terminal of `gb` is `num` when the
//! grammar has one, else -1
def tokens(gb : LalrBuilder; text : string) : array<int> {
    let unknown = gb.term_index?["num"] ?? -1
    return <- [for (w in split(text, " ")); gb.term_index?[w] ?? unknown; where !empty(w)]
}

//! `S ::= if C then S | if C then S else S | other`, `C ::= cond`
def dangling_else() : LalrBuilder {
    var gb : LalrBuilder
    prod(gb, "S", "if C then S")
    prod(gb, "S", "if C then S else S")
    prod(gb, "S", "other")
    prod(gb, "C", "cond")
    return <- gb
}

//! the live heap bytes `n` runs of `blk` leave
def heap_left(n : int; blk : block<() : void>) : uint64 {
    let before = heap_bytes_allocated()
    for (_ in range(n)) {
        invoke(blk)
    }
    return heap_bytes_allocated() - before
}

//! the live heap `blk` leaves is flat: after a warm-up of 3 runs, 10 runs and then 20 runs leave
//! 0 bytes each
def expect_heap_flat(t : T?; name : string; blk : block<() : void>) {
    heap_left(3, blk)
    t |> equal(heap_left(10, blk), 0ul, name)
    t |> equal(heap_left(20, blk), 0ul, name)
}

//! the actions of the table cell `cell`, the kept one first
def cell_actions(t : LalrTables; cell : int) : array<int> {
    var acts <- [t.action[cell]]
    t.alt |> get(cell) $(more) {
        acts |> push_from(more)
    }
    return <- acts
}

//! the names of the fields `a` and `b` differ in, "" for equal tables; every field of `LalrTables` is compared
def tables_diff(a, b : LalrTables) : string {
    let fa <- table_fields(a)
    let fb <- table_fields(b)
    return join([for (x, y in fa, fb); x.name; where x.text != y.text], " ")
}

def private table_fields(t : LalrTables) : array<tuple<name : string; text : string>> {
    var fields : array<tuple<name : string; text : string>>
    apply(t) $(name : string; field) {
        static_if (typeinfo is_table(field)) {
            var cells <- [for (c in keys(field)); c]
            sort(cells)
            fields |> push((name = name, text = join([for (c in cells); "{c}: {cell_actions(t, c)}"], "; ")))
        } else {
            fields |> push((name = name, text = sprint_json(field, false)))
        }
    }
    return <- fields
}
