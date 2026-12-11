options gen2
options indenting = 4

module _finalize_other shared public

require bison/bison_parser

// structs whose `finalize` lives in this module, for the lookup rows of `test_struct_finalize_lookup`:
// one public, one private; each counts its calls. The module requires bison_parser and no other
// module of the package, and drops a struct value through its public `bison_drop_value`.

var private g_fin = 0

struct LkOther {
    a : array<float>
    id : int
}

def finalize(var f : LkOther) {
    if (f.id != 0) {
        g_fin++
    }
    builtin::finalize(f.a)
}

struct LkPriv {
    a : array<float>
    id : int
}

def private finalize(var f : LkPriv) {
    if (f.id != 0) {
        g_fin++
    }
    builtin::finalize(f.a)
}

//! the calls of this module's `finalize`s
def lk_other_fin() : int => g_fin

//! a parser freed here, outside the generic `finalize` of `_finalize_lookup`
def lk_free_parser(var q : Parser) {
    unsafe {
        delete q
    }
}

struct LkBox {
    a : array<int>
}

//! the heap left by a struct value made and dropped by `bison_parser::bison_drop_value`
def lk_parser_only_drop() : int64 {
    let h0 = heap_bytes_allocated()
    var b : LkBox
    b.a |> push(1)
    bison_parser::bison_drop_value(b)
    return int64(heap_bytes_allocated()) - int64(h0)
}
