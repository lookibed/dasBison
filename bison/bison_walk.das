options gen2
options indenting = 4
options strict_smart_pointers = true

module bison_walk shared public

require daslib/ast_boost

// The field walk `bison_parser::bison_drop_value` runs on a struct whose finalizer daslang would
// generate, as a `typeinfo` trait both the runtime module and the macro module can require.

//! whether the generated finalizer of a struct deletes `fl`, as daslang decides it: a field that
//! needs a delete, is not constant, not `@do_not_delete` and not a captured reference
def private generated_deletes(fl : FieldDeclaration) : bool {
    return (!fl._type.flags.constant && !fl.flags.capturedConstant && fl._type.needDelete
        && !fl.flags.doNotDelete && !fl.flags.capturedRef
        && !(fl._type.isPointer && fl._type.firstType != null && fl._type.firstType.flags.constant))
}

//! `typeinfo bison_walk::bison_field_drops(value)`: the drops of the fields of struct `value` its
//! generated finalizer deletes, each by `bison_parser::bison_drop_value`, iterators first as that
//! finalizer orders them
[arch(at="../ARCHITECTURE_STACKS.md#value-drops"), typeinfo_macro(name="bison_field_drops")]
class private BisonFieldDrops : AstTypeInfoMacro {
    def override getAstChange(expr : ExprTypeInfo?; var errors : das_string) : ExpressionPtr {
        if (expr.subexpr == null || expr.typeexpr == null || expr.typeexpr.structType == null) {
            errors := "a struct value expected"
            return null
        }
        var drops = new ExprBlock(at = expr.at)
        for (iterators_first in [true, false]) {
            for (fl in expr.typeexpr.structType.fields) {
                if (generated_deletes(fl) && fl._type.isIterator == iterators_first) {
                    var call = new ExprCall(at = expr.at, name := "bison_parser::bison_drop_value")
                    call.arguments |> push <| new ExprField(at = expr.at, value = clone_expression(expr.subexpr), name := fl.name)
                    drops.list |> push(call)
                }
            }
        }
        return drops
    }
}
