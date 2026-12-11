options gen2
options indenting = 4

module _compile_issues shared public

require daslib/ast
require daslib/rtti
require dastest/testing_boost
require strings

//! a source file the compile reads from memory: its path and its text
typedef VirtualFile = tuple<name : string; text : string>

//! compiles `text` as the virtual file `name`; "" when it compiled clean, the issue text otherwise
def compile_issues(name, text : string) : string {
    let none : array<VirtualFile>
    return compile_issues(name, text, none)
}

//! compiles `text` as the virtual file `name` beside the virtual files `others` it may require;
//! `lint_check` compiles it the way a lint runner does
def compile_issues(name, text : string; others : array<VirtualFile>;
                   lint_check : bool = false) : string {
    var out = ""
    var inscope access <- make_file_access("")
    for (f in others) {
        set_file_source(access, f.name, f.text)
    }
    set_file_source(access, name, text)
    using() $(var mg : ModuleGroup) {
        using() $(var cop : CodeOfPolicies) {
            cop.lint_check = lint_check
            compile_file(name, access, unsafe(addr(mg)), cop) $(ok; _program; issues) {
                out = ok ? "" : string(issues)
            }
        }
    }
    return out
}

//! compiles `text` as the virtual file `name` beside the virtual files `others` it may require and
//! starts it - its globals initialized and its `[init]` functions run, its required modules' too;
//! "" when both went clean, the compile's or the start's error text otherwise
def start_issues(name, text : string; others : array<VirtualFile>) : string {
    var out = ""
    var inscope access <- make_file_access("")
    for (f in others) {
        set_file_source(access, f.name, f.text)
    }
    set_file_source(access, name, text)
    using() $(var mg : ModuleGroup) {
        using() $(var cop : CodeOfPolicies) {
            compile_file(name, access, unsafe(addr(mg)), cop) $(ok; program; issues) {
                if (!ok) {
                    out = string(issues)
                    return
                }
                simulate(program) $(sok; _context; serrors) {
                    out = sok ? "" : "start failed: {serrors}"
                }
            }
        }
    }
    return out
}

//! `issues` holds `text`; the failure shows every issue
def has_issue(t : T?; issues, text : string) {
    t |> success(find(issues, text) >= 0, issues)
}

//! compiles `text` as the virtual file `name` and returns the types of the arguments of the function
//! `func` it declares, each followed by "; ", or the issue text when it did not compile
def compiled_arg_types(name, text, func : string) : string {
    var out = ""
    var inscope access <- make_file_access("")
    set_file_source(access, name, text)
    using() $(var mg : ModuleGroup) {
        using() $(var cop : CodeOfPolicies) {
            compile_file(name, access, unsafe(addr(mg)), cop) $(ok; program; issues) {
                if (!ok) {
                    out = string(issues)
                    return
                }
                for_each_function(get_this_module(program), func) $(fn) {
                    for (a in fn.arguments) {
                        out += "{describe(a._type)}; "
                    }
                }
            }
        }
    }
    return out
}

//! compiles `text` as the virtual file `name` and hands `blk` the body of the function `func` it
//! declares; the issue text when it did not compile, else ""
def compiled_body(name, text, func : string; blk : block<(body : Expression?) : void>) : string {
    var out = ""
    var inscope access <- make_file_access("")
    set_file_source(access, name, text)
    using() $(var mg : ModuleGroup) {
        using() $(var cop : CodeOfPolicies) {
            compile_file(name, access, unsafe(addr(mg)), cop) $(ok; program; issues) {
                if (!ok) {
                    out = string(issues)
                    return
                }
                for_each_function(get_this_module(program), func) $(fn) {
                    invoke(blk, fn.body)
                }
            }
        }
    }
    return out
}
