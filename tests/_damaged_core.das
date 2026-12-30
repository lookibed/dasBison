options gen2
options indenting = 4

require daslib/fio
require daslib/module_path
require daslib/strings_boost
require _compile_issues

//! `text` with `from` made `to`; a text that holds it not exactly once stops the run
def edited(text, from, to : string) : string {
    if (length(split(text, from)) != 2) {
        panic("the core does not hold once: {from}")
    }
    return replace(text, from, to)
}

//! Three grammars, one that builds, one refused and one that names no token, under the `[bison]` arguments of each line
//! of the output, over a pinned core whose empty gotos are -2 and whose refusals say `(damaged)`. The core is a shared
//! module: a process that has loaded it whole keeps it.
[export]
def main() {
    let core = path_join(dir_name(get_this_module_dir()), "daslr1/_pinned/lr1/lr1_core.das")
    let gotos = edited(fread(core), "        g.goto_nt[i] = -1\n", "        g.goto_nt[i] = -2\n")
    let text = edited(gotos, "derives no terminal string\"\n", "derives no terminal string (damaged)\"\n")
    let head = ("options gen2\nrequire flex/flex_macro\nrequire bison/bison_macro\nenum Tok \{\n    NUM = 256\n\}\n"
        + "[flex]\ndef lx(var lx : FlexLexer) : bool \{\n    rule(\"[0-9]+\") \{\n        lx |> emit(256)\n    \}\n\}\n")
    for (name, rule in ["built", "refused", "tokenless"],
                       ["rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1", "rule(\"e\", \"e NUM\") <| $(e : int; n : FlexToken) => 1",
                        "rule(\"e\", \"\") <| $() => 1"]) {
        for (args in ["", ", builder = \"dasLR1\"", ", builder_check = true", ", builder = \"dasLR1\", builder_check = true"]) {
            let src = "{head}[bison(tokens = Tok, lexer = lx{args})]\ndef calc(var p : Parser) : int \{\n    {rule}\n\}\n"
            let issues = compile_issues("damaged.das", src, [(name = core, text = text)])
            print("{name}{args}: {replace(issues, "\n", " ")}\n")
        }
    }
}
