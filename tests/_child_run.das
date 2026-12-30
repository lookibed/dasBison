options gen2
options indenting = 4

module _child_run shared public

require daslib/clargs
require daslib/fio
require daslib/module_path
require dastest/testing_boost

//! runs the program `name` of this folder in a process of its own, over the packages this one was given, without the
//! module cache: its exit code and its output
def run_das(name : string) : tuple<rc : int; output : string> {
    let raw <- get_command_line_arguments()
    var inscope args <- [get_host_binary(), "-no-module-cache", "-dasroot", get_das_root()]
    for (i in range(length(raw) - 1)) {
        break if (raw[i] == "--")
        if (raw[i] == "-load_module") {
            args |> push(raw[i])
            args |> push(raw[i + 1])
        }
    }
    args |> push(path_join(get_this_module_dir(), name))
    let env : array<string>
    var output : string
    let rc = run_and_capture(args, test_temp_dir(), env, output, 200.0)
    return (rc = rc, output = output)
}
