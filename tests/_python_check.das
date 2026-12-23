options gen2
options indenting = 4

module _python_check shared public

require dastest/testing_boost public
require daslib/fio
require daslib/module_path

//! runs the package's python script `script` (a path from the package's root); its output is the failure's text
def python_check(t : T?; script : string) {
    if (!executable_on_path("python3")) {
        t |> skip("{script} needs python3")
        return
    }
    var output : string
    let rc = run_and_capture(["python3", "-B", path_join(dir_name(get_this_module_dir()), script)], output, 100.0)
    t |> equal(rc, 0, output)
}
