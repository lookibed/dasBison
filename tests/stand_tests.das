options gen2
options indenting = 4

require dastest/testing_boost public
require daslib/fio
require daslib/module_path

[test(description = "the README's stand tables are what stand/cells.tsv gives, every filled cell has its evidence, and the paired gate refuses a run whose control does not hold (stand/test_stand.py)", timeout = 120)]
def test_stand(t : T?) {
    if (!executable_on_path("python3")) {
        t |> skip("the stand's scripts need python3")
        return
    }
    var output : string
    let script = path_join(dir_name(get_this_module_dir()), "stand/test_stand.py")
    let rc = run_and_capture(["python3", "-B", script], output, 100.0)
    t |> equal(rc, 0, output)
}
