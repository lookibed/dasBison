options gen2
options indenting = 4

require dastest/testing_boost public
require daslib/clargs
require daslib/fio
require daslib/module_path
require daslib/strings_boost
require _python_check

[test(description = "daslr1/_pinned holds the files daslr1/pin.json records, byte for byte, and the check names every damage of the copy or the record (daslr1/test_check.py)", timeout = 120)]
def test_daslr1_snapshot(t : T?) {
    python_check(t, "daslr1/test_check.py")
}

//! the value of the line `key: value` of `text`, "" without one
def private line_value(text, key : string) : string {
    for (line in split(text, "\n")) {
        return strip(slice(line, length(key) + 2)) if (starts_with(line, "{key}: "))
    }
    return ""
}

//! A child process per run: a compile that finds the other core already loaded in its process reports no clash and
//! serves one core under both requires, so only a fresh process tells.
[test(description = "one program holds the pinned core and the daslang's own lr1, each serving its functions from its own file: in a fresh process without the module cache, with it empty, and read back from it", timeout = 1200)]
def test_core_beside_shipped_lr1(t : T?) {
    let here = get_this_module_dir()
    let env : array<string>
    for (run in ["-no-module-cache", "cache written", "cache read"]) {
        var inscope args <- [get_host_binary(), "-dasroot", get_das_root(), path_join(here, "_core_names.das")]
        if (run == "-no-module-cache") {
            args |> push(run, 1)
        }
        var output : string
        let rc = run_and_capture(args, test_temp_dir(), env, output, 100.0)
        if (find(output, "missing prerequisite 'lr1/lr1'") >= 0) {
            t |> skip("this daslang has no lr1/lr1")
            return
        }
        t |> equal(rc, 0, "{run}: {output}")
        let pinned = line_value(output, "lr1_core")
        let shipped = line_value(output, "lr1")
        t |> success(ends_with(pinned, "daslr1/_pinned/lr1/lr1_core.das"), "{run}: {output}")
        t |> success(ends_with(shipped, "/lr1.das"), "{run}: {output}")
    }
    t |> success(stat(path_join(test_temp_dir(), ".cache")).is_dir, "the runs without the switch use the module cache")
}
