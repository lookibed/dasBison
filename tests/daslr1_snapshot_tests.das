options gen2
options indenting = 4

require dastest/testing_boost public
require _python_check

[test(description = "daslr1/_pinned holds the files daslr1/pin.json records, byte for byte, and the check names every damage of the copy or the record (daslr1/test_check.py)", timeout = 120)]
def test_daslr1_snapshot(t : T?) {
    python_check(t, "daslr1/test_check.py")
}
