options gen2
options indenting = 4

require dastest/testing_boost public
require _python_check

[test(description = "the README's stand tables are what stand/cells.tsv gives, every filled cell has its evidence, and the paired gate refuses a run whose control does not hold (stand/test_stand.py)", timeout = 120)]
def test_stand(t : T?) {
    python_check(t, "stand/test_stand.py")
}
