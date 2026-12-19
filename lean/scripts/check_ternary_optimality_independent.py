"""Reproduce the small-window facts by direct slicing, independently of Lean."""
from itertools import product


def factors(w):
    return {w[i:j] for i in range(len(w) + 1) for j in range(i, len(w) + 1)}


def period(w, p):
    return w[:-p] == w[p:]


def data(w):
    substrings = factors(w)
    palindromes = {v for v in substrings if v == v[::-1]}
    square_lengths = {
        len(v) // 2
        for v in substrings
        if v and len(v) % 2 == 0 and period(v, len(v) // 2)
    }
    violations = {(v, p) for v in substrings for p in range(1, 4 * len(v) // 9 + 1)
                  if period(v, p)}
    return palindromes, square_lengths, violations


def exhaustive_small(n, unrestricted=False):
    good = bad = 0
    for v in product("012", repeat=n):
        palindromes, squares, violations = data("".join(v))
        if len(palindromes) <= 6 and not violations:
            good += 1
            bad += not (squares if unrestricted else squares & {1, 3, 5})
    return good, bad


def suffix_ok(w, period_limit, square_lengths):
    for p in square_lengths:
        if len(w) >= 2 * p and w[-2*p:-p] == w[-p:]:
            return False
    for p in range(1, period_limit + 1):
        length = (9 * p + 3) // 4
        if len(w) >= length and period(w[-length:], p):
            return False
    return True


def frontier(n, alphabet, keep):
    words, counts = [""], []
    for _ in range(n):
        words = [w+c for w in words for c in alphabet if keep(w+c)]
        counts.append(len(words))
    return counts


def keep10(w):
    pals = {v for v in factors(w) if len(v) <= 5 and v == v[::-1]}
    return len(pals) <= 6 and suffix_ok(w, 5, (1, 3, 5))


def keep21(w):
    return ((len(w) < 2 or w[-2:] in {"00", "01", "11", "12", "20"})
            and suffix_ok(w, 8, (3, 5)))


B = ("000", "111", "01010", "10101", "1001001", "0110110")
ODD = ("0101", "1010", "10011001")
EVEN = ("1010", "10011001", "01100110")
EXTRA = ("0010010", "1011011", "00101100101100", "01011001011001",
         "01100101100101", "10010110010110", "10110010110010", "11001011001011")


def period_suffix(w, length, p):
    return len(w) >= length and period(w[-length:], p)


def binary_checks(n, squares, forbid_periods=False, extra=()):
    return frontier(n, "01", lambda w: not w.endswith(B + squares + extra)
                    and (not forbid_periods or not (
                        period_suffix(w, 7, 3) or period_suffix(w, 14, 6))))


def main():
    for w, expected in (
        ("010120101", ({"", "0", "1", "2", "010", "101"}, {2}, set())),
        ("00120012201200122001", ({"", "0", "1", "2", "00", "22"}, {1, 4, 8}, set())),
    ):
        p, sq, violations = actual = data(w)
        assert actual == expected, (w, actual, expected)
        print(w, "palindromes", sorted(p), "square roots", sorted(sq),
              "cutoff violations", len(violations))

    for n, expected in ((9, (420, 30)), (10, (450, 0))):
        result = exhaustive_small(n)
        assert result == expected, (n, result, expected)
        print("full enumeration", n, 3**n, *result)

    for n, expected in ((7, (270, 18)), (8, (372, 0))):
        result = exhaustive_small(n, unrestricted=True)
        assert result == expected, (n, result, expected)
        print("unrestricted roots, full enumeration", n, 3**n, *result)
    assert data("1012010") == ({"", "0", "1", "2", "010", "101"}, set(), set())

    expected_frontiers = [
        ("ternary-10", frontier(10, "012", keep10), [3, 6, 12, 24, 42, 48, 48, 42, 36, 0]),
        ("ternary-21", frontier(21, "012", keep21), [3, 5, 7, 10, 14, 17, 22, 29, 29, 27, 30,
                                                     28, 24, 21, 21, 22, 23, 14, 7, 2, 0]),
        ("binary-13", binary_checks(13, ODD), [2, 4, 6, 8, 10, 14, 16, 15, 12, 8, 4, 1, 0]),
        ("binary-16", binary_checks(16, EVEN, True), [2, 4, 6, 9, 12, 17, 18, 19, 18, 15,
                                                      12, 14, 14, 7, 2, 0]),
    ]
    for label, actual, expected in expected_frontiers:
        assert actual == expected, (label, actual, expected)
        print(label, actual)
    assert all(period(w, 3 if len(w) == 7 else 6) for w in EXTRA)
    assert binary_checks(16, EVEN, extra=EXTRA)[-1] == 0
    print("Eight explicit extra factors independently discharge the 16-bit search.")


if __name__ == "__main__":
    main()
