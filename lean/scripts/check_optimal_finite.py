"""Independently enumerate all surviving normalized or binary prefixes."""
from itertools import product


def periodic_suffix(word, period, length):
    if len(word) < length:
        return False
    suffix = word[-length:]
    return suffix[:-period] == suffix[period:]


def frontier_counts(alphabet, bound, ok):
    frontier = [""]
    counts = []
    for _ in range(bound):
        frontier = [p + c for p, c in product(frontier, alphabet) if ok(p + c)]
        counts.append(len(frontier))
    return counts


def ternary_ok(word):
    allowed = {"00", "01", "11", "12", "20"}
    return (
        (len(word) < 2 or word[-2:] in allowed)
        and not any(periodic_suffix(word, p, (9 * p + 3) // 4) for p in range(1, 9))
        and not any(periodic_suffix(word, p, 2 * p) for p in (3, 5))
    )


def binary_ok(word, targets, periods=()):
    forbidden = ("000", "111", "01010", "10101", "1001001", "0110110")
    return not word.endswith(forbidden + targets) and not any(
        periodic_suffix(word, p, n) for p, n in periods
    )


def main():
    ternary = frontier_counts("012", 21, ternary_ok)
    odd = frontier_counts(
        "01", 13, lambda w: binary_ok(w, ("0101", "1010", "10011001"))
    )
    even = frontier_counts(
        "01",
        16,
        lambda w: binary_ok(w, ("1010", "10011001", "01100110"), ((3, 7), (6, 14))),
    )
    assert ternary == [3, 5, 7, 10, 14, 17, 22, 29, 29, 27, 30, 28, 24, 21, 21, 22, 23, 14, 7, 2, 0]
    assert odd == [2, 4, 6, 8, 10, 14, 16, 15, 12, 8, 4, 1, 0]
    assert even == [2, 4, 6, 9, 12, 17, 18, 19, 18, 15, 12, 14, 14, 7, 2, 0]
    # Independently enumerate all 2^15 words with all prefixes tested.
    survivors = [
        w
        for bits in product("01", repeat=15)
        for w in ["".join(bits)]
        if all(
            binary_ok(w[:i], ("1010", "10011001", "01100110"), ((3, 7), (6, 14)))
            for i in range(1, 16)
        )
    ]
    assert survivors == ["001100101100100", "110110010110011"]
    assert all(w[0] == w[-1] and w.count("10") == 4 for w in survivors)
    print(f"even length-15 survivors: {survivors}")
    for label, counts in (("ternary", ternary), ("odd", odd), ("even", even)):
        print(f"{label}: {counts}")


if __name__ == "__main__":
    main()
