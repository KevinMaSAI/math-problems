#!/usr/bin/env python3
"""Independent finite cross-checks for the doubled-graph formalization.

These checks are not invoked by Lean and are not a proof of the infinite-family
theorem. They start from both explicit bases and verify each lifted instance
against an independently rebuilt cycle-plus-chord complement.
"""
from itertools import combinations
from typing import Dict, Iterable, List, Tuple

Edge = Tuple[int, int]
Coloring = Dict[Edge, int]


def edge(x: int, y: int) -> Edge:
    return (min(x, y), max(x, y))


def canonical_edges(k: int) -> set[Edge]:
    n = 2 * k + 1
    forbidden = {edge(i, (i + 1) % n) for i in range(n)} | {(0, 2)}
    return set(combinations(range(n), 2)) - forbidden


def pair_degrees(n: int, g: Coloring) -> List[Tuple[int, int]]:
    r, b = [0] * n, [0] * n
    for (u, v), w in g.items():
        assert 0 <= u < v < n and w in (0, 1, 2)
        r[u] += w
        r[v] += w
        b[u] += 2 - w
        b[v] += 2 - w
    return list(zip(r, b))


def verify_legal(n: int, g: Coloring) -> List[Tuple[int, int]]:
    pairs = pair_degrees(n, g)
    for (u, v), w in g.items():
        assert w == 0 or pairs[u][0] != pairs[v][0], (u, v, w, pairs[u], pairs[v])
        assert w == 2 or pairs[u][1] != pairs[v][1], (u, v, w, pairs[u], pairs[v])
    return pairs


def verify_family(k: int, g: Coloring) -> List[Tuple[int, int]]:
    n = 2 * k + 1
    assert set(g) == canonical_edges(k)
    assert len(g) == 2 * k * k - k - 2
    p = verify_legal(n, g)
    assert p[n - 1][1] != p[0][1]
    assert [sum(x) for x in p] == [
        2 * (2 * k - (3 if i in (0, 2) else 2)) for i in range(n)
    ]
    return p


def swap(g: Coloring) -> Coloring:
    return {e: 2 - w for e, w in g.items()}


def lift(n: int, g: Coloring, u: int, v: int) -> Coloring:
    assert n >= 3 and u != v and edge(u, v) not in g
    prior = verify_legal(n, g)
    assert max(sum(p) for p in prior) <= 2 * (n - 3)
    assert prior[u] != prior[v]
    swapped = prior[u][1] == prior[v][1]
    h = swap(g) if swapped else g.copy()
    a, b, c, d = range(n, n + 4)
    path = {edge(u, a), edge(a, b), edge(b, c), edge(c, d), edge(d, v)}
    h[edge(u, v)] = 0
    for i in range(n):
        for j, w in ((a, 0), (b, 2), (c, 2), (d, 0)):
            if edge(i, j) not in path:
                h[edge(i, j)] = w
    h.update({edge(a, c): 1, edge(b, d): 2, edge(a, d): 0})
    explicit_pairs = [(1, 2 * n + 1), (2 * n + 2, 0), (2 * n + 1, 1), (2, 2 * n)]
    assert pair_degrees(n + 4, h)[n:] == explicit_pairs
    h = swap(h) if swapped else h
    complement = set(combinations(range(n), 2)) - set(g) - {edge(u, v)}
    independent_edges = set(combinations(range(n + 4), 2)) - (complement | path)
    assert set(h) == independent_edges
    assert all(h[e] == w for e, w in g.items())
    p = verify_legal(n + 4, h)
    assert p[:n] == [(r + 4, b + 4) for r, b in prior]
    assert max(sum(x) for x in p) <= 2 * (n + 1)
    assert all(p[i] != p[j] for i, j in path)
    if not swapped:
        assert p[d][1] > p[v][1]
    return h


def run(k: int, edges: Iterable[Edge], weights: Iterable[int],
        red: List[int], blue: List[int]) -> None:
    g = dict(zip(edges, weights, strict=True))
    assert verify_family(k, g) == list(zip(red, blue))
    print(f"k = {k} base: explicit degrees, weights, and legality verified.")
    for _ in range(5):
        n = 2 * k + 1
        g = lift(n, g, n - 1, 0)
        k += 2
        verify_family(k, g)
        print(f"k = {k}: canonical graph, D4 assertions, legality, and blue interface verified.")


if __name__ == "__main__":
    edges2 = [(0, 3), (1, 3), (1, 4), (2, 4)]
    edges3 = [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6),
              (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6)]
    run(2, edges2, [2, 2, 0, 0], [2, 2, 0, 4, 0], [0, 2, 2, 0, 4])
    run(3, edges3, [2, 2, 2, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1],
        [6, 0, 2, 3, 3, 5, 1], [0, 8, 4, 5, 5, 3, 7])
    example = dict(zip((edge(i, (i + 1) % 5) for i in range(5)), [0, 0, 1, 1, 2]))
    pairs = verify_legal(5, example)
    assert pairs[0] == pairs[3] == (2, 2) and (0, 3) not in example
    print("C5: equal nonadjacent interface verified.")
    five = dict(zip(edges2, [2, 2, 0, 0], strict=True))
    swap_case = swap(five)
    swap_pairs = verify_legal(5, swap_case)
    assert swap_pairs[1][1] == swap_pairs[0][1] and swap_pairs[1][0] != swap_pairs[0][0]
    assert lift(5, swap_case, 1, 0) == swap(lift(5, five, 1, 0))
    print("D4 swap branch: the red-only interface verified.")
