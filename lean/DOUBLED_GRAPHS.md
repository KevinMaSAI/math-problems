# Locally irregular two-edge-colorings of doubled graphs

[Manuscript](../preprints/doubled-graphs/paper.pdf) · [D4 source](../preprints/doubled-graphs/preprints/Locally-Irregular-Two-Edge-Colourings-of-Doubled-Graphs-October-28-2026/complements.tex) · [Lean entry point](MathProblems/DoubledGraphs/Main.lean) · [Build instructions](README.md#reproduce)

## Results and Lean declarations

Take the complement $G_k$ of the cycle on $0,\ldots,2k$ with chord $02$. For every integer $k\ge 2$ there is a legal colouring of $2G_k$ with $B(2k)\ne B(0)$. The five-vertex case supplies the missing even starting point.

| Result | Lean declarations |
| --- | --- |
| Exact colouring rule and obstruction to equal increments at equal pairs | [`Coloring.Legal`, `Coloring.equal_pair_blocks_extension`](MathProblems/DoubledGraphs/Basic.lean) |
| General four-vertex lift | [`complement_path_lift`](MathProblems/DoubledGraphs/LiftTheorem.lean) |
| Two initial colourings and the five-cycle example | [`base2_exists`, `base3_exists`, `obstructionCycle5_equal_interface`](MathProblems/DoubledGraphs/BaseCases.lean) |
| Identification of the next graph | [`familyLiftIso`](MathProblems/DoubledGraphs/CycleChordLift.lean) |
| Both induction chains | [`family_all_with_interface`, `family_all`, `family_odd`](MathProblems/DoubledGraphs/FamilyInduction.lean) |
| Vertex degrees and nonregularity | [`family_degree`, `family_not_regular`](MathProblems/DoubledGraphs/CycleChord.lean) |
| Number of edges and connectedness | [`family_card_edges`, `family_connected`](MathProblems/DoubledGraphs/FamilyStructure.lean) |
| Existence of a degree partition, its forced size and the parity obstruction | [`family_defective_partition_exists`, `family_defective_partition_card`, `family_parity_partition_obstruction`](MathProblems/DoubledGraphs/Partition.lean) |

## Scope

This development verifies the D4 theorem in `complements.tex` of
*Locally Irregular Two-Edge-Colourings of Doubled Graphs: Constructions,
Extensions, and Obstructions*. The manuscript states colorability for odd
parameters starting at 3. The strengthened family result covers **every
natural number k at least 2**, which is equivalent to all integer parameters
in that range. It includes an invariant on the ordered closing nonedge.
This does not prove the unrestricted doubled-graph conjecture or claim
priority over other work.

The underlying object is Mathlib's undirected, loopless `SimpleGraph`.
For each actual edge its weight is the number of red copies, in {0, 1, 2}.
A positive weight requires unequal red degrees. A weight below 2 requires
unequal blue degrees. Neither comparison is imposed when its color is absent.
For every vertex, red plus blue degree is twice the ordinary degree.

## Complement lift: mathematical proof

Let the old graph H have n at least 3 vertices, maximum degree at most
n − 3, and a legal doubled coloring. Let u and v be distinct and nonadjacent,
with different ordered color-degree pairs. Delete the edge uv in the
complement of H, add four fresh vertices a, b, c, d, and insert the path
u-a-b-c-d-v. Complement the result. Its old edges are unchanged, uv is
now an actual edge, all old-to-new edges except ua and vd are present, and
the only fresh-to-fresh edges are ac, bd and ad.

First assume the old blue degrees at u and v differ. Keep all old weights.
Set the weight of uv to 0. Give every actual old-to-b or old-to-c edge
weight 2 and every actual old-to-a or old-to-d edge weight 0.
Set the weights on ac, bd and ad to 1, 2 and 0, respectively. An ordinary
old vertex gains two red copies on each of two edges and two blue copies
on each of two edges. At u and v, uv supplies the blue contribution that
would have come from the one missing old-to-new edge. Thus each old vertex
gains (4,4). The new ordered pairs are

| Vertex | Red | Blue |
|---|---:|---:|
| a | 1 | 2n + 1 |
| b | 2n + 2 | 0 |
| c | 2n + 1 | 1 |
| d | 2 | 2n |

For a, the n − 1 old blue edges, one blue copy on ac, and two on ad
give 2n + 1. The edge ac gives its single red copy. For b, n old red edges
and bd give 2n + 2 red copies. For c, n old red edges and ac give
2n + 1 red copies, and ac gives one blue copy. For d, bd gives two
red copies, while n − 1 old blue edges and ad give 2n blue copies.

Each old final color degree is at most 2(n − 3) + 4 = 2n − 2.
Hence every pure red old-to-fresh edge and every pure blue old-to-fresh
edge joins distinct degrees in its own color. The comparisons among
old edges survive the common increments, and uv is legal by the blue
inequality. On ac, red 1 differs from 2n + 1 and blue 2n + 1 differs
from 1. On bd, the red degrees 2n + 2 and 2 differ. On ad, the blue
degrees 2n + 1 and 2n differ. These are all actual edges.
On the missing path, the outer two pairs differ in blue by the old
bound, and the three inner pairs are distinct by the table. The ordinary
old degrees increase by four and each fresh degree is n + 1. The new
graph has n + 4 vertices, so its maximum degree is at most n + 1.

If the original blue degrees at u and v agree, their red degrees differ.
Swap the colors (replace weight x by 2 − x on actual edges), apply
the preceding case, and swap back. The two swaps restore every old
weight, exchange the two equal increments, and preserve both legality
and inequality of the ordered pairs. Nonedge weights remain zero in the
formal representation.

## Canonical family and the strengthened induction

Write F_k for the cycle on 0 through 2k with chord 02, and G_k for its
complement. At k=2 the actual edges are 03, 13, 14, 24, with respective
weights 2, 2, 0, 0. The red degrees are (2,2,0,4,0) and blue degrees
are (0,2,2,0,4). Edges 03 and 13 compare red degrees 2 and 4.
Edges 14 and 24 compare blue degrees 2 and 4. Thus the coloring is
legal, and blue(4)=4 differs from blue(0)=0.

At k=3, in the actual-edge order 03, 04, 05, 13, 14, 15, 16, 24, 25,
26, 35, 36, 46, the weights are 2,2,2,0,0,0,0,0,2,0,1,0,1.
The red degrees are (6,0,2,3,3,5,1) and blue degrees are
(0,8,4,5,5,3,7). The seven pure blue edges have different endpoint
blue degrees. The four pure red edges have different endpoint red degrees.
the two mixed edges 35 and 46 pass both tests. In particular
blue(6)=7 differs from blue(0)=0.

The chord endpoints of F_k have degree three and all other vertices
have degree two, so G_k has maximum degree 2k − 2, which is exactly
its order minus three. For the step, choose u=2k and v=0. In the
complement, delete the closing cycle edge and subdivide it with the four
vertices labeled 2k+1 through 2k+4 in order. Precisely the closing edge
is replaced. The chord stays in place. Hence
the resulting actual graph is the canonical G_(k+2), with the specified labels. The new closing nonedge joins d to 0,
whose blue degrees are 2n and at most 2n − 2. This renews the stronger
blue inequality, so induction applies indefinitely. The two bases cover
the even and odd parameters, respectively.

## Supplementary observations

For an extension that adds a formerly absent edge, equal initial
endpoint pairs cannot be repaired by giving the two endpoints an
identical ordered increment. Their resulting red and blue degrees both
agree, and any actual doubled edge contains at least one color. On C5
the cyclic weights (0,0,1,1,2) are legal, but vertices 0 and 3 have
the same pair (2,2) and are nonadjacent. The restriction is on the
extension with equal increments. The five-cycle itself has a legal colouring.

The independent structure theorems give order 2k+1, size 2k²−k−2,
degrees 2k−3 at labels 0 and 2 and 2k−2 elsewhere, nonregularity, and
connectedness. For $k\ge 3$, consider partitions $(A,B)$ with
$\Delta(G_k[A])\le k-1$ and $\Delta(G_k[B])\le k-2$.
The ordinary defective partition exists for every such $k$. To construct one,
take B to consist of labels 0 through k−1, with A its complement.
Both sets have minimum induced degree at least one in F_k, which gives
the requested maximum induced degrees in G_k.

For any partition satisfying those degree bounds, the corresponding
minimum complement degrees are |A|−k and |B|−k+1. Because only two
vertices have complement degree three, these imply |A|≤k+2 and |B|≤k+1.
A subset of fewer than 2k vertices with induced minimum complement degree
two can contain none of the interior vertices of the long arc from 2 to
0. The inclusion of any interior vertex forces both of its cycle
neighbors, and propagation gives all 2k vertices of that arc. Such a
subset is therefore contained in the triangle 012. This rules out the
extreme sizes |B|=k−1 and |B|=k+1, since the larger side in each case
would have size at least four and induced minimum complement degree two.
Consequently |B|=k, including at k=3. The sum of all red degrees is even
(each red copy contributes twice), so when k is odd it is impossible for
B to be exactly the set of odd-red-degree vertices. This statement does
not require the weight assignment to be locally irregular.

## Independent Windows verification

The local build started with no project build artifacts and reused pinned external dependencies. All 142 proof modules under `MathProblems/` compiled from source with Lean 4.36.0. The 12 graph modules matched the supplied source archive byte for byte.

| Command | Result | Elapsed time |
| --- | --- | ---: |
| `lake build` | 4,904 jobs completed with warnings, including Mathlib import notices | 755.79 s |
| `python scripts/check_axioms.py` | 381 declarations passed, including 89 for doubled graphs | 25.12 s |
| `lake env lean Specification.lean` | 40 declarations checked, including six for doubled graphs | 25.53 s |

## Implementation and reproduction

The Lean proof was developed with OpenAI Dot on [this baseline](https://github.com/KevinMaSAI/math-problems/tree/9fa0310bc4367c1415e04f99c40bc8f6024a26bc). The [independent specification](Specification.lean) uses modular arithmetic to describe the cycle, and sums symmetric weights directly. It checks the all-parameter family, the complement operation and the lift with all five endpoint comparisons. A second check, `ExternalDoubledPartitionCheck`, states the two degree bounds for explicit complementary parts, derives both part sizes and rules out the parity prescription directly for symmetric red-copy counts. The [shared audit](Audit.lean) retains the previous 292 declarations and adds 89 for doubled graphs. The [finite checker](scripts/check_doubled_graphs.py) also exercises the branch where only the red degrees differ.

From the Lean project directory run:

```sh
bash scripts/get_cache.sh
lake build
lake env lean Audit.lean
python3 scripts/check_axioms.py
lake env lean Specification.lean
python3 -I -B scripts/check_doubled_graphs.py
```

The independent Python checker is a finite cross-check. Lean does not rely on its output. The all-parameter theorem uses induction and the verified graph
isomorphism. The admissible foundational dependencies are propext,
Classical.choice and Quot.sound.
