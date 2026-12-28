# `TreewidthEdgeColoring`: Library Notes

Unconditional pure-kernel Lean 4 (`v4.35.0`, targeted Mathlib imports) formalization of the
sublinear-excess integral edge-coloring theorem `4(D - k)³ ≥ 27 D² → χ'(G) = D` for finite
simple graphs of treewidth at most `k`.

## Proof Architecture

1. **`Defs.lean`**: Core definitions (`maxDegree`, `IsProperEdgeColoring`, `IsEdgeColorable`,
   `chromaticIndex`, `TreeDecomposition`, `HasTreewidthLe`, `IsMinimalNonColorable`,
   `PartialColoring`, `PartialColoring.isTotalOn`, `PartialColoring.missing`) plus minimal
   non-colorable subgraph extraction and missing-color cardinality identities.
2. **`CubicThreshold.lean`**: Pure-algebraic proof of the cubic threshold inequality
   `cubic_threshold_strict` (via exact cubic concavity in `b ∈ [0, 1]` and positive degree-5
   endpoint polynomials in `w = h - 3`), `degree_condition_iff_rpow`,
   `sufficient_excess_explicit`, and `averaging_cubic_contradiction`.
3. **`Kempe.lean`**: Two-color Kempe subgraphs `kempeGraph`, degree-`≤ 2` component parity
   and unique degree-1 partner `kempePartner`, and involutive component switching `swapComp`.
4. **`CriticalLemmas.lean`**: Completely self-contained proofs of all three classical
   critical-graph lemmas (cited from Cao and Chen 2018 in the written proof):
   - the full multifan elementary property (`full_multifan_pairwise_disjoint` for arbitrary-fan
     pairwise disjointness and `multifan_disjoint_x` for disjointness from the center's missing
     colors `M(x)`) and its compared direct-reach corollary `multifan_missing_pairwise_disjoint`
     (A1, restricting to neighbors `z` reached directly via `c(xz) ∈ M(y)`),
   - Vizing's Adjacency Lemma (`vizing_adjacency_lemma`, Lemma 2),
   - 4-vertex Kierstead path overlap bound (`kierstead_four_vertex_overlap_le_one`, Lemma 3),
     including the case `d(x) = d(z) = D`.
5. **`Averaging.lean`**: Finite coloring-space averaging over `H - xy`, proving the mark
   budget identity `(1)`, the Kempe-path involution balance identity `(2)` for `t ∉ {x, y}`, the pointwise
   minus-mark bound `(3)`, and the averaging inequality `(4)`.
6. **`Treewidth.lean`**: Rooted tree decomposition ancestry, unique minimum-depth `bagTop`,
   the later-neighbor property and local steps for the component boundary argument, `D < 2k` (`maxDegree_lt_two_mul_treewidth`),
   first-prefix center selection `(5)`, and reached-neighbor bag intersection bound `(6)`.
7. **`Main.lean`**: Combines all modules to prove `chromaticIndex_eq_maxDegree_of_treewidth_le`
   and `chromaticIndex_eq_maxDegree_of_rpow`.
8. **`Sanity.lean`**: Affirmative and negative definition tests on empty graphs, `K₃`,
   `C₅`, and `K_{1, 10}`, plus 6 kernel-bound hypothesis-satisfiability witnesses.
9. **`Verify.lean`**: Kernel `#check` and `#print axioms` checks over the 104 explicitly listed
   public theorems and lemmas in `TreewidthEdgeColoring` (all 8 compared declarations plus 96
   supporting library lemmas; `Sanity.lean` tests are built separately).

## Trust Boundary

All 8 compared declarations (2 main theorems + 2 equivalent-form conversions + 4 supporting
lemmas) are proved unconditionally in pure-kernel Lean 4 with zero `sorry` outside
`Challenge.lean`, zero `native_decide`, zero external hypotheses, and Lean's standard three
axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
