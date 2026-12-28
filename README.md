# Integral Edge Coloring with a Sublinear Excess Over Treewidth

Unconditional pure-kernel Lean 4 (`v4.35.0`, targeted Mathlib imports) formalization
packaged for the Palomar Registry. For every integer `k ≥ 0` and every finite simple
undirected graph `G` of treewidth at most `k` with maximum degree `D = Δ(G)` (taken as `0`
for an empty graph), it proves that `4(D - k)³ ≥ 27 D²` — equivalently
`D - k ≥ 3(D / 2)^{2/3}` — implies `χ'(G) = D`, yielding an explicit sufficient degree
threshold `k + 3(k / 2)^{2/3} + 3(k / 2)^{1/3} + 7`. All three classical critical-graph
edge-coloring lemmas used in the proof (the multifan elementary property, Vizing's Adjacency
Lemma, and the 4-vertex Kierstead path overlap bound) are proved from first principles with
zero external hypotheses.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion destination:** https://mathdiscoveries.org/results/arxiv-1603-05018-chromatic-index-treewidth-and-m-synthesis
- **License:** Apache-2.0

## Compared Declarations (`Challenge.lean`, 8 compared declarations)

Two main theorems (`comparator-roles.json` role `core`):

- `TreewidthEdgeColoring.chromaticIndex_eq_maxDegree_of_treewidth_le` (**C1**): for every integer `k ≥ 0` and finite simple graph `G` of treewidth at most `k`, `4(Δ(G) - k)³ ≥ 27 Δ(G)²` implies `χ'(G) = Δ(G)`.
- `TreewidthEdgeColoring.sufficient_excess_explicit` (**C4**): explicit two-sided threshold bracket showing `D ≥ k + 3(k/2)^{2/3} + 3(k/2)^{1/3} + 7` suffices for `4(D - k)³ ≥ 27 D²`, while `D ≥ k + 3(k/2)^{2/3}` is necessary for the cubic condition.

Two equivalent-form conversions (`comparator-roles.json` role `aux`):

- `TreewidthEdgeColoring.degree_condition_iff_rpow` (**C2**): exact equivalence `4(D - k)³ ≥ 27 D² ↔ D - k ≥ 3(D / 2)^{2/3}` for all `D, k : ℕ`.
- `TreewidthEdgeColoring.chromaticIndex_eq_maxDegree_of_rpow` (**C3**): immediate real fractional-power restatement `Δ(G) - k ≥ 3(Δ(G) / 2)^{2/3} → χ'(G) = Δ(G)` combining C1 and C2.

Four supporting lemmas (`comparator-roles.json` role `aux`):

- `TreewidthEdgeColoring.multifan_missing_pairwise_disjoint` (**A1**): the direct-reach multifan disjointness corollary (in a finite simple graph `H` with `Δ(H) ≤ D` that is not `D`-edge-colorable although every proper spanning subgraph is, for any edge `xy` and any proper `D`-edge-coloring `c` of `H - xy`, the missing color sets of `x`, `y`, and all neighbors `z` reached directly via `c(xz) ∈ M(y)` are pairwise disjoint); the full arbitrary-fan elementary property is established in the supporting library (`TreewidthEdgeColoring/CriticalLemmas.lean`) by `full_multifan_pairwise_disjoint` (arbitrary-fan pairwise disjointness) and `multifan_disjoint_x` (disjointness from the center's missing colors `M(x)`).
- `TreewidthEdgeColoring.vizing_adjacency_lemma` (**A2**): Vizing's Adjacency Lemma (in a finite simple graph `H` with `Δ(H) ≤ D` that is not `D`-edge-colorable although every proper spanning subgraph is, for any edge `xy`, `x` has at least `D - d(y) + 1` neighbors other than `y` of degree `D`).
- `TreewidthEdgeColoring.kierstead_four_vertex_overlap_le_one` (**A3**): the 4-vertex Kierstead path overlap bound: in a finite simple graph `H` with `Δ(H) ≤ D` that is not `D`-edge-colorable although every proper spanning subgraph is, for pairwise distinct vertices `y, x, z, t`, an edge `xy`, and a proper `D`-edge-coloring `c` of `H - xy` with `c(xz) ∈ M(y)` and `c(zt) ∈ M(x) ∪ M(y)`, `|M(t) ∩ (M(x) ∪ M(y))| ≤ 1` (including `d(x) = d(z) = D`).
- `TreewidthEdgeColoring.cubic_threshold_strict` (**A4**): the strict cubic threshold inequality (Lemma 8 of the companion manuscript) for all real `h > 3` and `b ∈ [0, 1]`.

## Scope and Caveats

- This formalization proves partial progress toward Conjecture 2 of Bruhn, Gellert, and Lang (`arXiv:1603.05018v3`, E-JC 25(2) #P2.23, 2018), which conjectures `χ'(G) = Δ(G)` whenever `Δ(G) ≥ k + √k`; the gap between `3(k/2)^{2/3} + O(k^{1/3})` and `√k` remains open.
- Comparing the least integer `D` satisfying `4(D - k)³ ≥ 27 D²` against Bruhn, Gellert, and Lang's linear bound `2k - 1` (`k ≥ 4`), the cubic threshold is larger for `4 ≤ k ≤ 28`, ties `2k - 1` at `k = 29` (`D = 57`) and `k = 30` (`D = 59`), and is strictly smaller for `k ≥ 31` (`D = 60` vs. `61`, verified by the companion manuscript's arithmetic diagnostics and elementary polynomial remark outside the 8 Lean declarations).

## Definition Domain Conventions

- Graphs are Mathlib `SimpleGraph V` on any finite type `V` (`[Fintype V] [DecidableEq V] [DecidableRel G.Adj]`), forbidding loops and parallel edges.
- `maxDegree G` is `Finset.univ.sup (fun v => G.degree v)` (evaluating to `0` on empty vertex sets).
- `IsProperEdgeColoring G r c` maps unordered edges `G.edgeSet → Fin r` with distinct colors on any two distinct edges incident to a common vertex; `chromaticIndex G` is `sInf {r : ℕ | IsEdgeColorable G r}`.
- `HasTreewidthLe G k` requires a finite nonempty tree `T` on `Fin m` (`m > 0`) with bags of size `≤ k + 1` covering all vertices and edges such that the bags containing any given vertex induce a connected subtree.
- The integer cubic condition `27 * (D : ℤ)² ≤ 4 * ((D : ℤ) - (k : ℤ))³` uses `ℤ` to avoid natural-number subtraction truncation when `D < k`.

## Files

- `Challenge.lean`: tactic-free public definitions (10 definitions/structures) and all 8 compared theorem stubs (`sorry` placeholders for Palomar Comparator).
- `Solution.lean`: re-exports `TreewidthEdgeColoring` matching all 8 compared theorems in `comparator.json`.
- `TreewidthEdgeColoring.lean`: root barrel re-exporting all proof modules.
- `TreewidthEdgeColoring/Defs.lean`: core definitions and elementary degree, coloring, minimal-subgraph, and missing-color lemmas.
- `TreewidthEdgeColoring/CubicThreshold.lean`: algebraic proof of `cubic_threshold_strict`, `degree_condition_iff_rpow`, `sufficient_excess_explicit`, and `averaging_cubic_contradiction`.
- `TreewidthEdgeColoring/Kempe.lean`: two-color Kempe subgraphs, component parity and unique degree-1 partners, and involutive component switching.
- `TreewidthEdgeColoring/CriticalLemmas.lean`: self-contained proofs of the full multifan elementary property (`full_multifan_pairwise_disjoint` for arbitrary-fan pairwise disjointness and `multifan_disjoint_x` for disjointness from the center's missing colors `M(x)`), the compared direct-reach corollary `multifan_missing_pairwise_disjoint` (A1), `vizing_adjacency_lemma` (A2), and `kierstead_four_vertex_overlap_le_one` (A3).
- `TreewidthEdgeColoring/Averaging.lean`: mark budget identity `(1)`, Kempe-exchange involution balance identity `(2)` for `t ∉ {x, y}`, pointwise minus-mark bound `(3)`, and averaging inequality `(4)`.
- `TreewidthEdgeColoring/Treewidth.lean`: rooted tree decomposition ancestry, `bagTop`, the later-neighbor property and local steps for the component boundary argument, `D < 2k`, prefix center selection `(5)`, and reached-neighbor bag intersection bound `(6)`.
- `TreewidthEdgeColoring/Main.lean`: assembly of `chromaticIndex_eq_maxDegree_of_treewidth_le` and `chromaticIndex_eq_maxDegree_of_rpow`.
- `TreewidthEdgeColoring/Verify.lean`: kernel `#check` and `#print axioms` audit over the 104 explicitly listed public theorems and lemmas in `TreewidthEdgeColoring` (all 8 compared theorems plus 96 supporting library lemmas; `Sanity.lean` tests are built separately).
- `TreewidthEdgeColoring/Sanity.lean`: affirmative and negative definition tests on empty graphs, `K₃` (Class 2 and treewidth 2 boundary), `C₅`, and star `K_{1, 10}`, plus 6 kernel-bound hypothesis-satisfiability witnesses, one for each compared declaration with substantive hypothesis binders.
- `TreewidthEdgeColoring/BARRIERS.md`: records zero outside-Lean barriers.

## Build and Check

```bash
lake exe cache get
lake build
lake env lean TreewidthEdgeColoring/Verify.lean
lake build TreewidthEdgeColoring.Sanity
```

`lake build` compiles `TreewidthEdgeColoring`, `Challenge`, and `Solution`. `Verify.lean` verifies kernel axioms across the 104 explicitly listed public theorems and lemmas (including all 8 compared theorems; `Sanity.lean` tests are built separately), confirming only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` outside `Challenge.lean` and zero `native_decide`. Independent `Challenge`/`Solution` equivalence checking runs via Palomar Comparator after submission.

## Prior Work

- Bruhn, Gellert, and Lang, [Chromatic index, treewidth and maximum degree](https://arxiv.org/abs/1603.05018), `arXiv:1603.05018v3`, *Electronic Journal of Combinatorics* 25(2), #P2.23 (`doi:10.37236/6042`, 2018) — poses Conjecture 2 (`Δ ≥ k + √k → χ'(G) = Δ`), proves the fractional relaxation, and proves the integral bound `Δ ≥ 2k - 1` for `k ≥ 4`.
- Cao and Chen, [On the average degree of edge chromatic critical graphs](https://doi.org/10.1016/j.jctb.2020.04.004), *Journal of Combinatorial Theory, Series B* 147, 299–338 (`doi:10.1016/j.jctb.2020.04.004`, 2021; published JCTB PDF unread; actually consulted [2018 author preprint](https://math.gsu.edu/gchen/files/2018/CaoChen2018-1.pdf), pp. 1–7 and 28–30 read verbatim, Lemmas 1(a), 2, and 3 on pp. 3–4) — source for the multifan, Vizing adjacency, and 4-vertex Kierstead path critical-graph lemmas cited in the written proof (proved self-containedly in this Lean 4 package).
- Gellert, [On problems related to graph colouring](https://doi.org/10.18725/oparu-4547), PhD thesis, Universität Ulm (`doi:10.18725/oparu-4547`, 2017) — studies the same conjecture and fractional relaxation.
- Bruhn, Lang, and Stein, [List edge-colouring and total colouring in graphs of low treewidth](https://arxiv.org/abs/1311.2969), `arXiv:1311.2969v1` (2013/2016) — proves list chromatic index equals `Δ` when `Δ ≥ (k + 3)²/2` and total chromatic number `Δ + 1` when `k ≥ 3` and `Δ ≥ 3k - 3`; Lemma 3 (attributed there to Meeks and Scott) is a rooted tree-decomposition structural precursor to `Treewidth.lean`.
- Lang, [On the list chromatic index of graphs of tree-width 3 and maximum degree at least 7](https://arxiv.org/abs/1504.02122), `arXiv:1504.02122` (2015) — treats fixed treewidth `k = 3`.
- Juvan, Mohar, and Thomas, [List edge-colorings of series-parallel graphs](https://doi.org/10.37236/1474), *Electronic Journal of Combinatorics* 6, #R42 (`doi:10.37236/1474`, 1999) — proves list edge-colorability for treewidth `≤ 2` and `Δ ≥ 3`.
- Zhou, Nakano, and Nishizeki, [Edge-coloring partial k-trees](https://doi.org/10.1006/jagm.1996.0061), *Journal of Algorithms* 21(3), 598–617 (1996) — classical `Δ ≥ 2k` bound and linear-time coloring.
- Vizing, [The chromatic class of a multigraph](https://doi.org/10.1007/bf01885700), *Cybernetics* 1(3), 32–41 (1965) — foundational edge-coloring theorem (`χ'(G) ∈ {Δ, Δ + 1}` for finite simple graphs; `χ'(G) ≤ Δ + μ` for loopless multigraphs of maximum edge multiplicity `μ`).
- Vizing, [Critical graphs with given chromatic class](https://zbmath.org/0171.44902) (Russian), *Metody Diskret. Analiz.* 5, 9–17 (1965), `Zbl 0171.44902` (secondary attribution via Bruhn–Gellert–Lang 2018 and Cao–Chen 2018) — primary attribution for edge-critical graphs and Vizing's Adjacency Lemma.
- Meeks and Scott, [The parameterised complexity of list problems on graphs of bounded treewidth](https://arxiv.org/abs/1110.4077), `arXiv:1110.4077` (2011; cited via Bruhn–Lang–Stein 2016 Lemma 3) — original attribution for the rooted deepest-top-bag substructure.
- Stiebitz, Scheide, Toft, and Favrholdt, *Graph Edge Coloring: Vizing's Theorem and Goldberg's Conjecture*, John Wiley & Sons, Hoboken, NJ (2012), ISBN 978-1-118-09137-1 (secondary attribution via Cao–Chen–Jing–Shan `arXiv:2004.00734v1` Section 3.1 / Lemma 3.1(a) citing Theorem 2.1, and Cao–Luo–Miao–Zhao `arXiv:2301.02140v1` Lemmas 5.1(a) and 5.3; monograph text unread) — primary source for the full multifan elementary property (`full_multifan_pairwise_disjoint` / `multifan_disjoint_x` in `CriticalLemmas.lean`, proved self-containedly here and used for A1 and A2) and Kostochka–Stiebitz's 4-vertex Kierstead path elementary result (cited here for historical context; the package proves the unrestricted overlap bound `|M(t) ∩ U| ≤ 1` in A3).
- Cao, Chen, Jing, and Shan, [Proof of the Core Conjecture of Hilton and Zhao](https://arxiv.org/abs/2004.00734), `arXiv:2004.00734v1` (2020), Section 3.1 / Lemma 3.1(a) — open-access secondary verification route citing Stiebitz et al. (2012), Theorem 2.1 for the full multifan elementary property.
- Cao, Luo, Miao, and Zhao, [The average degree of edge chromatic critical graphs with maximum degree seven](https://arxiv.org/abs/2301.02140), `arXiv:2301.02140v1` (2023), Lemmas 5.1(a) and 5.3 — open-access secondary verification route crediting Stiebitz et al. (2012) for the full multifan elementary property and jointly crediting Kostochka–Stiebitz (via Stiebitz et al. 2012) and Luo–Zhao (2011) for the 4-vertex Kierstead path elementary/overlap property.
- Luo and Zhao, [Finding Δ(Σ) for a surface Σ of characteristic χ(Σ) = -5](https://doi.org/10.1002/jgt.20548), *Journal of Graph Theory* 68(2), 148–168 (2011) — historical attribution (alongside Kostochka–Stiebitz via Stiebitz et al. 2012) for the 4-vertex Kierstead path elementary/overlap property; `kierstead_four_vertex_overlap_le_one` (A3) proves the unrestricted `|M(t) ∩ U| ≤ 1` overlap bound self-containedly without a low-degree interior hypothesis.
- Chetwynd and Hilton, [Star multigraphs with three vertices of maximum degree](https://doi.org/10.1017/S030500410006610X), *Math. Proc. Cambridge Philos. Soc.* 100(2), 303–317 (1986) — overfull Class 2 context.
- Cao, Chen, Jing, Stiebitz, and Toft, [Graph edge coloring: a survey](https://doi.org/10.1007/s00373-018-1986-5), *Graphs and Combinatorics* 35(1), 33–66 (2019) — survey recording `Δ ≥ 2k - 1` and the open status of `Δ ≥ k + √k`.
- Rose, [On simple characterizations of k-trees](https://doi.org/10.1016/0012-365X(74)90042-9), *Discrete Mathematics* 7(3–4), 317–322 (1974) — classical `k`-tree edge bound.
- Sanders and Zhao, [Planar graphs of maximum degree seven are class I](https://doi.org/10.1006/jctb.2001.2047), *J. Combin. Theory Ser. B* 83(2), 201–212 (2001), and Zhang, [Every planar graph with maximum degree 7 is of class 1](https://doi.org/10.1007/s003730070009), *Graphs and Combinatorics* 16(4), 467–495 (2000) — critical-graph adjacency results cited in Bruhn–Gellert–Lang's `2k - 1` proof.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after the audit, with its Lean code unchanged, also carries its digest at the audit.
