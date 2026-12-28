# Formalization Barriers (`TreewidthEdgeColoring`)

**Open barriers: 0.**

All 8 compared declarations in `Challenge.lean` / `Solution.lean` (`comparator.json`) —
comprising two main theorems (the cubic Class 1 threshold `4(D - k)³ ≥ 27 D² → χ'(G) = D`
and the explicit two-sided `k + 3(k/2)^{2/3} + 3(k/2)^{1/3} + 7` threshold bracket), two
equivalent real fractional-power conversions (`D - k ≥ 3(D / 2)^{2/3}`), and four supporting
lemmas (the direct-reach multifan disjointness corollary A1 — derived from the full arbitrary-fan
elementary property proved in `CriticalLemmas.lean` via `full_multifan_pairwise_disjoint` for
arbitrary-fan pairwise disjointness and `multifan_disjoint_x` for disjointness from `M(x)` —
Vizing's Adjacency Lemma A2, the 4-vertex Kierstead path overlap bound A3, and the strict cubic
threshold inequality A4) — are proved unconditionally in
pure-kernel Lean 4 (`v4.35.0`) with:

- `0` `sorry` placeholders in `Solution.lean` and the `TreewidthEdgeColoring` library
  (`Challenge.lean` retains intentional Palomar Comparator `sorry` placeholders),
- `0` `native_decide` calls,
- `0` external axioms or hypothesis structures (`Hyp`),
- standard Lean axioms only (`propext`, `Quot.sound`, `Classical.choice`).

## Primary Sources and Historical Attribution (Not Proof Dependencies)

All Lean proofs in this package are self-contained and depend on zero external mathematical
hypotheses. Historical credit for the target problem and the three critical-graph lemmas
proved from first principles in `CriticalLemmas.lean` belongs to:

- **Bruhn, Gellert, and Lang (2018)**, *Chromatic index, treewidth and maximum degree*,
  `arXiv:1603.05018v3`, *Electronic Journal of Combinatorics* 25(2), #P2.23
  (`doi:10.37236/6042`): pose Conjecture 2 (`Δ(G) ≥ k + √k → χ'(G) = Δ(G)`), prove the
  fractional relaxation (Theorem 3), construct near-tight overfull graphs (Proposition 12),
  and prove the integral bound `Δ(G) ≥ 2k - 1` for `k ≥ 4` (Proposition 1).
- **Gellert (2017)**, *On problems related to graph colouring*, PhD thesis, Universität Ulm
  (`doi:10.18725/oparu-4547`, metadata checked): presents the `Δ ≥ k + √k` conjecture and
  fractional edge-coloring relaxation for bounded-treewidth graphs.
- **Bruhn, Lang, and Stein (2016)**, *List edge-colouring and total colouring in graphs of low
  treewidth*, `arXiv:1311.2969v1` (*J. Graph Theory* 81(3), 272–282): Lemma 3 — attributed there
  to **Meeks and Scott (2011)**, *The parameterised complexity of list problems on graphs of
  bounded treewidth* (`arXiv:1110.4077`) — provides the rooted deepest-top-bag substructure that
  serves as a structural precursor to the first-prefix separator argument in `Treewidth.lean`.
- **Stiebitz, Scheide, Toft, and Favrholdt (2012)**, *Graph Edge Coloring: Vizing's Theorem and Goldberg's Conjecture*, John Wiley & Sons, Hoboken, NJ, ISBN 978-1-118-09137-1 (secondary attribution via **Cao, Chen, Jing, and Shan**, `arXiv:2004.00734v1`, Section 3.1 / Lemma 3.1(a) citing Theorem 2.1, and **Cao, Luo, Miao, and Zhao**, `arXiv:2301.02140v1`, Lemmas 5.1(a) and 5.3; monograph full text unread): primary source for the full multifan elementary property (proved from scratch in `CriticalLemmas.lean` via `full_multifan_pairwise_disjoint` and `multifan_disjoint_x`, used for both A1 and A2) and for **Kostochka and Stiebitz**'s 4-vertex Kierstead path elementary result (distinguished below from the unrestricted overlap bound used in A3).
- **Cao and Chen (2018)**, *On the average degree of edge chromatic critical graphs*,
  preprint (`https://math.gsu.edu/gchen/files/2018/CaoChen2018-1.pdf`), Lemmas 1(a), 2,
  and 3 (later J. Combin. Theory Ser. B 147, 2021): collect the three critical-graph lemmas
  (multifan elementary property, Vizing's Adjacency Lemma, and 4-vertex Kierstead path overlap
  bound) proved from scratch in `CriticalLemmas.lean`.
- **Vizing (1965)**, *The chromatic class of a multigraph*, *Cybernetics* 1(3), 32–41
  (`doi:10.1007/bf01885700`), and **Vizing (1965)**, *Critical graphs with given chromatic class*
  (Russian), *Metody Diskret. Analiz.* 5, 9–17 (`Zbl 0171.44902`, `https://zbmath.org/0171.44902`;
  secondary attribution via Bruhn–Gellert–Lang and Cao–Chen): foundational edge-coloring theorem
  and Vizing's Adjacency Lemma.
- **Luo and Zhao (2011)**, *Finding Δ(Σ) for a surface Σ of characteristic χ(Σ) = -5*,
  *J. Graph Theory* 68(2), 148–168 (`doi:10.1002/jgt.20548`): historical attribution (jointly with
  **Kostochka and Stiebitz** via Stiebitz et al. 2012 and Cao–Luo–Miao–Zhao `arXiv:2301.02140v1`,
  Lemma 5.3) for the 4-vertex Kierstead path elementary/overlap property; `kierstead_four_vertex_overlap_le_one`
  (A3) proves the unrestricted `|M(t) ∩ U| ≤ 1` overlap inequality without assuming
  `min(d(x), d(z)) < D`.

Note on mathematical scope (not a formalization barrier): the Bruhn–Gellert–Lang conjecture
(`Δ(G) ≥ k + √k → χ'(G) = Δ(G)`, `arXiv:1603.05018v3`, Conjecture 2) remains open; this
package formalizes the proved sublinear-excess sufficient condition `4(D - k)³ ≥ 27 D²`
(the least admissible degree satisfies `D_min(k) = k + 3(k/2)^{2/3} + O(k^{1/3})`). The elementary polynomial crossover against `2k - 1`
in the companion manuscript is an arithmetic observation outside the 8 Lean declarations.
