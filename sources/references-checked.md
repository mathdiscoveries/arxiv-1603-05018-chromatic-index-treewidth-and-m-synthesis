# Place for the threshold Δ ≥ 2k

| Key | Work consulted | URL / DOI | Read depth | Use |
|---|---|---|---|---|
| `bruhn2018` | H. Bruhn, L. Gellert, and R. Lang, *Chromatic index, treewidth and maximum degree*, Electron. J. Combin. **25**(2) (2018), #P2.23; `arXiv:1603.05018v3`. | https://doi.org/10.37236/6042 | full text (`arXiv:1603.05018v3`) | Section 4 states that every graph of treewidth `k` and maximum degree `Δ ≥ 2k` has an edge-coloring with `Δ` colors. It credits Vizing and points to Zhou, Nakano, and Nishizeki. Neither original was read. |

`maxDegree_lt_two_mul_treewidth` in `TreewidthEdgeColoring/Treewidth.lean` proves the
critical-graph form: a minimal non-`D`-edge-colorable graph of treewidth at most `k` with
maximum degree `D > 0` has `D < 2k`.

```json
{"standard": "cited-places v1", "places": [
  {"key": "bruhn2018", "place": "Section 4", "opened": "https://arxiv.org/abs/1603.05018v3", "edition": "arXiv v3, 14 pp.", "words": "4 A lower bound on the maximum degree ... Vizing [16] (see also Zhou et al. [18]) proved that every graph of treewidth k and"}
]}
```
