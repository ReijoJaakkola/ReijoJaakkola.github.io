# [Graph description complexity](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 014.** What is the average-case first-order description complexity of a structure? See [CONTENTS.md](../../CONTENTS.md#f014).

**Stated in** R. Jaakkola, A. Kuusisto and M. Vilander, [*Relating Description Complexity to Entropy*](https://doi.org/10.4230/LIPIcs.STACS.2023.38), STACS 2023, Remark 15 (p. 38:14):

> Since for every isomorphism class M we have that C<sub>FO[τ]</sub>(M) = O(n<sup>m</sup>), there is a small gap between this upper bound and the lower bound established in Theorem 14. Even in the case of graphs it seems an open problem to determine the average case FO-description complexity of an isomorphism class […].

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** Proved, with explicit constants: every n-element structure over a vocabulary of maximum arity r ≥ 2 has a sentence of size O(nʳ/log n) defining it among all structures, and the maximum and the expected description complexity are Ω(nʳ/log n), for uniform labeled structures, uniform isomorphism classes and the biased law (`DescGraph.polycomp_upper`, `DescGraph.polycomp_max`, `DescGraph.polycomp_avg_labeled`, `DescGraph.polycomp_avg_classes`, `DescGraph.polycomp_biased`). For graphs: the upper bound O(n²/log n), and the lower bound Ω(n²/log n) for almost all labeled and almost all unlabeled graphs (`DescGraph.graph_almost_all_labeled`, `DescGraph.graph_almost_all_unlabeled`). Also proved: C_FO(G) = O(n log n + s) for adjacency circuits of size s with bounded fan-in, and the resulting circuit lower bounds Ω(2^m/m) at all large input lengths m (`DescGraph.circuit_upper`, `DescGraph.circuit_lower_family`). Sizes are measured in negation normal form. The bounds also hold, with other constants, when ¬, ∧, ∨, → have unit cost, when every connective has unit cost, ↔ included (`DescGraph.polycomp_avg_labeled_bfml` and the other `_bfml` theorems), and when every symbol is counted. Not formalized: the membership of the constructed language in E. The Lean code, definitions included, is also written by AI. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** How long must a first-order sentence be to define a given graph up to isomorphism? Encoding Lupanov's rectangle decomposition gives O(n²/log n) for every n-vertex graph, and almost all graphs need that much. Constructing such graphs explicitly would give strong Boolean circuit lower bounds.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:Graph-Description-Complexity-December-14-2026,
  title        = "{Graph description complexity}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/Graph-Description-Complexity-December-14-2026/paper.pdf}",
  year         = 2026
}
```
