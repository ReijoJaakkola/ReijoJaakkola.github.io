# [Description complexity beyond graphs](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 014.** What is the average-case first-order description complexity of a structure? See [CONTENTS.md](../../CONTENTS.md#f014).

**Stated in** R. Jaakkola, A. Kuusisto and M. Vilander, [*Relating Description Complexity to Entropy*](https://doi.org/10.4230/LIPIcs.STACS.2023.38), STACS 2023, Remark 15 (p. 38:14):

> Since for every isomorphism class M we have that C<sub>FO[τ]</sub>(M) = O(n<sup>m</sup>), there is a small gap between this upper bound and the lower bound established in Theorem 14. Even in the case of graphs it seems an open problem to determine the average case FO-description complexity of an isomorphism class […].

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Abstract.** For every relational vocabulary of maximum arity r ≥ 2, the shortest first-order sentence defining an n-element structure has size Θ(nʳ/log n) in the worst case and on average. This closes the logarithmic gap left in the STACS 2023 paper.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:Description-Complexity-Beyond-Graphs-December-14-2026,
  title        = "{Description complexity beyond graphs}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/Description-Complexity-Beyond-Graphs-December-14-2026/paper.pdf}",
  year         = 2026
}
```
