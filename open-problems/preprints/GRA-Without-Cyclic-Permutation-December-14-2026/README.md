# [Relation algebra without cyclic permutation](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 002.** What is the complexity of general relation algebra without cyclic permutation? See [CONTENTS.md](../../CONTENTS.md#f002).

**Stated in** R. Jaakkola and A. Kuusisto, [*Complexity Classifications via Algebraic Logic*](https://doi.org/10.4230/LIPIcs.CSL.2023.27), CSL 2023, Section 1 (p. 27:3):

> The only open case concerning the removal of a single operator is GRA \ p. We leave the study of the complexity and decidability of subsystems of GRA there in this introductory article.

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** The mathematical content is proved. Upper bound: every satisfiable term of GRA(e, s, I, ¬, J, ∃) with n syntax nodes has a model with at most 2^(2^59·(n+5)^16) elements, whatever the arities of its symbols, so satisfiability and finite satisfiability coincide (`NoCyclic.upper_bound_nodes`, `NoCyclic.sat_iff_finSat`). The proof includes Lemmas `rot:lem:prod` and `rot:lem:eq`, and the small-model theorem that the manuscript cites, Theorem 6.13 of the Master's thesis *Algebraic Fragments of First-Order Logic* (R. Jaakkola, Tampere University, 2021): every satisfiable term T of GRA(s, I, ¬, C, ∩, ∃) has a model with at most 2^(9(\|T\|+m+1)²) elements, where m is the largest arity of a subterm of T (`Ord.thesis_6_13`). The thesis's proof of that theorem has a gap; the Lean proof uses another construction. Lower bound: the reduction from equality-free monadic first-order logic to closed terms of GRA(I, ¬, J, ∃), which preserves satisfiability and finite satisfiability and has quadratic size (`NoCyclic.red_sat`, `NoCyclic.red_finSat`, `NoCyclic.red_size`). Not formalized: NExpTime membership and running times. The NExpTime-hardness of the monadic class is not stated. The Lean code, definitions included, is also written by AI. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** Without cyclic permutation, satisfiability in general relation algebra is NExpTime-complete. Every satisfiable term has a model of exponential size, and hardness holds already without equality and swap.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:GRA-Without-Cyclic-Permutation-December-14-2026,
  title        = "{Relation algebra without cyclic permutation}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/GRA-Without-Cyclic-Permutation-December-14-2026/paper.pdf}",
  year         = 2026
}
```
