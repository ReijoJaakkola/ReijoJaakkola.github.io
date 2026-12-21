# [Existentially looping two-variable static computation logic](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 011.** Is satisfiability decidable for existentially looping SCL²? See [CONTENTS.md](../../CONTENTS.md#f011).

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, p. 105 and Chapter 5, Question 3 (p. 149):

> Is the satisfiability problem of existentially looping SCL<sup>2</sup> decidable? If this were the case, it would be to the best of our knowledge the first decidable extension of FO<sup>2</sup> with recursion.

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** Proved: a satisfiable sentence φ has a model with at most 2^(24\|φ\|+4) elements, so satisfiability and finite satisfiability coincide (`SCL.ExLoop.sat_iff_fin`). NExpTime membership and hardness are not formalized. The Lean code is also written by AI, and its definitions have not yet been checked. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** Satisfiability for the existentially looping two-variable fragment of static computation logic is NExpTime-complete. Choosing rank-minimizing representatives gives models of exponential size.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:Existentially-Looping-SCL2-December-14-2026,
  title        = "{Existentially looping two-variable static computation logic}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/Existentially-Looping-SCL2-December-14-2026/paper.pdf}",
  year         = 2026
}
```
