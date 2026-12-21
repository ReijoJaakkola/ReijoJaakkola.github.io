# [Exponential finite models for the uniform guarded fragment](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 004.** Does every satisfiable sentence of the uniform guarded fragment have a model of exponential size? See [CONTENTS.md](../../CONTENTS.md#f004).

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, Chapter 5, Question 1 (p. 149):

> Does every satisfiable sentence φ of UGF have a model of size at most exponential with respect to the size of φ? We expect the answer to be yes and this would yield a new proof for the fact that the satisfiability problem for UGF is NExpTime-complete.

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** Proved: every satisfiable UGF sentence φ, with relation symbols of positive arity, has a finite model with at most 2^(2^21·(\|φ\|+1)^6) elements (`UGF.ugf_exponential_model_property`). The normal form from FoSSaCS 2022 (Lemma 6), which the manuscript cites, is proved too. The Lean code is also written by AI, and its definitions have not yet been checked. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** Every satisfiable sentence of the uniform guarded fragment has a finite model of exponential size. The construction assembles finite witnesses by controlling the exact supports of relational atoms, which uniformity makes possible.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:Exponential-Models-for-UGF-December-14-2026,
  title        = "{Exponential finite models for the uniform guarded fragment}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/Exponential-Models-for-UGF-December-14-2026/paper.pdf}",
  year         = 2026
}
```
