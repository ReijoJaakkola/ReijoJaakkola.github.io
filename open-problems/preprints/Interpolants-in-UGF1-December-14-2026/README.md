# [Craig interpolation in the uniform one-dimensional guarded fragment](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 005.** How hard is it to construct Craig interpolants in the uniform one-dimensional guarded fragment? See [CONTENTS.md](../../CONTENTS.md#f005).

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, Section 1.1.2 (p. 19):

> Our existence proofs for interpolants are non-constructive. They therefore leave open the computational complexity of constructing such interpolants, as well as the development of decision procedures for the corresponding interpolation problems.

**Status.** Partial answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** Proved: the construction and the decision test (`UGF.cip`, `UGF.entails_iff`), the upper bounds on size and quantifier rank (`UGF.ordinaryupper`, `UGF.rank`) and on DAG-size for bounded arity (`UGF.common`, `UGF.bounded`), and the lower bounds (`UGF.lower`). Not formalized: the corollary for a bounded number of variables per guard, the reduction to propositional interpolation and its corollary, and the running times. The Lean code is also written by AI, and its definitions have not yet been checked. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** Craig interpolants for the uniform one-dimensional guarded fragment have doubly exponential size, exponential quantifier rank and, for bounded arity, exponential DAG-size, and lower bounds of the same exponential height hold. For unbounded arity, the DAG-size question is tied to open problems in circuit complexity.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:Interpolants-in-UGF1-December-14-2026,
  title        = "{Craig interpolation in the uniform one-dimensional guarded fragment}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/Interpolants-in-UGF1-December-14-2026/paper.pdf}",
  year         = 2026
}
```
