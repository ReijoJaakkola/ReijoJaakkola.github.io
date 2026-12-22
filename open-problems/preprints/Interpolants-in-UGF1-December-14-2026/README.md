# [Craig interpolation in the uniform one-dimensional guarded fragment](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 005.** How hard is it to construct Craig interpolants in the uniform one-dimensional guarded fragment? See [CONTENTS.md](../../CONTENTS.md#f005).

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, Section 1.1.2 (p. 19):

> Our existence proofs for interpolants are non-constructive. They therefore leave open the computational complexity of constructing such interpolants, as well as the development of decision procedures for the corresponding interpolation problems.

**Status.** Partial answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** Proved: the construction and the decision test (`UGF.cip`, `UGF.entails_iff`), the upper bounds on size and quantifier rank (`UGF.ordinaryupper`, `UGF.rank`) and on DAG-size for bounded arity (`UGF.common`, `UGF.bounded`), and the lower bounds (`UGF.lower`). Also proved: the corollary for a bounded number of variables per guard, with interpolants in GF² for entailments in GF² (`OpenProblems.UGF1.width_interpolant`, `OpenProblems.UGF1.twoVar_interpolant`); the reduction to propositional interpolation, c_UGF₁(n) ≤ 2^p(n)·(1 + c_PL(2^p(n))) with p(n) = 245(n+4)³, and its corollary for quasipolynomial propositional interpolants (`OpenProblems.UGF1.reduction`, `OpenProblems.UGF1.conditional`). With tableau constraint systems in place of nondeterministic machines: the succinct tableau encoding; the passage from interpolants of DAG-size c(n) to circuit separators of DAG-size c(n)·2^(8r+5), with padding (`OpenProblems.UGF1.reverse`); and the conditional lower bound, with the circuit lower bound as an explicit hypothesis (`OpenProblems.UGF1.lower_conditional`). Not formalized: the running times, the translation of machines into tableau constraint systems, and the complexity classes. The Lean code, definitions included, is also written by AI. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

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
