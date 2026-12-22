# [Complexity of counterfactual explanations and differences](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 013.** What is the complexity of the non-simplified counterfactual explanation problems? See [CONTENTS.md](../../CONTENTS.md#f013).

**Stated in** T. Geibinger, R. Jaakkola, A. Kuusisto, X. Liu and M. Vilander, [*Why This and Not That? A Logic-Based Framework for Contrastive Explanations*](https://doi.org/10.1007/978-3-032-04587-4_4), JELIA 2025; full version [arXiv:2507.08454](https://arxiv.org/abs/2507.08454), Section 4.3, before Theorem 4.10 (p. 16):

> Our next result shows that already the simplified problems are Σ₂ᵖ complete. We leave the complexity of the non-simplified problems for future work.

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** The mathematical content is proved, for both problems and every row of the classification (`CF.row1_upper` to `CF.row4_lower`). Witness bounds: every yes-instance has a feasible triple over the input symbols of cost at most the budget, and, depending on the row, at most \|s\| + n or n·2ⁿ + n, where n is the number of input symbols. Reductions, with explicit size bounds: from shortest implicants (rows 1 and 3), from ∃∀-SAT (row 2) and from succinct 3-SAT with a budget written in binary (row 4). Also proved: Lemma `exp:lem:marker` (the optimum is si(F) + 2), Proposition `exp:prop:dnf` as a witness bound and a reduction, and inequality (1). Not formalized: the complexity classes and running times. The hardness of the source problems is not stated. The Lean code, definitions included, is also written by AI. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** Two counterfactual explanation problems for propositional formulas are Σ₂ᵖ-complete, except for arbitrary inputs with CNF outputs and a size budget written in binary, where they are NExpTime-complete.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:Counterfactual-Explanations-December-14-2026,
  title        = "{Complexity of counterfactual explanations and differences}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/Counterfactual-Explanations-December-14-2026/paper.pdf}",
  year         = 2026
}
```
