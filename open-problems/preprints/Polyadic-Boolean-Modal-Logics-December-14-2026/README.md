# [Satisfiability of polyadic Boolean modal logics](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 003.** Satisfiability of polyadic Boolean modal logics with permutations See [CONTENTS.md](../../CONTENTS.md#f003).

**Stated in** R. Jaakkola, [*Complexity of Polyadic Boolean Modal Logics: Model Checking and Satisfiability*](https://doi.org/10.4230/LIPIcs.CSL.2023.26), CSL 2023, Section 6 (pp. 26:16–26:17):

> For instance, one can most likely show that PML(p, s, ¬) has an ExpTime-complete satisfiability problem, which we have not yet been able to do. In this direction a natural intermediate problem would be to establish that PML(p, s) + ⟨E⟩ has an ExpTime-complete satisfiability problem […]. […] we are also quite confident that PML(p, s, ¬) could be extended with counting without affecting its ExpTime-completeness. Another obvious direction would be to show that if the number of accessibility relations and their arities are bounded by a constant, then the satisfiability problem of PML(p, s, ¬, ∩) extended with an equality operator I is ExpTime-complete.

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** For the dissertation's Question 2, the mathematical core is proved: satisfiability of PML(p, s, ¬) reduces, with length at most 6(\|φ\|+1)^4, to PML(p, s) + ⟨E⟩, where a type elimination over at most 2^(6(\|φ\|+1)^4) candidate types decides it (`PML.q2_decision`, `PML.q2_counts`). ExpTime-completeness and the manuscript's other results are not formalized. The Lean code is also written by AI, and its definitions have not yet been checked. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** Satisfiability of polyadic Boolean modal logic is ExpTime-complete when accessibility relations may be permuted and complemented, even with unbounded arities, and stays in ExpTime with equality and intersection over bounded signatures. It is NExpTime-complete with intersection when the arity is part of the input, and when successor tuples are counted.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:Polyadic-Boolean-Modal-Logics-December-14-2026,
  title        = "{Satisfiability of polyadic Boolean modal logics}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/Polyadic-Boolean-Modal-Logics-December-14-2026/paper.pdf}",
  year         = 2026
}
```
