# [Satisfiability of polyadic Boolean modal logics](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 003.** Satisfiability of polyadic Boolean modal logics with permutations See [CONTENTS.md](../../CONTENTS.md#f003).

**Stated in** R. Jaakkola, [*Complexity of Polyadic Boolean Modal Logics: Model Checking and Satisfiability*](https://doi.org/10.4230/LIPIcs.CSL.2023.26), CSL 2023, Section 6 (pp. 26:16–26:17):

> For instance, one can most likely show that PML(p, s, ¬) has an ExpTime-complete satisfiability problem, which we have not yet been able to do. In this direction a natural intermediate problem would be to establish that PML(p, s) + ⟨E⟩ has an ExpTime-complete satisfiability problem […]. […] we are also quite confident that PML(p, s, ¬) could be extended with counting without affecting its ExpTime-completeness. Another obvious direction would be to show that if the number of accessibility relations and their arities are bounded by a constant, then the satisfiability problem of PML(p, s, ¬, ∩) extended with an equality operator I is ExpTime-complete.

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** For the dissertation's Question 2, the mathematical core is proved: satisfiability of PML(p, s, ¬) reduces, with length at most 6(\|φ\|+1)^4, to PML(p, s) + ⟨E⟩, where a type elimination over at most 2^(6(\|φ\|+1)^4) candidate types decides it (`PML.q2_decision`, `PML.q2_counts`). The other results of the manuscript are proved as well, as bounds on witnesses and as reductions. Over bounded signatures, PML(I, p, s, ¬, ∩) is decided by certificates with polynomially many named elements (`PBML.EqUp.eq_upper`, `PBML.EqUp.eq_counts`, with the Hall lemma `PBML.EqUp.lemma_hall`). With unbounded arities, a satisfiable formula has a model of exponential size (`PBML.Small.small_model`). With tuple counting, a satisfiable formula has a valid certificate with at most 2^(4(n+3)²) distinguished elements, at most 2^(12(n+3)²) profiles of positive multiplicity, and numbers that are infinite or below 2^(2^(16(n+3)²)) (`PBML.CountUp.count_upper_size`, with the lemmas `PBML.Count.polar_H` and `PBML.Count.marginal`). With the difference modality, satisfiability of PML(p, s) + ⟨d⟩ is decided by a type elimination with guessed numbers of realizations, and a satisfiable formula has a model with at most 2·2^\|φ\| worlds (`PBML.Diff.sat_iff_elim`, `PBML.Diff.small_model`). The reductions behind the lower bounds, from ML + ⟨E⟩ (to PML(I, ¬, ∩) and to PML(p, s) + ⟨d⟩), from binary ML(¬, ∩) and from ALCQIO, are proved (`PBML.eq_lower`, `PBML.Diff.diff_lower`, `PBML.Arity.arity_lower`, `PBML.count_lower`). The complexity classes and the hardness of the source problems are not stated. The Lean code, definitions included, is also written by AI. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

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
