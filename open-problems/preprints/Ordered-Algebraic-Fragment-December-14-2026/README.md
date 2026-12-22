# [Satisfiability of the ordered algebraic fragment](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 001.** Is the ordered algebraic fragment GRA(s, E, ¬, C, ∩, ∃) decidable? See [CONTENTS.md](../../CONTENTS.md#f001).

**Stated in** R. Jaakkola, [*Ordered Fragments of First-Order Logic*](https://doi.org/10.4230/LIPIcs.MFCS.2021.62), MFCS 2021, Table 1 (p. 62:7) and Section 8 (p. 62:13):

> Perhaps the most immediate technical problem is whether the logic GRA(s, E, ¬, C, ∩, ∃) is decidable.

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** Proved: the certificate bound behind the upper bound for satisfiability. A term with n nodes is satisfiable iff it has a valid certificate of size at most 2^2^2^2^(64(n+1)²), whatever the arities (`AlgUpper.sat_iff_cert`). The certificates are finite trees of tables, checked by the tests of the manuscript, and the proof includes the expansion lemma and the cardinality extension lemma (`AlgUpper.glue`, `AlgUpper.pump_model`). Also proved: the reduction behind the undecidability of finite satisfiability. The proof reduces from sentences built from clauses ∀v₁v₂ α, ∀v₁∃v₂ β and clauses saying that for every v₁ in U exactly half of the domain satisfies γ(v₁, v₂). These translate into GRA(s, E, ¬, C, ∩, ∃), with predicates of arity at most four and size at most 100\|φ\| + 9, and a finite structure satisfies such a sentence iff it has an expansion that satisfies the translation (`AlgFinite.red_correct`, `AlgFinite.red_finSat`). The proof includes the lemma on local bijections (`AlgFinite.bijections`). Not formalized: the reduction of the lower bound for satisfiability, and the corollary on models with fourfold exponentially many profiles. The undecidability of the source fragment and the complexity classes are not stated. The Lean code, definitions included, is also written by AI. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** Satisfiability for the fragment GRA(s, E, ¬, C, ∩, ∃) of general relation algebra is 4-NExpTime-complete, and finite satisfiability is undecidable. The lower bound uses arithmetic gadgets, the upper bound a quantitative extension lemma for profiles.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:Ordered-Algebraic-Fragment-December-14-2026,
  title        = "{Satisfiability of the ordered algebraic fragment}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/Ordered-Algebraic-Fragment-December-14-2026/paper.pdf}",
  year         = 2026
}
```
