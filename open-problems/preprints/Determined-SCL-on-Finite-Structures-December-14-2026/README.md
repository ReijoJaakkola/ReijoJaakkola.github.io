# [Determined representations over finite structures](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 010.** Is every SCL sentence equivalent, over finite structures, to one that is determined on every finite structure? See [CONTENTS.md](../../CONTENTS.md#f010).

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, Section 4.6.1 (p. 139) and Chapter 5, Question 4 (p. 149):

> Is every sentence of SCL equivalent over finite structures to a sentence of SCL which is determined in every finite structure?

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** Proved, for finite vocabularies and finite non-empty structures, without assuming any cited result (`SCL.Determined.determined_equivalent`). The manuscript obtains closure of SCL under negation on finite structures from Theorem 4.21 of the dissertation and a theorem of Immerman. The Lean proof instead compares the stages of evaluation games inside SCL. The Lean code is also written by AI, and its definitions have not yet been checked. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** On finite structures, every sentence of static computation logic (SCL) is equivalent to one whose evaluation games are determined. The construction interleaves reachability games.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:Determined-SCL-on-Finite-Structures-December-14-2026,
  title        = "{Determined representations over finite structures}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/Determined-SCL-on-Finite-Structures-December-14-2026/paper.pdf}",
  year         = 2026
}
```
