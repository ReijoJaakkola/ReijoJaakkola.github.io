# [The first separating ordinal for SCL](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 012.** What is the least ordinal α for which α-bounded SCL is not contained in SCL? See [CONTENTS.md](../../CONTENTS.md#f012).

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, Chapter 5, Question 5 (p. 149):

> It is straightforward to generalize finite bounded evaluation games to α-bounded evaluation games, where α is an ordinal. We call the resulting logic α-bounded SCL. […] Thus it is natural to ask what is the smallest countable ordinal α for which α-bounded SCL is not contained in SCL?

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** Part I is proved (`Bounded.part1`): the separating ordinal is the least α such that no SCL sentence defines, among well-orders, those of type below α. It is also the least such α for ∀SO, and it is a countable limit ordinal greater than ω. Theorem 4.21 of the dissertation (SCL ≡ LFP₁, with polynomial translations) is proved on the way. The identification with the least lightface Σ¹₁-reflecting ordinal is not formalized: it depends on Lemma 23 of Aguilera and Pakhomov (2023). The Lean code is also written by AI, and its definitions have not yet been checked. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** The least countable ordinal α for which static computation logic (SCL) with Verifier's winning rank bounded by α is not expressible in unbounded SCL is the least lightface Σ¹₁-reflecting ordinal, defined by parameter-free existential second-order reflection over the constructible hierarchy.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:SCL-Separating-Ordinal-December-14-2026,
  title        = "{The first separating ordinal for SCL}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/SCL-Separating-Ordinal-December-14-2026/paper.pdf}",
  year         = 2026
}
```
