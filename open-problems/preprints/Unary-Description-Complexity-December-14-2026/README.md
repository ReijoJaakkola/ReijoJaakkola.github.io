# [Description complexity of weighted unary structures](paper.pdf)

AI-written manuscript · Curated by Reijo Jaakkola · December 14, 2026

**Problem 015.** Are the description-complexity bounds for unary structures tight? See [CONTENTS.md](../../CONTENTS.md#f015).

**Stated in** R. Jaakkola, A. Kuusisto and M. Vilander, [*Description Complexity of Unary Structures in First-Order Logic with Links to Entropy*](https://doi.org/10.4230/LIPIcs.CSL.2025.17), CSL 2025, Section 6 (after Figure 1) and Section 7:

> We conjecture that the upper bound given by Theorem 1 is in reality tight up to the constant c<sub>τ</sub>. […] An obvious future goal would be to close the gaps between the upper and lower bounds.

**Status.** Candidate answer, written by AI. Not peer reviewed and not independently verified.

**Lean formalization.** Proved, with explicit constants. For a structure over k unary predicates, let m be the second-largest number of elements sharing a complete unary type (counting zeros and ties), and C the least size of a sentence in negation normal form defining the structure among those with the same number of elements. Then 3m − 3 ≤ C ≤ 3m + 2000(2ᵏ+2)⁴·√(m+1) (`DescUnary.det_bounds`). If the types of the n elements are drawn independently from a law q whose second-largest probability is q₍₂₎, the expected value of \|C − 3nq₍₂₎\| is at most K(1 + √(nq₍₂₎)) with an explicit K, and C/n → 3q₍₂₎ almost surely (`DescUnary.weighted`, `DescUnary.slln`). Also proved: Lemma `una:lem:share`; equation `una:eq:product` with the remarks after it, including E C ∼ 3n/2ᵏ for the uniform law (`DescUnary.uniform_tendsto`); and the failure of the additive-tightness conjecture. No constant c makes 3·min(m₁, 2m) ≤ C + c hold for all structures over one predicate, where m₁ is the largest count, so the upper bound min(3m₁, 6m) + O(1) of Theorem 1 of the CSL 2025 paper is not tight up to an additive constant (`DescUnary.not_additive_tight`). The lower bound, which the manuscript takes from Theorem 8 of that paper, is proved directly. The upper bound of Theorem 1, which the manuscript cites for comparison, is proved as well, as C ≤ min(3m₁, 6m) + (2ᵏ+3)(8k+21) (`DescUnary.csl_upper`). The Lean code, definitions included, is also written by AI. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

**Abstract.** The shortest first-order sentence defining a unary structure among structures of the same size has size 3m up to lower-order terms, where m is the second-largest number of elements sharing a complete unary type. This gives the expected description size of random structures with weighted types.

**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from [catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).

## Citation

```bibtex
@misc{RJ-AI:Unary-Description-Complexity-December-14-2026,
  title        = "{Description complexity of weighted unary structures}",
  author       = "{AI-written manuscript}",
  note         = "{Curated by Reijo Jaakkola. Not peer reviewed}",
  howpublished = "\url{https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/preprints/Unary-Description-Complexity-December-14-2026/paper.pdf}",
  year         = 2026
}
```
