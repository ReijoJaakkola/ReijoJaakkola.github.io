# Lean formalization: my dissertation's questions and other open problems

Snapshot of 22 December 2026 · Lean 4.36.0 · Mathlib `fc4f59e`

**Lean has checked every proof in this folder. Not every part of every answer is formalized.**
The Lean code, definitions included, was written by AI.

Chapter 5 of my [doctoral dissertation](https://urn.fi/URN:ISBN:978-952-03-4675-1) asks five
questions (p. 149). The
[open-problems collection](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/CONTENTS.md)
has AI-written manuscripts that propose answers to these questions and to other problems from my
papers. This development formalizes those answers in Lean, within these limits:

- **The mathematical core only.** Membership and hardness for complexity classes (ExpTime,
  NExpTime) and running times are not formalized. Explicit bounds on the size of the
  constructed objects are, and so are the reductions behind hardness results: the map, its
  correctness and a bound on its size. The hardness of the problems that these reductions
  start from is well known, and it is not stated.
- **Question 5: Part I only.** The manuscript identifies the separating ordinal with `σ_lf`,
  the least lightface Σ¹₁-reflecting ordinal. That step depends on Lemma 23 of J. P. Aguilera
  and F. Pakhomov, *The Π¹₂ consequences of a theory*, J. London Math. Soc. 107(3):1045–1073,
  2023 ([doi:10.1112/jlms.12707](https://doi.org/10.1112/jlms.12707),
  [arXiv:2109.11652](https://arxiv.org/abs/2109.11652)), and it is **not formalized**.
  **The `σ_lf` form of the answer is correct only if that lemma is.**
- **No hidden assumptions.** No theorem below takes a cited result as a hypothesis, and there
  is no `sorry`. [Check.lean](Check.lean) and [CheckOpenProblems.lean](CheckOpenProblems.lean)
  print the axioms of the main theorems: only Lean's standard `propext`, `Classical.choice` and
  `Quot.sound`.

## The five questions of my dissertation

The names in this table are in the namespace `Dissertation`.

| Question | Claim | Lean declaration | Status |
|---|---|---|---|
| Q1 | Every satisfiable sentence φ of the uniform guarded fragment, with relation symbols of positive arity, has a finite model with at most 2^(2^21·(\|φ\|+1)^6) elements. The proof includes the Scott normal form of my dissertation (Lemma 2.27) | [`UGF.ugf_exponential_model_property`](Dissertation/UGF/Main.lean); normal form: [`UGF.normal_form`](Dissertation/UGF/Main.lean) | Proved |
| Q2 | Satisfiability of PML(p, s, ¬) reduces, with length at most 6(\|φ\|+1)^4, to PML(p, s) + ⟨E⟩, where a type elimination over at most 2^(6(\|φ\|+1)^4) candidate types decides it | [`PML.q2_decision`](Dissertation/PML/Main.lean), [`PML.q2_counts`](Dissertation/PML/Main.lean) | Proved. ExpTime-completeness is not formalized |
| Q3 | A satisfiable existentially looping SCL² sentence φ has a model with at most 2^(24\|φ\|+4) elements | [`SCL.ExLoop.sat_iff_fin`](Dissertation/SCL/ExLoop/Main.lean) | Proved. NExpTime-completeness is not formalized |
| Q4 | Every SCL sentence over a finite vocabulary is equivalent, on finite non-empty structures, to an SCL sentence that is determined on all of them | [`SCL.Determined.determined_equivalent`](Dissertation/SCL/Complement/Main.lean) | Proved |
| Q5 | Part I: the least α with α-bounded SCL ⊄ SCL is the least α such that no SCL sentence defines, among well-orders, those of type below α. It is also the least such α for ∀SO, and it is a countable limit ordinal greater than ω. The proof includes Theorem 4.21 of my dissertation (SCL ≡ LFP₁, with polynomial translations in both directions). Part II: this ordinal is `σ_lf` | [`Bounded.part1`](Dissertation/SCL/Bounded/Part1.lean); Theorem 4.21: [`scl_equiv_lfp1`](Dissertation/LFP1/FromSCL.lean) | Part I proved. Part II **not formalized**: it depends on Aguilera–Pakhomov, Lemma 23 |

[STATUS.md](STATUS.md) gives, for each question, the exact statement and how the proof compares
with the manuscript (reorganizations and located issues).

### Also formalized: interpolants in UGF₁

Section 1.1.2 of my dissertation (p. 19) leaves open how to construct Craig interpolants for
UGF₁. It is not one of the five questions. Parts of the manuscript on it are formalized in
[Dissertation/UGF1](Dissertation/UGF1): the construction and the decision test (`UGF.cip`,
`UGF.entails_iff`), the upper bounds on size and quantifier rank (`UGF.ordinaryupper`,
`UGF.rank`) and on DAG-size for bounded arity (`UGF.common`, `UGF.bounded`), and the lower
bounds (`UGF.lower`). The remaining results are in [OpenProblems/UGF1](OpenProblems/UGF1):
the corollary for a bounded number of variables per guard (`OpenProblems.UGF1.width_interpolant`,
`OpenProblems.UGF1.twoVar_interpolant`), the reduction to propositional interpolation and its
corollary (`OpenProblems.UGF1.reduction`, `OpenProblems.UGF1.conditional`), and the succinct
tableau encoding with the passage from interpolants to circuit separators
(`OpenProblems.UGF1.reverse`, `OpenProblems.UGF1.lower_conditional`), for tableau constraint
systems in place of nondeterministic machines. Not formalized: the running times, the
translation of machines into tableau constraint systems, and the complexity classes.

## Other problems of the collection

The library [OpenProblems](OpenProblems) formalizes parts of the answers to other problems of
the collection: so far, to problems 001, 002, 003 beyond Question 2, 013, 014 and 015. It also contains the results on
problem 005 that are not in [Dissertation/UGF1](Dissertation/UGF1); see the section on
interpolants in UGF₁ above. The names in this table are in the namespace `OpenProblems`.

| Problem | Claim | Lean declaration | Status |
|---|---|---|---|
| 001 | Satisfiability of GRA(s, E, ¬, C, ∩, ∃): a term with n nodes is satisfiable iff it has a valid certificate of size at most 2^2^2^2^(64(n + 1)²), whatever the arities. The certificates are finite trees of tables, checked by the tests of the manuscript. The proof includes the expansion lemma and the cardinality extension lemma. Lower bound: tiling the square of side 2^2^2^2^m, with m in unary, reduces to satisfiability, and to finite satisfiability, by terms of polynomial size with predicates of arity at most five. The proof includes the lemma forcing a sort of size 2^2^2^2^m, the grid lemma and the corollary on fourfold exponentially many profiles. Finite satisfiability: the clauses that the proof reduces from (∀v₁v₂ α, ∀v₁∃v₂ β and ∀v₁(U(v₁) → ∃^{=50%}v₂ γ)) translate into the algebra, with predicates of arity at most four and size at most 100\|φ\| + 9. A finite structure satisfies the clauses iff it has an expansion satisfying the translation. The proof includes the lemma on local bijections | [`AlgUpper.sat_iff_cert`](OpenProblems/AlgUpper/Main.lean); lemmas: [`AlgUpper.glue`](OpenProblems/AlgUpper/Glue.lean), [`AlgUpper.pump_model`](OpenProblems/AlgUpper/PumpModel.lean). [`AlgLower.red_spec`](OpenProblems/AlgLower/TilingModel.lean), [`AlgLower.red_correct_fin`](OpenProblems/AlgLower/TilingModel.lean); lemmas: [`AlgLower.largeTerm_forces`](OpenProblems/AlgLower/LargeTerm.lean), [`AlgLower.grid_sound`](OpenProblems/AlgLower/GridSound.lean), [`AlgLower.profTerm_profiles`](OpenProblems/AlgLower/Profiles.lean). [`AlgFinite.red_correct`](OpenProblems/AlgFinite/Reduction.lean), [`AlgFinite.red_finSat`](OpenProblems/AlgFinite/Reduction.lean); lemma: [`AlgFinite.bijections`](OpenProblems/AlgFinite/Bijections.lean) | Proved. Not stated: the hardness of the source problems of the two reductions (a tiling problem, and a fragment whose finite satisfiability is undecidable) and the complexity classes |
| 002 | Upper bound: every satisfiable term of GRA(e, s, I, ¬, J, ∃) with n syntax nodes has a model with at most 2^(2^59·(n+5)^16) elements, whatever the arities of its symbols, so satisfiability and finite satisfiability coincide. The proof includes Lemmas `rot:lem:prod` and `rot:lem:eq`, and Theorem 6.13 of my Master's thesis, the small-model theorem that the manuscript cites: every satisfiable term T of GRA(s, I, ¬, C, ∩, ∃) has a model with at most 2^(9(\|T\|+m+1)²) elements, where m is the largest arity of a subterm of T. Lower bound: equality-free monadic first-order logic reduces to closed terms of GRA(I, ¬, J, ∃), preserving satisfiability and finite satisfiability, with quadratic size | [`NoCyclic.upper_bound_nodes`](OpenProblems/NoCyclic/Arity.lean), [`NoCyclic.upper_bound`](OpenProblems/NoCyclic/Upper.lean), [`NoCyclic.sat_iff_finSat`](OpenProblems/NoCyclic/Upper.lean); Theorem 6.13: [`Ord.thesis_6_13`](OpenProblems/Ord/SmallModel.lean); lower bound: [`NoCyclic.red_sat`](OpenProblems/NoCyclic/Lower.lean), [`NoCyclic.red_finSat`](OpenProblems/NoCyclic/Lower.lean), [`NoCyclic.red_size`](OpenProblems/NoCyclic/Lower.lean) | Proved. The thesis's proof of Theorem 6.13 has a gap, so the Lean proof uses another construction ([STATUS.md](STATUS.md)). NExpTime-completeness is not formalized |
| 003 | Beyond Question 2 (row Q2 above). Bounded signatures: over a finite signature, if every diamond of a formula φ of PML(I, p, s, ¬, ∩), with tests of equality between coordinates, has arity at most a, then φ is satisfiable iff it has a certificate with at most (a − 1)P named elements that passes the finite checks of the manuscript's procedure, where P is the number of lists of the Hall families. For b symbols of arity at most a, P ≤ (a + 1)(\|φ\|aᵃ)^(2^(b·aᵃ)). The proof includes the Hall lemma. Unbounded arities: a satisfiable formula of that language has a model with at most A + 3(A + 1)n²2ⁿ worlds, where A = 2ⁿn(1 + n²) and n = \|φ\|. Tuple counting, with binary thresholds and any arities: a formula is satisfiable iff it has a valid certificate with at most 2^(4(n + 3)²) distinguished elements, at most 2^(12(n + 3)²) profiles of positive multiplicity, and numbers that are infinite or below 2^(2^(16(n + 3)²)). The proof includes the lemmas on bounded signs and on marginals. The difference modality: a formula of PML(p, s) + ⟨d⟩, with any arities, is satisfiable iff for some guess of the number of worlds satisfying each argument of ⟨d⟩ (zero, one, or at least two) the types surviving the elimination pass the final checks. There are at most 3ⁿ·2^(n²) guesses and 2ⁿ types, and a satisfiable formula has a model with at most 2·2ⁿ worlds. Lower bounds: reductions from ML + ⟨E⟩ to PML(I, ¬, ∩) on any signature (length at most 6\|φ\|) and to PML(p, s) + ⟨d⟩ (length at most 55\|φ\|), from binary ML(¬, ∩) with m symbols to PML(p, ¬, ∩) with one symbol of arity m + 2 (length at most (m + 3)(\|φ\| + 5)), and from ALCQIO with general inclusions to graded PML(p, s, ¬) with binary relations (length at most 20(n + 1), with unary thresholds) | [`PBML.EqUp.eq_upper`](OpenProblems/PBML/EqUpper.lean), [`PBML.EqUp.eq_counts`](OpenProblems/PBML/EqUpper.lean), [`PBML.Small.small_model`](OpenProblems/PBML/SmallModel.lean), [`PBML.CountUp.count_upper_size`](OpenProblems/PBML/CountUpper.lean), [`PBML.Diff.sat_iff_elim`](OpenProblems/PBML/DiffUpper.lean), [`PBML.Diff.small_model`](OpenProblems/PBML/DiffUpper.lean); lemmas: [`PBML.EqUp.lemma_hall`](OpenProblems/PBML/Hall.lean), [`PBML.Count.polar_H`](OpenProblems/PBML/Polar.lean), [`PBML.Count.marginal`](OpenProblems/PBML/Marginal.lean); lower bounds: [`PBML.eq_lower`](OpenProblems/PBML/Fragments.lean), [`PBML.Diff.diff_lower`](OpenProblems/PBML/DiffLower.lean), [`PBML.Arity.arity_lower`](OpenProblems/PBML/ArityLower.lean), [`PBML.count_lower`](OpenProblems/PBML/CountLower.lean) | Proved. Not stated: the hardness of the source problems of the reductions and the complexity classes |
| 013 | For both counterfactual explanation problems and every row of the classification: a witness bound (a feasible triple over the input symbols, of cost at most the budget and, depending on the row, at most \|s\| + n or n·2ⁿ + n) and the reduction behind the lower bound (from shortest implicants, ∃∀-SAT or succinct 3-SAT), with explicit size bounds. The proof includes Lemma `exp:lem:marker`, Proposition `exp:prop:dnf` and inequality (1) | [`CF.row1_upper`](OpenProblems/CF/Main.lean) to [`CF.row4_lower`](OpenProblems/CF/Main.lean); [`CF.marker`](OpenProblems/CF/Marker.lean), [`CF.dnf_witness`](OpenProblems/CF/Dnf.lean), [`CF.ineq1`](OpenProblems/CF/Main.lean) | Proved. Σ₂ᵖ- and NExpTime-completeness are not formalized |
| 014 | Every n-element structure over a vocabulary of maximum arity r ≥ 2 has a defining sentence of size O(nʳ/log n), and the maximum and the expected complexity are Ω(nʳ/log n), for uniform labeled structures, uniform isomorphism classes and the biased law. For graphs: Θ(n²/log n) for almost all labeled and almost all unlabeled graphs, and C_FO(G) = O(n log n + s) for adjacency circuits of size s, with the resulting circuit lower bounds. All constants explicit | [`DescGraph.polycomp_upper`](OpenProblems/DescGraph/Upper.lean), [`DescGraph.polycomp_avg_labeled`](OpenProblems/DescGraph/Polycomp.lean), [`DescGraph.graph_almost_all_unlabeled`](OpenProblems/DescGraph/Graph.lean), [`DescGraph.circuit_upper`](OpenProblems/DescGraph/Circuit.lean), [`DescGraph.circuit_lower_family`](OpenProblems/DescGraph/Circuit.lean); with every connective at unit cost: [`DescGraph.polycomp_avg_labeled_bfml`](OpenProblems/DescGraph/Iff.lean) and the other `_bfml` theorems | Proved, with size in negation normal form, with ¬, ∧, ∨, → at unit cost, with every connective (↔ included) at unit cost, and by symbol count. Not formalized: membership in E |
| 015 | For a structure over k unary predicates, let m be the second-largest number of elements sharing a complete unary type, counting zeros and ties, and C the least size of a sentence in negation normal form defining the structure among those with the same number of elements. Then 3m − 3 ≤ C ≤ 3m + 2000(2ᵏ + 2)⁴·√(m + 1). If the types of the n elements are drawn independently from a law q whose second-largest probability is q₍₂₎, then E\|C − 3nq₍₂₎\| ≤ K(1 + √(nq₍₂₎)) with an explicit K, and C/n → 3q₍₂₎ almost surely. The proof includes Lemma `una:lem:share` and equation `una:eq:product`. For the uniform law, E C ∼ 3n/2ᵏ, the case that the manuscript identifies with Theorem 12 of the CSL 2025 paper. No constant c makes 3·min(m₁, 2m) ≤ C + c hold for all structures over one predicate, where m₁ is the largest count. So the upper bound min(3m₁, 6m) + O(1) of Theorem 1 of that paper is not tight up to an additive constant, contrary to its conjecture. That upper bound is proved as well, as C ≤ min(3m₁, 6m) + (2ᵏ + 3)(8k + 21) | [`DescUnary.det_bounds`](OpenProblems/DescUnary/Det.lean), [`DescUnary.weighted`](OpenProblems/DescUnary/Expect.lean), [`DescUnary.slln`](OpenProblems/DescUnary/SLLN.lean), [`DescUnary.uniform_tendsto`](OpenProblems/DescUnary/Product.lean), [`DescUnary.not_additive_tight`](OpenProblems/DescUnary/Examples.lean), [`DescUnary.csl_upper`](OpenProblems/DescUnary/CSLUpper.lean) | Proved |

[STATUS.md](STATUS.md) gives the details, in its section on the rest of the collection.

## Definitions

The main theorems on the five questions are stated in terms of the definitions in these files of
[Dissertation/](Dissertation):

| Question | Files |
|---|---|
| Q1 | `Logic/Vocab.lean`, `UGF/Syntax.lean`, `UGF/NormalForm/Defs.lean` |
| Q2 | `PML/Syntax.lean`, `PML/Elim.lean` |
| Q3, Q4 | `Logic/Vocab.lean`, `SCL/Basic.lean`, `Games/Reachability.lean` |
| Q5 | Those of Q3 and Q4, and `Games/StrategyRank.lean`, `SCL/Bounded/Defs.lean`, `LFP1/Defs.lean` |

Those on the other problems use `Dissertation/Logic/Vocab.lean` and these files of
[OpenProblems/](OpenProblems):

| Problem | Files |
|---|---|
| 001 | `GRA/Basic.lean`, `Alg/Basic.lean`; the certificates in `AlgUpper/Defs.lean` (normal systems, 2-types, profiles, `Cert`, the tests `Node.OK`, `ValidCore`, `Cert.size`) and `AlgUpper/Main.lean` (`Valid`, `csize`, `B`); the source problem of the lower bound in `AlgLower/Tiling.lean` (`TilingInst`, `TilingInst.Yes`), with `exp4` in `AlgLower/LargeSound.lean`; the grid in `AlgLower/GridSound.lean` (`GridOn`, `IsGrid`); profiles in `AlgLower/Profiles.lean` (`TwoType`, `ty`, `profile`); `PredArityLe` in `AlgLower/FmBounds.lean`; the clauses of the reduction for finite satisfiability in `AlgFinite/Reduction.lean` |
| 005 | The definitions of the 005 core in `Dissertation/UGF` and `Dissertation/UGF1` (formulas, `IsGF`, `IsUGF1`, `Entails`, size, DAG-size); `UGF1/PL.lean` (propositional formulas, DAG-size, interpolants, `InterpBound`), `UGF1/WidthBound.lean` (`GuardWidth`), `UGF1/Conditional.lean` (`cPL`), `UGF1/Tableau.lean` (tableau constraint systems `WSys`, `Accepts`), `UGF1/TableauLemma.lean` (`leafT`, `commonT`), `UGF1/Compile.lean` (`Expands`), `UGF1/Reverse.lean` (`UGFBound`, `Separates`) |
| 002 | `GRA/Basic.lean`, `NoCyclic/Chains.lean` (the fragment `rotOps`), `NoCyclic/Upper.lean` and `NoCyclic/Arity.lean` (the lengths `explicitLen` and `binLen`), `Monadic/Basic.lean` and `NoCyclic/Lower.lean` (the reduction), `Ord/SmallModel.lean` (the ordered fragment and the arity `maxAr`) |
| 003 | The models of `Dissertation/PML/Syntax.lean`; `PBML/Syntax.lean` (`Term`, `Fml`, `Fml.Sat`, `Satisfiable`, the embedding `ofPML`), `PBML/Fragments.lean` (`Plain`, `NegOnly`), `PBML/Hall.lean` (Boolean types, diagrams `Dg`, `Admissible`, the Hall family `Fam`, `β`), `PBML/EqCert.lean` (`Names`, `Valid1`, `Desc`, `FinalN`, `survivors`, `famSize`), `PBML/SmallModel.lean` (`smallBound`), `PBML/Graded.lean` (`GFml`, `GSatisfiable`), `PBML/CountCert.lean` (parts, cells, profiles, `Cert`, `Cert.Valid`), with the bounds `dnB`, `valB` in `PBML/CountUpper.lean` and `suppB` in `PBML/CountReduce.lean`, `PBML/DiffSyntax.lean` (`DFml`, `DFml.Sat`, `DSatisfiable`, `toFml`), `PBML/DiffElim.lean` (`Guess`, `IsType`, `survivors`, `count`, `Final`); the source problems in `PBML/ArityLower.lean` (`bin`) and `PBML/CountLower.lean` (`ALCQIO`) |
| 013 | `CF/Basic.lean` (formulas, size, instances, triples, feasibility, shortest implicants, DNF size); the source problems in `CF/Lower.lean` (∃∀-SAT) and `CF/Succinct.lean` (succinct 3-SAT) |
| 014 | `FO/Basic.lean` (sentences, size, isomorphism), `DescGraph/Syntax.lean` (`descAll`, `descCard`), `DescGraph/Graph.lean` (`descGraph`, unlabeled graphs), `DescGraph/Polycomp.lean` (isomorphism classes, the biased law), `DescGraph/Circuit.lean` (circuits), `DescGraph/Full.lean` (the other measures), `DescGraph/IffSyntax.lean` (the syntax `BFml` with every connective at unit cost, and `bdescAll`, `bdescCard`, `bdescGraph`) |
| 015 | `FO/Basic.lean` (sentences, size, `DefinesAmongCard`), `DescUnary/Unary.lean` (unary vocabularies, types, the counts `mult`, `m₂` and the complexity `C`), `DescUnary/Examples.lean` (`m₁`), `DescUnary/SecondR.lean` (`secondR`), `DescUnary/Expect.lean` (random structures: `structOf`, `wt`), `DescUnary/Product.lean` (product laws) |

## Building

Needs [elan](https://github.com/leanprover/elan) and git. In this folder:

```
lake exe cache get                   # download Mathlib's build cache
lake build                           # build both libraries
lake env lean Check.lean             # print the axioms of the main theorems (Dissertation)
lake env lean CheckOpenProblems.lean # the same for OpenProblems
```
