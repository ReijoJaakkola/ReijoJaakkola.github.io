# Contents

**18 AI-written manuscripts on 15 problems** stated in my papers and doctoral dissertation. *Candidate* means that the manuscripts claim a full answer; *partial* means that they answer part of the problem or a restricted case; *formalized* means that the answer is also proved in Lean. Apart from the Lean proofs, none of the answers has been independently verified. The column *Lean* says how much of an answer is proved in the proof assistant Lean ([Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean)). The Lean code, definitions included, is also written by AI. *All but classes* means that the mathematical content of the answer is proved, but not the complexity classes it names (membership, hardness and running times).

| No. | Problem | Stated in | Status | Lean | Manuscripts |
| --- | --- | --- | --- | --- | --- |
| [001](#f001) | Decidability of GRA(s, E, ¬, C, ∩, ∃) | MFCS 2021 | Candidate | All but classes | 1 |
| [002](#f002) | GRA without cyclic permutation | CSL 2023 | Candidate | All but classes | 1 |
| [003](#f003) | Polyadic Boolean modal logics | CSL 2023 | Candidate | All but classes | 1 |
| [004](#f004) | Exponential models for UGF | Dissertation | Formalized | Proved | 1 |
| [005](#f005) | Craig interpolants in UGF₁ | Dissertation | Partial | All but classes | 1 |
| [006](#f006) | Projective Beth definability, fluted and forward logic | MFCS 2022 | Candidate | — | 1 |
| [007](#f007) | Preservation theorems, ordered logics | MFCS 2022 | Partial | — | 2 |
| [008](#f008) | Effective interpolation, interpolant existence | MFCS 2022 | Partial | — | 2 |
| [009](#f009) | Lyndon and Otto interpolation, guarded ordered logics | MFCS 2022 | Partial | — | 1 |
| [010](#f010) | Determined SCL sentences, finite structures | Dissertation | Formalized | Proved | 1 |
| [011](#f011) | Existentially looping SCL² | Dissertation | Candidate | All but classes | 1 |
| [012](#f012) | Separating ordinal for bounded SCL | Dissertation | Candidate | Partly | 1 |
| [013](#f013) | Counterfactual explanations | JELIA 2025 | Candidate | All but classes | 1 |
| [014](#f014) | Average-case description complexity | STACS 2023 | Candidate | All but classes | 2 |
| [015](#f015) | Description complexity of unary structures | CSL 2025 | Formalized | Proved | 1 |

<a name="f001"></a>

## 001. Is the ordered algebraic fragment GRA(s, E, ¬, C, ∩, ∃) decidable?

**Stated in** R. Jaakkola, [*Ordered Fragments of First-Order Logic*](https://doi.org/10.4230/LIPIcs.MFCS.2021.62), MFCS 2021, Table 1 (p. 62:7) and Section 8 (p. 62:13):

> Perhaps the most immediate technical problem is whether the logic GRA(s, E, ¬, C, ∩, ∃) is decidable.

**Proposed answer.** Yes. Satisfiability is 4-NExpTime-complete; finite satisfiability is undecidable.

**Status.** Candidate.

**Lean formalization.** Proved: the certificate bound behind the upper bound for satisfiability. A term with n nodes is satisfiable iff it has a valid certificate of size at most 2^2^2^2^(64(n+1)²), whatever the arities (`AlgUpper.sat_iff_cert`). The certificates are finite trees of tables, checked by the tests of the manuscript, and the proof includes the expansion lemma and the cardinality extension lemma (`AlgUpper.glue`, `AlgUpper.pump_model`). Also proved: the reduction behind the lower bound. It maps a tiling problem on the square of side 2^2^2^2^m, with m in unary, to terms of polynomial size with predicates of arity at most five, which are satisfiable, and also finitely satisfiable, iff the square can be tiled (`AlgLower.red_spec`, `AlgLower.red_correct_fin`). The proof includes the lemma forcing a sort of size 2^2^2^2^m, the grid lemma and the corollary on fourfold exponentially many profiles (`AlgLower.largeTerm_forces`, `AlgLower.grid_sound`, `AlgLower.profTerm_profiles`). Also proved: the reduction behind the undecidability of finite satisfiability. The proof reduces from sentences built from clauses ∀v₁v₂ α, ∀v₁∃v₂ β and clauses saying that for every v₁ in U exactly half of the domain satisfies γ(v₁, v₂). These translate into GRA(s, E, ¬, C, ∩, ∃), with predicates of arity at most four and size at most 100\|φ\| + 9, and a finite structure satisfies such a sentence iff it has an expansion that satisfies the translation (`AlgFinite.red_correct`, `AlgFinite.red_finSat`). The proof includes the lemma on local bijections (`AlgFinite.bijections`). Not stated: the hardness of the source problems (of the tiling problem, by the usual simulation of machines, and of the source fragment of the undecidability proof) and the complexity classes. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**Satisfiability of the ordered algebraic fragment**](preprints/Ordered-Algebraic-Fragment-December-14-2026/paper.pdf) · [details and citation](preprints/Ordered-Algebraic-Fragment-December-14-2026/)  
  Satisfiability for the fragment GRA(s, E, ¬, C, ∩, ∃) of general relation algebra is 4-NExpTime-complete, and finite satisfiability is undecidable. The lower bound uses arithmetic gadgets, the upper bound a quantitative extension lemma for profiles.

<a name="f002"></a>

## 002. What is the complexity of general relation algebra without cyclic permutation?

**Stated in** R. Jaakkola and A. Kuusisto, [*Complexity Classifications via Algebraic Logic*](https://doi.org/10.4230/LIPIcs.CSL.2023.27), CSL 2023, Section 1 (p. 27:3):

> The only open case concerning the removal of a single operator is GRA \ p. We leave the study of the complexity and decidability of subsystems of GRA there in this introductory article.

**Proposed answer.** Satisfiability is NExpTime-complete. Every satisfiable term has a model of exponential size, and hardness holds already without equality and swap.

**Status.** Candidate.

**Lean formalization.** The mathematical content is proved. Upper bound: every satisfiable term of GRA(e, s, I, ¬, J, ∃) with n syntax nodes has a model with at most 2^(2^59·(n+5)^16) elements, whatever the arities of its symbols, so satisfiability and finite satisfiability coincide (`NoCyclic.upper_bound_nodes`, `NoCyclic.sat_iff_finSat`). The proof includes Lemmas `rot:lem:prod` and `rot:lem:eq`, and the small-model theorem that the manuscript cites, Theorem 6.13 of the Master's thesis *Algebraic Fragments of First-Order Logic* (R. Jaakkola, Tampere University, 2021): every satisfiable term T of GRA(s, I, ¬, C, ∩, ∃) has a model with at most 2^(9(\|T\|+m+1)²) elements, where m is the largest arity of a subterm of T (`Ord.thesis_6_13`). The thesis's proof of that theorem has a gap; the Lean proof uses another construction. Lower bound: the reduction from equality-free monadic first-order logic to closed terms of GRA(I, ¬, J, ∃), which preserves satisfiability and finite satisfiability and has quadratic size (`NoCyclic.red_sat`, `NoCyclic.red_finSat`, `NoCyclic.red_size`). Not formalized: NExpTime membership and running times. The NExpTime-hardness of the monadic class is not stated. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**Relation algebra without cyclic permutation**](preprints/GRA-Without-Cyclic-Permutation-December-14-2026/paper.pdf) · [details and citation](preprints/GRA-Without-Cyclic-Permutation-December-14-2026/)  
  Without cyclic permutation, satisfiability in general relation algebra is NExpTime-complete. Every satisfiable term has a model of exponential size, and hardness holds already without equality and swap.

<a name="f003"></a>

## 003. Satisfiability of polyadic Boolean modal logics with permutations

**Stated in** R. Jaakkola, [*Complexity of Polyadic Boolean Modal Logics: Model Checking and Satisfiability*](https://doi.org/10.4230/LIPIcs.CSL.2023.26), CSL 2023, Section 6 (pp. 26:16–26:17):

> For instance, one can most likely show that PML(p, s, ¬) has an ExpTime-complete satisfiability problem, which we have not yet been able to do. In this direction a natural intermediate problem would be to establish that PML(p, s) + ⟨E⟩ has an ExpTime-complete satisfiability problem […]. […] we are also quite confident that PML(p, s, ¬) could be extended with counting without affecting its ExpTime-completeness. Another obvious direction would be to show that if the number of accessibility relations and their arities are bounded by a constant, then the satisfiability problem of PML(p, s, ¬, ∩) extended with an equality operator I is ExpTime-complete.

**Proposed answer.** PML(p, s) + ⟨E⟩ and PML(p, s, ¬) are ExpTime-complete, even with unbounded arities, and PML(I, p, s, ¬, ∩) is ExpTime-complete over bounded signatures. With tuple counting, which the paper expected to stay in ExpTime, the manuscript shows NExpTime-completeness.

**Status.** Candidate. The dissertation asks the question for PML(s, p, ¬) again, as Chapter 5, Question 2 (p. 149).

**Lean formalization.** For the dissertation's Question 2, the mathematical core is proved: satisfiability of PML(p, s, ¬) reduces, with length at most 6(\|φ\|+1)^4, to PML(p, s) + ⟨E⟩, where a type elimination over at most 2^(6(\|φ\|+1)^4) candidate types decides it (`PML.q2_decision`, `PML.q2_counts`). The other results of the manuscript are proved as well, as bounds on witnesses and as reductions. Over bounded signatures, PML(I, p, s, ¬, ∩) is decided by certificates with polynomially many named elements (`PBML.EqUp.eq_upper`, `PBML.EqUp.eq_counts`, with the Hall lemma `PBML.EqUp.lemma_hall`). With unbounded arities, a satisfiable formula has a model of exponential size (`PBML.Small.small_model`). With tuple counting, a satisfiable formula has a valid certificate with at most 2^(4(n+3)²) distinguished elements, at most 2^(12(n+3)²) profiles of positive multiplicity, and numbers that are infinite or below 2^(2^(16(n+3)²)) (`PBML.CountUp.count_upper_size`, with the lemmas `PBML.Count.polar_H` and `PBML.Count.marginal`). With the difference modality, satisfiability of PML(p, s) + ⟨d⟩ is decided by a type elimination with guessed numbers of realizations, and a satisfiable formula has a model with at most 2·2^\|φ\| worlds (`PBML.Diff.sat_iff_elim`, `PBML.Diff.small_model`). The reductions behind the lower bounds, from ML + ⟨E⟩ (to PML(I, ¬, ∩) and to PML(p, s) + ⟨d⟩), from binary ML(¬, ∩) and from ALCQIO, are proved (`PBML.eq_lower`, `PBML.Diff.diff_lower`, `PBML.Arity.arity_lower`, `PBML.count_lower`). The complexity classes and the hardness of the source problems are not stated. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**Satisfiability of polyadic Boolean modal logics**](preprints/Polyadic-Boolean-Modal-Logics-December-14-2026/paper.pdf) · [details and citation](preprints/Polyadic-Boolean-Modal-Logics-December-14-2026/)  
  Satisfiability of polyadic Boolean modal logic is ExpTime-complete when accessibility relations may be permuted and complemented, even with unbounded arities, and stays in ExpTime with equality and intersection over bounded signatures. It is NExpTime-complete with intersection when the arity is part of the input, and when successor tuples are counted.

<a name="f004"></a>

## 004. Does every satisfiable sentence of the uniform guarded fragment have a model of exponential size?

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, Chapter 5, Question 1 (p. 149):

> Does every satisfiable sentence φ of UGF have a model of size at most exponential with respect to the size of φ? We expect the answer to be yes and this would yield a new proof for the fact that the satisfiability problem for UGF is NExpTime-complete.

**Proposed answer.** Yes. Every satisfiable sentence has a finite model whose size is at most exponential in the length of the sentence.

**Status.** Formalized.

**Lean formalization.** Proved: every satisfiable UGF sentence φ, with relation symbols of positive arity, has a finite model with at most 2^(2^21·(\|φ\|+1)^6) elements (`UGF.ugf_exponential_model_property`). The proof includes the Scott normal form of the dissertation (Lemma 2.27), so it assumes no cited result. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**Exponential finite models for the uniform guarded fragment**](preprints/Exponential-Models-for-UGF-December-14-2026/paper.pdf) · [details and citation](preprints/Exponential-Models-for-UGF-December-14-2026/)  
  Every satisfiable sentence of the uniform guarded fragment has a finite model of exponential size. The construction assembles finite witnesses by controlling the exact supports of relational atoms, which uniformity makes possible.

<a name="f005"></a>

## 005. How hard is it to construct Craig interpolants in the uniform one-dimensional guarded fragment?

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, Section 1.1.2 (p. 19):

> Our existence proofs for interpolants are non-constructive. They therefore leave open the computational complexity of constructing such interpolants, as well as the development of decision procedures for the corresponding interpolation problems.

**Proposed answer.** A type-elimination algorithm constructs interpolants of doubly exponential size and exponential quantifier rank, and of exponential DAG-size for bounded arity, within matching time bounds; lower bounds of the same exponential height hold. For unbounded arity the DAG-size question is tied to open problems in circuit complexity and remains open.

**Status.** Partial.

**Lean formalization.** Proved: the construction and the decision test (`UGF.cip`, `UGF.entails_iff`), the upper bounds on size and quantifier rank (`UGF.ordinaryupper`, `UGF.rank`) and on DAG-size for bounded arity (`UGF.common`, `UGF.bounded`), and the lower bounds (`UGF.lower`). Also proved: the corollary for a bounded number of variables per guard, with interpolants in GF² for entailments in GF² (`OpenProblems.UGF1.width_interpolant`, `OpenProblems.UGF1.twoVar_interpolant`); the reduction to propositional interpolation, c_UGF₁(n) ≤ 2^p(n)·(1 + c_PL(2^p(n))) with p(n) = 245(n+4)³, and its corollary for quasipolynomial propositional interpolants (`OpenProblems.UGF1.reduction`, `OpenProblems.UGF1.conditional`). With tableau constraint systems in place of nondeterministic machines: the succinct tableau encoding; the passage from interpolants of DAG-size c(n) to circuit separators of DAG-size c(n)·2^(8r+5), with padding (`OpenProblems.UGF1.reverse`); and the conditional lower bound, with the circuit lower bound as an explicit hypothesis (`OpenProblems.UGF1.lower_conditional`). Not formalized: the running times, the translation of machines into tableau constraint systems, and the complexity classes. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**Craig interpolation in the uniform one-dimensional guarded fragment**](preprints/Interpolants-in-UGF1-December-14-2026/paper.pdf) · [details and citation](preprints/Interpolants-in-UGF1-December-14-2026/)  
  Craig interpolants for the uniform one-dimensional guarded fragment have doubly exponential size, exponential quantifier rank and, for bounded arity, exponential DAG-size, and lower bounds of the same exponential height hold. For unbounded arity, the DAG-size question is tied to open problems in circuit complexity.

<a name="f006"></a>

## 006. Do the fluted and forward fragments have the projective Beth definability property?

**Stated in** B. Bednarczyk and R. Jaakkola, [*Towards a Model Theory of Ordered Logics: Expressivity and Interpolation*](https://doi.org/10.4230/LIPIcs.MFCS.2022.15), MFCS 2022, Section 4.1 (p. 15:8):

> We left open the question whether L<sub>suf</sub> and L<sub>inf</sub> have the Projective Beth Definability Property (PBDP).

**Proposed answer.** No. Projective Beth definability fails for both fragments, as the paper conjectured.

**Status.** Candidate.

- [**Beth definability and relativized interpolation**](preprints/Ordered-Beth-Definability-December-14-2026/paper.pdf) · [details and citation](preprints/Ordered-Beth-Definability-December-14-2026/)  
  Projective Beth definability fails for the fluted and forward fragments. For the guarded prefix and guarded forward fragments, Lyndon interpolation holds even when all quantifiers must be guarded by a fixed set of relation symbols.

<a name="f007"></a>

## 007. Łoś–Tarski and other preservation theorems for ordered logics

**Stated in** B. Bednarczyk and R. Jaakkola, [*Towards a Model Theory of Ordered Logics: Expressivity and Interpolation*](https://doi.org/10.4230/LIPIcs.MFCS.2022.15), MFCS 2022, Section 5, item 1 (p. 15:13):

> One example is to investigate the Łoś-Tarski Preservation Theorem as well as other preservation theorems. While we think that we already have a working construction for guarded ordered logics, the status of ŁTPT holding for L<sub>pre</sub>, L<sub>suf</sub>, and L<sub>inf</sub> is not clear.

**Proposed answer.** The Łoś–Tarski theorem holds for the guarded prefix and guarded forward fragments. Homomorphism preservation holds for both guarded fragments, also over finite structures, and for the unguarded prefix fragment. For the unguarded forward fragment, Ding's fluted counterexample transfers: Łoś–Tarski fails, while homomorphism preservation holds.

**Status.** Partial. Later work by others settles the remaining cases: Yin (2026) proved the unguarded prefix case and, independently, the guarded suffix and forward cases; Ding (2026) refuted the fluted case. The manuscripts attribute these results.

- [**Preservation in guarded ordered logic**](preprints/Guarded-Ordered-Los-Tarski-December-14-2026/paper.pdf) · [details and citation](preprints/Guarded-Ordered-Los-Tarski-December-14-2026/)  
  The Łoś–Tarski theorem for the guarded prefix and guarded forward fragments: a sentence is preserved under substructures if and only if it is equivalent to a universal sentence of the same fragment. Related preservation results were obtained independently by Yin.
- [**Homomorphisms and existential definability**](preprints/Ordered-Homomorphism-Preservation-December-14-2026/paper.pdf) · [details and citation](preprints/Ordered-Homomorphism-Preservation-December-14-2026/)  
  Homomorphism preservation for the guarded prefix and guarded forward fragments, also over finite structures, and for the unguarded prefix fragment. For the unguarded forward fragment, Ding's results on the fluted fragment transfer: homomorphism preservation holds, also over finite structures, and the Łoś–Tarski theorem fails.

<a name="f008"></a>

## 008. Effective interpolation and interpolant existence for ordered logics

**Stated in** B. Bednarczyk and R. Jaakkola, [*Towards a Model Theory of Ordered Logics: Expressivity and Interpolation*](https://doi.org/10.4230/LIPIcs.MFCS.2022.15), MFCS 2022, Section 5, item 2 (p. 15:13):

> Another work direction is to take a look at on effective interpolation, similarly to what has been proposed in […] as well as on the interpolant existence problem for L<sub>inf</sub> and L<sub>suf</sub> […].

**Proposed answer.** For the equality-free prefix fragment, uniform and Lyndon interpolants of exponential size are constructed explicitly. For the fluted and forward fragments, deciding whether an interpolant exists is Tower-complete when the shared vocabulary is unary. The general interpolant-existence problem remains open.

**Status.** Partial. Yin (2026) independently established uniform interpolation and its effective construction for the ordered fragment; see also Schmidt and Yin (2026). The size bounds have not been compared with theirs.

- [**Uniform and Lyndon interpolation for the prefix fragment**](preprints/Prefix-Uniform-and-Lyndon-Interpolation-December-14-2026/paper.pdf) · [details and citation](preprints/Prefix-Uniform-and-Lyndon-Interpolation-December-14-2026/)  
  Uniform interpolants and Lyndon interpolants of exponential formula size for the equality-free prefix fragment of ordered first-order logic, by an explicit construction.
- [**Interpolant existence with a unary interface**](preprints/Interpolant-Existence-Unary-Interface-December-14-2026/paper.pdf) · [details and citation](preprints/Interpolant-Existence-Unary-Interface-December-14-2026/)  
  For the equality-free fluted and forward fragments, which lack Craig interpolation, deciding whether two sentences have an interpolant is Tower-complete when their shared vocabulary is unary.

<a name="f009"></a>

## 009. Do guarded ordered logics have Lyndon or Otto interpolation?

**Stated in** B. Bednarczyk and R. Jaakkola, [*Towards a Model Theory of Ordered Logics: Expressivity and Interpolation*](https://doi.org/10.4230/LIPIcs.MFCS.2022.15), MFCS 2022, Section 5, item 2 (p. 15:13):

> It is also interesting whether the guarded ordered logics enjoy stronger versions of interpolations, e.g. Lyndon’s interpolation or Otto’s interpolation.

**Proposed answer.** Lyndon interpolation holds for the guarded prefix and guarded forward fragments, and still holds when all quantifiers must be guarded by a fixed set of relation symbols, an analogue of Otto's interpolation. The guarded suffix (fluted) fragment is not covered.

**Status.** Partial.

- [**Lyndon interpolation in guarded ordered logic**](preprints/Guarded-Ordered-Lyndon-Interpolation-December-14-2026/paper.pdf) · [details and citation](preprints/Guarded-Ordered-Lyndon-Interpolation-December-14-2026/)  
  Lyndon interpolation for the guarded prefix and guarded forward fragments: an interpolant exists that uses each shared predicate only with a sign it has in both sentences. The proof is a polarity-sensitive amalgamation.
- Also relevant: [**Beth definability and relativized interpolation**](preprints/Ordered-Beth-Definability-December-14-2026/paper.pdf), listed under another problem.

<a name="f010"></a>

## 010. Is every SCL sentence equivalent, over finite structures, to one that is determined on every finite structure?

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, Section 4.6.1 (p. 139) and Chapter 5, Question 4 (p. 149):

> Is every sentence of SCL equivalent over finite structures to a sentence of SCL which is determined in every finite structure?

**Proposed answer.** Yes. Over finite structures, every SCL sentence is equivalent to one whose evaluation games are determined. The proof interleaves the evaluation game with a reachability game for the complement.

**Status.** Formalized.

**Lean formalization.** Proved, for finite vocabularies and finite non-empty structures, without assuming any cited result (`SCL.Determined.determined_equivalent`). The manuscript obtains closure of SCL under negation on finite structures from Theorem 4.21 of the dissertation and a theorem of Immerman. The Lean proof instead compares the stages of evaluation games inside SCL. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**Determined representations over finite structures**](preprints/Determined-SCL-on-Finite-Structures-December-14-2026/paper.pdf) · [details and citation](preprints/Determined-SCL-on-Finite-Structures-December-14-2026/)  
  On finite structures, every sentence of static computation logic (SCL) is equivalent to one whose evaluation games are determined. The construction interleaves reachability games.

<a name="f011"></a>

## 011. Is satisfiability decidable for existentially looping SCL²?

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, p. 105 and Chapter 5, Question 3 (p. 149):

> Is the satisfiability problem of existentially looping SCL<sup>2</sup> decidable? If this were the case, it would be to the best of our knowledge the first decidable extension of FO<sup>2</sup> with recursion.

**Proposed answer.** Yes. Satisfiability and finite satisfiability are NExpTime-complete, and every satisfiable sentence has a model of exponential size.

**Status.** Candidate.

**Lean formalization.** Proved: a satisfiable sentence φ has a model with at most 2^(24\|φ\|+4) elements, so satisfiability and finite satisfiability coincide (`SCL.ExLoop.sat_iff_fin`). NExpTime membership and hardness are not formalized. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**Existentially looping two-variable static computation logic**](preprints/Existentially-Looping-SCL2-December-14-2026/paper.pdf) · [details and citation](preprints/Existentially-Looping-SCL2-December-14-2026/)  
  Satisfiability for the existentially looping two-variable fragment of static computation logic is NExpTime-complete. Choosing rank-minimizing representatives gives models of exponential size.

<a name="f012"></a>

## 012. What is the least ordinal α for which α-bounded SCL is not contained in SCL?

**Stated in** R. Jaakkola, [*Results on Computational Logics: Complexity, Expressivity and Model Theory*](https://urn.fi/URN:ISBN:978-952-03-4675-1), doctoral dissertation, Tampere University, 2026, Chapter 5, Question 5 (p. 149):

> It is straightforward to generalize finite bounded evaluation games to α-bounded evaluation games, where α is an ordinal. We call the resulting logic α-bounded SCL. […] Thus it is natural to ask what is the smallest countable ordinal α for which α-bounded SCL is not contained in SCL?

**Proposed answer.** The least lightface Σ¹₁-reflecting ordinal, defined by parameter-free existential second-order reflection over the constructible hierarchy.

**Status.** Candidate. The dissertation does not define α-bounded games for infinite α. The manuscript bounds Verifier's winning rank by α, as in the seminar talk *Expressing boundedness in static computational logic* (January 2025), and shows that this agrees with the dissertation's bounded SCL at α = ω.

**Lean formalization.** Part I is proved (`Bounded.part1`): the separating ordinal is the least α such that no SCL sentence defines, among well-orders, those of type below α. It is also the least such α for ∀SO, and it is a countable limit ordinal greater than ω. The proof includes Theorem 4.21 of the dissertation (SCL ≡ LFP₁, with polynomial translations). The identification with the least lightface Σ¹₁-reflecting ordinal is not formalized: it depends on Lemma 23 of Aguilera and Pakhomov (2023). See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**The first separating ordinal for SCL**](preprints/SCL-Separating-Ordinal-December-14-2026/paper.pdf) · [details and citation](preprints/SCL-Separating-Ordinal-December-14-2026/)  
  The least countable ordinal α for which static computation logic (SCL) with Verifier's winning rank bounded by α is not expressible in unbounded SCL is the least lightface Σ¹₁-reflecting ordinal, defined by parameter-free existential second-order reflection over the constructible hierarchy.

<a name="f013"></a>

## 013. What is the complexity of the non-simplified counterfactual explanation problems?

**Stated in** T. Geibinger, R. Jaakkola, A. Kuusisto, X. Liu and M. Vilander, [*Why This and Not That? A Logic-Based Framework for Contrastive Explanations*](https://doi.org/10.1007/978-3-032-04587-4_4), JELIA 2025; full version [arXiv:2507.08454](https://arxiv.org/abs/2507.08454), Section 4.3, before Theorem 4.10 (p. 16):

> Our next result shows that already the simplified problems are Σ₂ᵖ complete. We leave the complexity of the non-simplified problems for future work.

**Proposed answer.** Both problems are Σ₂ᵖ-complete, except for arbitrary inputs with CNF outputs and a size budget written in binary, where they are NExpTime-complete.

**Status.** Candidate.

**Lean formalization.** The mathematical content is proved, for both problems and every row of the classification (`CF.row1_upper` to `CF.row4_lower`). Witness bounds: every yes-instance has a feasible triple over the input symbols of cost at most the budget, and, depending on the row, at most \|s\| + n or n·2ⁿ + n, where n is the number of input symbols. Reductions, with explicit size bounds: from shortest implicants (rows 1 and 3), from ∃∀-SAT (row 2) and from succinct 3-SAT with a budget written in binary (row 4). Also proved: Lemma `exp:lem:marker` (the optimum is si(F) + 2), Proposition `exp:prop:dnf` as a witness bound and a reduction, and inequality (1). Not formalized: the complexity classes and running times. The hardness of the source problems is not stated. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**Complexity of counterfactual explanations and differences**](preprints/Counterfactual-Explanations-December-14-2026/paper.pdf) · [details and citation](preprints/Counterfactual-Explanations-December-14-2026/)  
  Two counterfactual explanation problems for propositional formulas are Σ₂ᵖ-complete, except for arbitrary inputs with CNF outputs and a size budget written in binary, where they are NExpTime-complete.

<a name="f014"></a>

## 014. What is the average-case first-order description complexity of a structure?

**Stated in** R. Jaakkola, A. Kuusisto and M. Vilander, [*Relating Description Complexity to Entropy*](https://doi.org/10.4230/LIPIcs.STACS.2023.38), STACS 2023, Remark 15 (p. 38:14):

> Since for every isomorphism class M we have that C<sub>FO[τ]</sub>(M) = O(n<sup>m</sup>), there is a small gap between this upper bound and the lower bound established in Theorem 14. Even in the case of graphs it seems an open problem to determine the average case FO-description complexity of an isomorphism class […].

**Proposed answer.** Θ(n²/log n) for graphs, and Θ(nʳ/log n) for every vocabulary of maximum arity r ≥ 2, both in the worst case and on average. Constructing explicit graphs of maximal description complexity would give strong Boolean circuit lower bounds; that question remains open.

**Status.** Candidate.

**Lean formalization.** Proved, with explicit constants: every n-element structure over a vocabulary of maximum arity r ≥ 2 has a sentence of size O(nʳ/log n) defining it among all structures, and the maximum and the expected description complexity are Ω(nʳ/log n), for uniform labeled structures, uniform isomorphism classes and the biased law (`DescGraph.polycomp_upper`, `DescGraph.polycomp_max`, `DescGraph.polycomp_avg_labeled`, `DescGraph.polycomp_avg_classes`, `DescGraph.polycomp_biased`). For graphs: the upper bound O(n²/log n), and the lower bound Ω(n²/log n) for almost all labeled and almost all unlabeled graphs (`DescGraph.graph_almost_all_labeled`, `DescGraph.graph_almost_all_unlabeled`). Also proved: C_FO(G) = O(n log n + s) for adjacency circuits of size s with bounded fan-in, and the resulting circuit lower bounds Ω(2^m/m) at all large input lengths m (`DescGraph.circuit_upper`, `DescGraph.circuit_lower_family`). Sizes are measured in negation normal form. The bounds also hold, with other constants, when ¬, ∧, ∨, → have unit cost, when every connective has unit cost, ↔ included (`DescGraph.polycomp_avg_labeled_bfml` and the other `_bfml` theorems), and when every symbol is counted. Not formalized: the membership of the constructed language in E. See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**Graph description complexity**](preprints/Graph-Description-Complexity-December-14-2026/paper.pdf) · [details and citation](preprints/Graph-Description-Complexity-December-14-2026/)  
  How long must a first-order sentence be to define a given graph up to isomorphism? Encoding Lupanov's rectangle decomposition gives O(n²/log n) for every n-vertex graph, and almost all graphs need that much. Constructing such graphs explicitly would give strong Boolean circuit lower bounds.
- [**Description complexity beyond graphs**](preprints/Description-Complexity-Beyond-Graphs-December-14-2026/paper.pdf) · [details and citation](preprints/Description-Complexity-Beyond-Graphs-December-14-2026/)  
  For every relational vocabulary of maximum arity r ≥ 2, the shortest first-order sentence defining an n-element structure has size Θ(nʳ/log n) in the worst case and on average. This closes the logarithmic gap left in the STACS 2023 paper.

<a name="f015"></a>

## 015. Are the description-complexity bounds for unary structures tight?

**Stated in** R. Jaakkola, A. Kuusisto and M. Vilander, [*Description Complexity of Unary Structures in First-Order Logic with Links to Entropy*](https://doi.org/10.4230/LIPIcs.CSL.2025.17), CSL 2025, Section 6 (after Figure 1) and Section 7:

> We conjecture that the upper bound given by Theorem 1 is in reality tight up to the constant c<sub>τ</sub>. […] An obvious future goal would be to close the gaps between the upper and lower bounds.

**Proposed answer.** The gap closes the other way: the shortest defining sentence has size 3m up to lower-order terms, where m is the second-largest number of elements sharing a complete unary type. So the lower bound is asymptotically tight and the conjecture fails.

**Status.** Formalized.

**Lean formalization.** Proved, with explicit constants. For a structure over k unary predicates, let m be the second-largest number of elements sharing a complete unary type (counting zeros and ties), and C the least size of a sentence in negation normal form defining the structure among those with the same number of elements. Then 3m − 3 ≤ C ≤ 3m + 2000(2ᵏ+2)⁴·√(m+1) (`DescUnary.det_bounds`). If the types of the n elements are drawn independently from a law q whose second-largest probability is q₍₂₎, the expected value of \|C − 3nq₍₂₎\| is at most K(1 + √(nq₍₂₎)) with an explicit K, and C/n → 3q₍₂₎ almost surely (`DescUnary.weighted`, `DescUnary.slln`). Also proved: Lemma `una:lem:share`; equation `una:eq:product` with the remarks after it, including E C ∼ 3n/2ᵏ for the uniform law (`DescUnary.uniform_tendsto`); and the failure of the additive-tightness conjecture. No constant c makes 3·min(m₁, 2m) ≤ C + c hold for all structures over one predicate, where m₁ is the largest count, so the upper bound min(3m₁, 6m) + O(1) of Theorem 1 of the CSL 2025 paper is not tight up to an additive constant (`DescUnary.not_additive_tight`). The lower bound, which the manuscript takes from Theorem 8 of that paper, is proved directly. The upper bound of Theorem 1, which the manuscript cites for comparison, is proved as well, as C ≤ min(3m₁, 6m) + (2ᵏ+3)(8k+21) (`DescUnary.csl_upper`). See the [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean).

- [**Description complexity of weighted unary structures**](preprints/Unary-Description-Complexity-December-14-2026/paper.pdf) · [details and citation](preprints/Unary-Description-Complexity-December-14-2026/)  
  The shortest first-order sentence defining a unary structure among structures of the same size has size 3m up to lower-order terms, where m is the second-largest number of elements sharing a complete unary type. This gives the expected description size of random structures with weighted types.
