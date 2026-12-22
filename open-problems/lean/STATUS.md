# Lean formalization of answers to the dissertation's open questions and to other problems of the collection

**Caveats first.**
- **Q1–Q5: every in-scope target is proved (2026-12-21): layer 1 only, and for Q5 only Part I (see the scope decisions below).** The other problems of the collection are formalized in part, in a second library (see [Beyond Q1–Q5](#beyond-q1q5-the-rest-of-the-collection-openproblems)). The definitions were written by AI, like the proofs. The main theorems are stated in terms of `Logic/Vocab.lean`, `SCL/Basic.lean`, `Games/Reachability.lean` (the core; Q3, Q4), `UGF/Syntax.lean`, `UGF/NormalForm/Defs.lean` (Q1), `PML/Syntax.lean`, `PML/Elim.lean` (Q2), and `Games/StrategyRank.lean`, `SCL/Bounded/Defs.lean`, `LFP1/Defs.lean` (Q5).
- **Cited results.** These are carried as named `Prop` hypotheses (never `axiom`), quoting their source and theorem number, until they are discharged.
- **Never weakened.** Statements are not weakened to get a green build. A located gap is recorded here as a result.
- **012 (Q5): the manuscript's answer depends on a published result that is not proved here.** The manuscript identifies the least separating ordinal with `σ_lf`, the least lightface `Σ¹₁`-reflecting ordinal of the constructible hierarchy. That identification depends on Aguilera–Pakhomov, Lemma 23 (J. P. Aguilera and F. Pakhomov, *The Π¹₂ consequences of a theory*, J. London Math. Soc. 107(3):1045–1073, 2023, doi:10.1112/jlms.12707; arXiv:2109.11652, §6, p. 19, statement checked verbatim on 2026-12-18). That lemma codes `L_β ⊨ ϑ`, for existential second-order sentences `ϑ` of set theory, by a first-order formula with a ternary predicate over the order `(β, <)`. **The `σ_lf` form of the answer is correct only if that lemma is.**
  - **Scope decision (author, 2026-12-20): only Part I.** Only Part I is formalized. Part I says that the least separating ordinal is the least `α` such that "well-order of type `< α`" is not SCL-definable, and that this is also the least `α` for which it is not `∀SO`-definable. Part I uses no cited result. The step from Part I to `σ_lf` (the only place Lemma 23 enters) is **not formalized**. See `notes/012-plan.md`.
- **Scope.** Only layer 1 (the combinatorial core) is in scope. On 2026-12-17 the author dropped layer 2, the complexity-class statements: membership and hardness for ExpTime, NExpTime and so on, and polynomial running times. Explicit bounds on the size of constructed objects are layer 1 and stay in scope.
  - **Scope decision (author, 2026-12-21): only Q1–Q5 are in scope.** §1.1.2 (interpolants, 005) and Remark 4.28 are not among them. The 005 results already proved stay in the library. Its remaining items (Corollary `int:cor:width`, Theorem `int:thm:reduction`, Corollary `int:cor:conditional`) were left out.
  - **Scope decision (author, 2026-12-22): the rest of the collection.** The formalization extends to the other problems of the collection except 006–009, which brings 005's remaining items back in scope. See [Beyond Q1–Q5](#beyond-q1q5-the-rest-of-the-collection-openproblems).

Dissertation: R. Jaakkola, *Results on Computational Logics: Complexity, Expressivity and Model Theory*, doctoral dissertation, Tampere University, 2026 (https://urn.fi/URN:ISBN:978-952-03-4675-1). Page numbers are printed page numbers.
Manuscripts: `open-problems/preprints/*/build/body.tex` in the website repo (ReijoJaakkola.github.io).

## Targets

| Dissertation question | Manuscript | Layer 1 (combinatorial core) | Layer 2 (complexity classes) |
|---|---|---|---|
| Q1 (p. 149): UGF exponential model property | Exponential-Models-for-UGF (004) | **proved**, no cited results. The proof includes the dissertation's Scott normal form (Lemma 2.27), in a strengthened form (see below) | out of scope (the running time of the normal-form procedure) |
| Q2 (p. 149): complexity of PML(s,p,¬) | Polyadic-Boolean-Modal-Logics (003), its two theorems answering Q2 (`mod:th:pos`, `mod:th:sign`) | **proved**, no cited results: the reduction and the type elimination, with explicit bounds (see below) | out of scope (ExpTime membership; hardness is cited by the manuscript) |
| Q3 (p. 149): existentially looping SCL² decidable? | Existentially-Looping-SCL2 (011) | **proved**, no cited results (see below) | out of scope |
| Q4 (p. 149): determined SCL equivalents on finite structures | Determined-SCL-on-Finite-Structures (010) | **proved**, no cited results (since 2026-12-18). Closure of SCL under negation on finite structures (p. 101), formerly the hypothesis `NegClosedFin`, is proved by a stage comparison inside SCL (see below) | — |
| Q5 (p. 149): least α with α-bounded SCL ⊄ SCL | SCL-Separating-Ordinal (012) | **Part I proved** (2026-12-21), no cited results: the least separating ordinal is `δ_SCL = δ_USO`, a countable limit `> ω` (see below). Part I only, by the author's decision (2026-12-20). The manuscript's `σ_lf` form **depends on the cited Aguilera–Pakhomov Lemma 23** and is not formalized (see Caveats). The proof includes Theorem 4.21 (pp. 99–101, `SCL ≡ LFP₁`), with explicit polynomial translations in both directions (see below) | — |
| §1.1.2 (p. 19): constructing interpolants (UGF₁) | Interpolants-in-UGF1 (005) | core **proved**, no cited results: Theorem `int:thm:cip`, the construction and the decision test, the size bound of Theorem `int:thm:ordinaryupper`, Corollary `int:cor:rank`, Theorem `int:thm:common`, the size part of Theorem `int:thm:bounded`, and the lower bounds of Theorem `int:thm:lower` with the Trace lemma (see below). The remaining results are proved in `OpenProblems/UGF1`: see [Beyond Q1–Q5](#beyond-q1q5-the-rest-of-the-collection-openproblems) | out of scope (running times) |
| Remark 4.28 (p. 104): SCL² satisfiability non-arithmetical | none | excluded: no manuscript, and not one of Q1–Q5 (author's decision 2026-12-21) | — |

**Q1–Q5: nothing in scope remains** (2026-12-21). They are proved within the scope decisions in the Caveats. For the rest of the collection, see [Beyond Q1–Q5](#beyond-q1q5-the-rest-of-the-collection-openproblems).

## Proved so far

All of these build with no `sorry`. `Check.lean` (`lake env lean Check.lean`) prints their axioms: only `propext`, `Classical.choice`, `Quot.sound`.

### SCL core (`Games/Reachability.lean`, `SCL/*.lean`)
- Games on arenas: winning = membership in the attractor (`Arena.wins_iff_mem_attr`); transfer of winning along back-and-forth relations (`Arena.attr_transfer`, `Arena.attrUntil_transfer`, across universes).
- SCL syntax and the evaluation game `𝒢∞` (Definitions 4.6–4.9). Here `Arena.rank` is the attractor *stage*, one more than the ordinal rank of Proposition 4.3. It is used only inside proofs.
- Truth of a sentence does not depend on the assignment (`holds_sentence`). Truth is invariant under bijections of the domain (`holds_transport_iff`).
- **Sanity checks** (`SCL/Sanity.lean`): on claim-free formulas game truth is Tarski truth (`holds_iff_sat`); `L C_L` is neither true nor false (`label_claim_undetermined`).
- **Strategy ranks** (`Games/StrategyRank.lean`, for 012). `Arena.RankLT i v α` is the dissertation's `rank_i(𝒢, v) < α` (§4.1.1, slides 13–14). The rank of a strategy is the rank of its tree of plays, with root `[v]` and leaves of rank 0. `rankLT_iff_mem_stage`: `RankLT i v α ↔ v ∈ stage i α`. Strategies are positional, as in the dissertation.

### 011 / Q3, layer 1 (`SCL/ExLoop/*.lean`)
- **Main statement** (`ExLoop.sat_iff_fin`): an existentially looping SCL² sentence `φ` is satisfiable iff it is true in a structure on `Fin n` with `0 < n ≤ 2^(24|φ|+4)` (`|φ|` = `Formula.size`). Corollary `ExLoop.sat_iff_finsat`: satisfiability = finite satisfiability.
- This is the model-size part of the manuscript's Theorem `loop:thm:main`, which claims `2^{p(|φ|)}` for some polynomial `p`. The bound here has a linear exponent. The proof cites no published result.
- Proof structure, compared with the manuscript:
  - The construction is the manuscript's. It uses extended 1-types and pair types (§1, `Types.lean`). A structure is defined by prescribed pair types (`PairStructure.lean`). The model has kings, rank-minimizing representatives with conditional selection for kings, and three layers so that prescribed orientations do not clash (`Model.lean`).
  - The transfer of winning positions (`Transfer.lean`) is reorganized. The manuscript inducts over the strongly connected components of the control graph in reverse topological order, with an inner induction on component-local ranks `r_C`. The Lean proof does one induction on the pair (number of control states reachable, global rank in 𝔄). Representatives minimize the maximum global rank over the set of quantifiers the witness still needs.
  - No gap in the manuscript's argument was found. The reorganization is for convenience in Lean.
- **Not formalized (layer 2):** NExpTime membership, which needs polynomial-time model checking on finite structures and a machine model; and NExpTime-hardness, which follows from FO² (Grädel–Kolaitis–Vardi 1997).

### 004 / Q1, layer 1 (`UGF/*.lean`)
- **Main statement** (`UGF.ugf_exponential_model_property`, in `UGF/Main.lean`):
  - Every satisfiable UGF sentence `φ` has a finite model with at most `2 ^ (2^21 · (|φ|+1)^6)` elements.
  - `|φ|` is `Fml.size`, the symbol count.
  - This is the manuscript's Theorem 1 ("there is a polynomial `p`…") with `p(n) = 2^21 (n+1)^6` explicit.
  - Assumptions: relation symbols have positive arity, and the variable type is inhabited.
  - The proof cites no published result. The normal form, which the manuscript cites, is proved here (next item).
- **Scott normal form: the dissertation's Lemma 2.27** (`UGF.normal_form`; `UGF/NormalForm/Translation.lean`, `Shape.lean`), with the step on p. 55 that gives every polyadic chase constraint a body.
  - The procedure's nondeterminism is a run `g`: a guess of truth values for the existential subsentences.
  - Every run outputs a UGF sentence in Scott normal form (Definition 2.25 and p. 55, slightly stricter: see `UGF/NormalForm/Defs.lean`) of size at most `75 (|φ|+1)²`.
  - Every model of `φ` expands to a model of the output of some admissible run.
  - For an admissible run, the reduct of any model of the output is a model of `φ`.
  - The output satisfies the *strong* variable conditions that 004 uses (`NF.Strong`): every guard has exactly the displayed variables, `x̄ ∩ ȳ = ∅`, and `Free κ = x̄`. The matrices are uniform because of `fv_eq_of_boolSub`: in a UGF formula, an existential Boolean constituent `θ` of the body of `∃z̄(α′ ∧ ψ′)` with `|Free θ| ≥ 2` has `Free θ = Free α′`.
  - Polynomial running time is not formalized (layer 2). The model property does not need it, only the output size.
- **The dissertation's proof is the one formalized.** When the replaced subformula `θ` has one free variable `x`, the proof of Lemma 2.27 (pp. 53–54) takes `κ = (x = x)`; for `|Free θ| ≥ 2` it proves `Free θ = Free α′` from uniformity, where `α′` is the enclosing guard. The formalization follows it (`kappa` in `Translation.lean`, `fv_eq_of_boolSub` in `Shape.lean`). Taking `κ = α′` also in the one-variable case would break the displayed form: in `∃xy(G(x,y) ∧ ¬∃z(H(x,z) ∧ P(z)))` it gives `κ = G(x,y)` but `Free γ = {x,z}`. 004's verification of universal requirements uses `S ⊆ T` (outer support inside inner support), which holds for this construction.
- **The construction** (`Template.lean`, `Offsets.lean`, `SmallModel.lean`, `Verify.lean`) is the manuscript's.
  - Finite centered witness templates: duplicate-free lists starting at the center, with the non-empty prefixes as supports.
  - Copies of templates placed by the offsets `d_i = 2(L+1)² i + i²` modulo `M = 2 d_L + 1`. Distinct copies meet in at most one point (`off_diff_inj`).
  - Relations are copied from the original model only on exact supports.
  - `exists_small_model_nf` verifies all three kinds of requirement.
  - No gap was found in 004. It needs the normal form with the strong variable conditions. The dissertation's Lemma 2.27 construction provides them, as proved here.

### 010 / Q4, layer 1 (`Games/Race.lean`, `Games/Stages.lean`, `SCL/Gadgets.lean`, `SCL/Determined/*.lean`, `SCL/Complement/*.lean`)
- **Main statement** (`Determined.determined_equivalent`, in `SCL/Complement/Main.lean`), with **no hypothesis** since 2026-12-18:
  - Let `φ` be an SCL sentence over a finite relational vocabulary (`[Fintype τ.Sym]`, variables `ℕ`).
  - Then there is an SCL sentence `θ` with the following properties on every finite non-empty structure (domains in `Type`): `θ` holds iff `φ` holds, and the Verifier or the Falsifier wins the evaluation game of `θ`.
  - This is the manuscript's Theorem `race:thm:determined`, with its hypotheses (finite relational vocabulary, finite non-empty structures).
  - It is `determined_equivalent_of` (`SCL/Determined/Main.lean`, the theorem from closure under negation) applied to `Complement.negClosedFin`.
- **Closure under negation, proved** (`Complement.negClosedFin`, `Complement.psi_correct`; `SCL/Complement/*.lean`). This is the manuscript's first step, "Complementing verifiability", and the dissertation's remark on p. 101.
  - Statement (`Determined.NegClosedFin`): for every SCL sentence `φ` there is an SCL sentence `ψ` such that, on every finite non-empty structure, `ψ` holds iff `φ` does not. Proved in every universe.
  - The witness is explicit: `psi φ = deltaC φ ∨ (two ∧ psiBig φ)`. `deltaC` decides one-element structures by their diagrams, and `two` says that there are two distinct elements.
  - The proof compares stages of the evaluation game of `φ` inside SCL. Let `W` be the Verifier's winning region and `S_o` its stages (`S_{o+1} = cpre S_o`, `Games/Stages.lean`). A *race formula* (`raceF`, `Race.lean`) plays the evaluation games from two positions, with assignments copied from two blocks of variables, as one race (`Games/Race.lean`). Who wins it compares the two stages (`race_wins_stage`, `holds_raceF_of_stage`, `falsifierWins_raceF_of_stage`).
  - `psiBig φ` (`Defs.lean`) says: either no atom position is won by the Verifier (`noAcc`, so `W` is empty), or for some control state `c` and some position `x` at `c`, (i) `x` wins the race against the initial position, and (ii) `closedF c` holds. Let `o` be the stage at which `x` enters `W` and `T = cpre S_o`. Then `closedF c` says that every position is in `T` (it does not lose the race against `x`) or is outside `cpre T` (`third`). So (ii) gives `cpre T ⊆ T` (`holds_third_iff`, `cpre_subset_of_closedF`).
  - Soundness (`not_holds_of_psiBig`, every structure with two distinct elements, finite or not): (ii) gives `W ⊆ T`, and (i) puts the initial position outside `T`.
  - Completeness (`holds_psiBig_of_not`, finite structures): take `x ∈ W` of maximal rank. Stages depend only on the control state and on the values of the variables of atoms (`stage_atomAgree`), so a finite structure has finitely many ranks (`exists_max_rank`). This is the only use of finiteness.
  - **Reorganization.** The manuscript gets this step from Theorem 4.21 (`SCL ≡ LFP¹`) and Immerman's closure of `LFP¹` under negation [31]. It also sketches its own construction: the winning region as a simultaneous least fixed point (or a control marker on large domains), translated back into SCL through a binding label, positive claim jumps and copied argument registers. Neither route is formalized. The stage comparison is done directly in SCL, which replaces the manuscript's route without verifying it.
- **Without closure under negation**:
  - `theta_correct` is the construction on one structure. Suppose `ψ` holds, under every assignment, exactly when `φ` does not, on a non-empty structure. Then `θ` is equivalent to `φ` there and determined. **Finiteness is not used.** It enters `determined_equivalent` only through `NegClosedFin`.
  - `theta_label_claim` is an instance on an undetermined input. `L C_L` is neither true nor false (`label_claim_undetermined`), and the claim-free `∀x₀ x₀ = x₀` complements it. The resulting `θ` is won by the Falsifier on every non-empty structure.
- **What is proved after "Complementing verifiability"**: everything.
  - The race of the two evaluation games, in both directions (`race_wins`, `Games/Race.lean`). A component that loops keeps taking its turns instead of being deactivated; no winner changes.
  - The sentence `θ` (`Construction.lean`): one label, a guarded dispatch over all joint control states, step gadgets, and jumps that set the control bits and claim the label. Its body below the label is label-free, and `θ` is a sentence.
  - The lift (`lift`, `Lift.lean`): whoever wins the race from a position wins the evaluation game of `θ` from the label, under every assignment that encodes that position. The proof is an induction over the race attractor.
  - The manuscript asserts the lift in one sentence ("Hence each winning race strategy lifts to a winning SCL strategy of the same player"). Here it is checked case by case for both players. Each gadget is transparent: the opponent can challenge a wrong disjunct of the dispatch, a wrong control bit or a wrong literal guess and win at once.
  - One-element structures (`Small.lean`): the first-order sentence `δ` is false on structures with two elements and decides one-element ones (`delta_sat_iff`, via `holds_transport_iff` to `Unit`).
- **Reorganization.** The manuscript stores the control state in a register `pc`, compared with `K` pairwise distinct markers. Structures with fewer than `K` elements are handled by diagrams.
  - Here the control state is one-hot in `K` bit registers, each holding one of two distinct elements `z ≠ o`. So only one-element structures are small.
  - The dissertation makes the same remark about its own translation (p. 101: two auxiliary variables suffice; "sufficiently large" means at least two elements). The theorem proved is the manuscript's.
  - The manuscript's own variant (`K` distinct markers, diagrams of all structures with fewer than `K` elements) was replaced, not verified.
- **Scope of "no gap".** No gap was found in the race and in its realization as one SCL sentence: the paragraphs "Interleaved reachability games", "Finite control" and "Realizing the joint control in SCL", and "Small domains" in the two-register form. The statement of "Complementing verifiability" is proved by another route (above). The manuscript's own argument for it was not checked.
- `negClosedFin_claimFree` checks the shape of `NegClosedFin`: on claim-free sentences `¬φ` is a witness.
- **Definitions in the statements.** The statements of `negClosedFin` and `determined_equivalent` use only the core definitions (`Logic/Vocab.lean`, `SCL/Basic.lean`, `Games/Reachability.lean`), `IsSentence` and `NegClosedFin`. The definitions in `SCL/Complement` (`AtomAgree`, `copyGuard`, `raceF`, `notAcc`, `third`, `closedF`, `noAcc`, `psiBig`, `deltaC`, `psi`) only build the witness `ψ`. An error in them could only make the proof fail; it cannot change what the theorems state.

### 003 / Q2, layer 1 (`PML/*.lean`)
- **Main statement** (`PML.q2_decision`, in `PML/Main.lean`). Let `φ` be a formula of `PML(p,s,¬)` (`Fml.EFree`: no `⟨E⟩`).
  - Then `red φ`, a formula of `PML(p,s)+⟨E⟩`, has length at most `6 (|φ|+1)^4`.
  - `φ` is satisfiable iff type elimination succeeds on `red φ`: some global choice `g` passes the final checks on the types that survive deletion.
  - Counting (`q2_counts`, `Elim.card_tuples_le`): at most `2^(6(|φ|+1)^4)` global choices and candidate types, hence deletion rounds. Each witness search ranges over at most `2^(|red φ|²)` tuples.
  - This is the layer-1 content of the manuscript's answer ("ExpTime-complete"): Theorem `mod:th:sign` composed with Theorem `mod:th:pos`. The proof cites no published result.
- **`mod:th:pos`** (`PML/Elim.lean`):
  - `Elim.sat_iff_passes`: a complement-free formula is satisfiable iff, for some global choice, a family of types supports itself and passes the final checks.
  - `Elim.passes_iff`: deletion finds such a family after at most `|candidates|` rounds.
  - Also `Elim.sat_iff_elim` (the two together), `Elim.small_model` (at most `2^|φ|` worlds) and the counting lemmas.
  - Types are sets of *occurrences* (paths in `φ`), with atom consistency as a type condition.
  - Witness tuples carry the arguments at their native positions through the permutation of the operator word (`Fml.sat_dia`, `mem_termSem`, `PML/Normal.lean`).
  - The search bound is `2^(n·n)`, slightly better than the manuscript's `2^(n(n+1))`, because `r ≤ n` (`nargs_add_two_le_size`).
  - **Reorganization.** The manuscript's types assign truth values to the *subformulas* of the input (line 67). Here a type is a set of *occurrences* (paths in `φ`).
    - One extra condition restores what identifying equal subformulas gives for free: all occurrences of one proposition symbol get one value (`IsType.prop`).
    - Distinct occurrences of other equal subformulas may get distinct values here. The truth lemma (`canon_truth`) holds occurrence by occurrence.
    - The manuscript's subformula-based variant was replaced, not verified. Otherwise the elimination argument is the manuscript's.
  - **Not vacuous.** The right-hand side of `sat_iff_elim` and `q2_decision` is built from `occ`, `cand`, `survivors` and `Final`, and through them `IsType`, `Supported` and `Allowed`. These quantify only over occurrences of the formula and over tuples of sets of occurrences, never over models. So the iff reduces satisfiability to a finite check.
- **`mod:th:sign`** (`PML/Sign.lean`, `red_spec`): `red φ` is complement-free, has length at most `6 (|φ|+1)^4`, and is satisfiable iff `φ` is.
  - The manuscript says "polynomial" and counts at most `n²` pairs.
  - The construction is the manuscript's: independent symbols `R₊ = (R, true)` and `R₋ = (R, false)` (`tr`); tests `L_{δ,i}` in native order (`Dia.test`); condition (1) for every opposite-sign pair (`pairCond`, `pairs`); in the converse, two copies `W × Bool` with the parity of the copy bits (`dbl`).
  - The converse's steps are separate lemmas: (a) membership in `R_b` permits `b` (`permitted_of_mem`); (b) by (1) some sign is permitted (`permitted_some`); (c) the assigned sign is permitted (`sgn_permitted`); (d) every permitted sign lifts, with any copy of the source in any coordinate (`exists_lift`). The truth lemma is `dbl_truth`.
  - In (d) a second coordinate's bit is flipped to fix the parity. This works when projected coordinates coincide because the copy bits of distinct coordinates are independent, as the manuscript says.
- **Scope of "no gap".** No gap was found in `mod:th:pos` in its occurrence-based form (above), nor in `mod:th:sign` as written.
- **By-product**, not a claim of the manuscript (`q2_small_model`): a satisfiable formula of `PML(p,s,¬)` has a model with at most `2^(6(|φ|+1)^4 + 1)` worlds.
- **Definitions** (`PML/Syntax.lean`).
  - There is one formula type, with fragment predicates `CompFree` (`PML(p,s)+⟨E⟩`) and `EFree` (`PML(p,s,¬)`).
  - Relation terms are operator words over `p`, `s`, `¬`. A symbol `R` has arity `nargs R + 2 ≥ 2` by construction.
  - Reading of p. 66: the diamond clause indexes its arguments `1 ≤ ℓ ≤ k` against the tuple `(w, w₀, …, w_{k-1})`, an index slip. The formalization evaluates the `ℓ`-th argument at the `ℓ`-th successor, as the manuscript does.
- **Sanity checks** (`PML/Sanity.lean`):
  - the clauses for `p` and `s` in the set-builder form of p. 63;
  - Lemma 3.1: `¬¬ℛ = ℛ`, `p¬ℛ = ¬pℛ` and `s¬ℛ = ¬sℛ`;
  - for arity at least three, `⟨sℛ⟩` swaps the last two arguments;
  - for a binary relation, `⟨R⟩` is the Kripke diamond and `⟨sR⟩` its converse.
- **Not formalized (layer 2):** that the counts give an ExpTime algorithm (a machine model); that `red` runs in polynomial time; and the lower bounds, which the manuscript cites. These are ExpTime-hardness of `ML+⟨E⟩` ([arXiv] Proposition 2, for `mod:th:pos`) and of `PML(¬)` ([arXiv] Theorem 4, for Q2). They are not used in layer 1, so they are not carried as hypotheses.
- The other results of the manuscript are in `OpenProblems/PBML` (section 003 of the rest of the collection, below).

### 005 / §1.1.2, layer 1 (`UGF1/*.lean`)
- **The question** (dissertation p. 19): "Our existence proofs for interpolants are non-constructive. They therefore leave open the computational complexity of constructing such interpolants, as well as the development of decision procedures for the corresponding interpolation problems."
- **Main statement** (`UGF.cip`, in `UGF1/Main.lean`): Theorem `int:thm:cip`. Let `φ`, `ψ` be UGF₁ sentences (`Fml.IsUGF1`, variables `ℕ`, relation symbols of positive arity).
  - `interp φ ψ` returns `some θ` exactly when `φ ⊨ ψ` (`Entails.{u}`, every universe).
  - Every returned `θ` is a UGF₁ sentence with `sig θ ⊆ sig φ ∩ sig ψ`, and `φ ⊨ θ ⊨ ψ`.
  - `interp` and the interpolant `interpF` are explicit definitions: equation `int:eq:final`, a disjunction over the runs of `φ` of conjunctions over the runs of `¬ψ` of the separators of Proposition `int:prop:separator`.
  - The proof cites no published result.
- **The decision test** (`UGF.entails_iff`): `φ ⊨ ψ` iff no pair of runs passes the test of Lemma `int:lem:fixed`.
  - **Not vacuous.** The test quantifies over finitely many runs (`runs` is a `Finset`) and 1-types (subsets of a finite vocabulary), and over tables on at most `w` positions (`Setup.leftDef_iff_bounded`, via `Setup.Wit.card_le`). It also quantifies over assignments into such tables. It never quantifies over models.
  - Running time is not formalized (layer 2).
- **Lemmas proved**, with 005's numbering:
  - locality: `sat_local`;
  - live: `Setup.live_of_guard` (first assertion) and `Setup.adm_of_diag` (second assertion);
  - normal form (i), (ii) for the finite family of runs: `exists_run`, `sound_of_run`; one variable in `x̄`: `nfOf_single`;
  - fixed: `Setup.passes_of_joint` (⇒) and `Setup.joint_of_passes` (⇐), together `Setup.joint_iff_passes`;
  - round: `Setup.round_i`, `round_ii`, `round_iii_R`, `round_iii_L`;
  - visibility: `Setup.visibility`;
  - pairsep: `Setup.sepAt_ok`, by induction over the rounds;
  - Proposition separator: `Setup.propSep_ok`.
- **Representation choices** (each documented in its file header):
  - *Normal form* (`NF.lean`): the dissertation's form as proved for 004 (`nfOf`), not 005's Lemma `int:lem:nf` verbatim. A closed block guessed true is named by a unary `λ_θ`, where 005 adds `∃x η′(x)`. Both have 005's shape, and the elimination uses only the shape and conditions (i), (ii). A run is a guess on the closed subformulas.
  - *Joint vocabulary* (`Elim.lean`): 005 makes the fresh predicates of the two sides disjoint. Here both sides live in `extV τ ℕ`, so a joint model is a *pair* of structures on one domain agreeing on the common symbols, and a compatible table is a pair of tables.
  - *The set `𝒯`* (`Sep.lean`): equation `int:eq:delta` is read with `𝒯` restricted to tables whose 1-types all lie in `Π_L`. `D^i_{π_j}` is only meaningful there, and 005 applies `𝒯` only to tables realized in left models, which have admissible 1-types.
  - *Variables*: separators are written in a pool of `w` variables, with `w` the largest guard of a chase constraint. In `Θ_T(v)` the positions use `v, v+1, …` counted cyclically (`pv`).
  - *Choices*: when a pair is deleted because of a left chase constraint, one failing constraint is chosen. A right failure is handled by exchanging the sides and negating, as 005 says. The guard of `Θ_T` is chosen from the common full-support part of `T` alone (`cfs`), and `leftSep` lists each distinct `Θ_T` once. These are the choices Theorem `int:thm:common` asks for.
- **Scope of "no gap".** No gap was found in §§2–3 of 005 (the type elimination, the separators, Theorem `int:thm:cip`), up to the reading of `𝒯` above.
- **Size and rank** (`UGF1/Size.lean`, `Bounds.lean`, `Upper.lean`):
  - Theorem `int:thm:ordinaryupper`, size part: `UGF.ordinaryupper`. If `interp φ ψ = some θ` then `|θ| ≤ 2 ^ 2 ^ (35 (n + 4)²)`, where `n = |φ| + |ψ|`.
  - Corollary `int:cor:rank`: `UGF.rank`. The same `θ` has `qr θ ≤ 2 ^ (33 (n + 4)²)`.
  - `UGF.ordinaryupper_interpolant` combines both with `cip`: if `φ ⊨ ψ`, there is an interpolant meeting both bounds, namely the one `interp` returns.
  - The bounds hold for every pair of formulas. Only the existence of the interpolant needs the UGF₁ hypotheses of `cip`.
  - Size is `Fml.size`, the number of symbols of the syntax tree: an atom costs its arity plus one, a block `∃ȳ` costs `|ȳ| + 1`. Quantifier rank counts every variable of a block (`Fml.qr`), as 005 does.
  - Proof: `Setup.size_sepAt_le` is the size recurrence over the rounds, with an explicit polynomial step `FB`. `Setup.qr_sepAt_le` adds at most `aS + 1` per round. `Setup.card_image_theta_le` bounds the number of distinct `Θ_T` by the number of keys (positions, common full-support atoms, 1-types), via `Setup.theta_eq_thetaK`. `Upper.lean` closes the recurrences for `setupOf`.
- **DAG-size** (`UGF1/Dag.lean`). `Fml.dag θ` is the size of the smallest DAG for `θ`: one node per distinct subformula, plus the sizes of the node labels, with quantifier lists and argument lists charged their length (005 §2).
  - Theorem `int:thm:common`: `UGF.common`. If every relation symbol occurring in both `φ` and `ψ` has arity at most `r`, the interpolant returned by `interp` has DAG-size at most `2 ^ (160 (r + 1)^(r + 1) (n + 4)²)`, where `n = |φ| + |ψ|`. No bound on the other arities is needed.
  - Theorem `int:thm:bounded`, size part: `UGF.bounded`. The same bound holds when every relation symbol of `φ` and `ψ` has arity at most `r`.
  - `UGF.common_interpolant` combines `common` with `cip`: if `φ ⊨ ψ`, the procedure returns a UGF₁ interpolant within that bound.
- **Lower bounds** (`UGF1/Trace.lean`, `UGF1/Lower.lean`; proved 2026-12-21, no cited results):
  - Theorem `int:thm:lower`: `UGF.lower`. For every `m`, `phiL m` and `psiL m` are UGF₁ sentences in the variables `{0, 1}` (so in GF²). They have `|φ_m| + |ψ_m| ≤ 300 m + 400`, common vocabulary exactly `σ₀ = {R, S, P, Q}` (two binary, two unary), and `φ_m ⊨ ψ_m`. Every interpolant `θ` satisfies `2^(2^m − 1) ≤ |θ|³`, `2^m − 1 < 3 |θ|_dag` and `2^m − 1 ≤ 2 qr(θ)`: the manuscript's `2^(2^Ω(m))`, `2^Ω(m)`, `2^Ω(m)`, with explicit constants. Here an interpolant is a sentence over the common vocabulary with `φ_m ⊨ θ ⊨ ψ_m`.
  - **Stronger than stated.** 005 states the bounds for interpolants in UGF₁ (and the Trace lemma for UGF₁ sentences). Here they hold for every GF interpolant (`θ.IsGF`). The Trace lemma uses only that `θ` is guarded and that `σ₀` is binary, so a non-vacuous block has at most one free variable anyway.
  - `UGF.lower_interp`: the interpolant returned by `interp` for `φ_m ⊨ ψ_m` exists and meets the bounds.
  - Lemma `int:lem:trace`: `UGF.trace_lemma`. For a GF sentence over `σ₀` of size `s`, the structures `A_w`, `B_w` disagree for at most `s³` words, and if they disagree for some `w` then `ℓ ≤ 2 qr`. The proof is 005's four steps: traces as partial bijections, a minimal distinguishing block, the matching of initial elements, and the count `w = q(p⁻¹(ε))`.
  - Equation `int:eq:sepw`: `UGF.dist_of_interpolant`, via the expansions `sat_expA` and `sat_expB`, with counters given by depth. `M` marks the first tree; `M′` marks the path to `w` in the second.
  - The DAG bound uses `size_lt_two_pow_dagS`: a DAG of size `s` unfolds to size below `2^s`.
  - **Definitions in the statement**: `phiL`, `psiL` and their parts (`ctrAx`, `zeroF`, `incF`, …), the vocabulary `τL` and `σ0`, and the structures `IA`, `IB` (`treeI`), which are 005's `A_w`, `B_w`. The statement of `lower` uses only `phiL`, `psiL`, `σ0` and the definitions of the 005 core (`size`, `dag`, `qr`, `IsGF`, `IsUGF1`, `Entails`).
- **The remaining results** (Corollary `int:cor:width`, Theorem `int:thm:reduction`, Corollary `int:cor:conditional`, Lemma `int:lem:tableau`, Theorem `int:thm:reverse`, Corollary `int:cor:lowerconditional`) are proved in the second library, in `OpenProblems/UGF1/`. They were left out on 2026-12-21 and brought back in scope on 2026-12-22. See section 005 under [Beyond Q1–Q5](#beyond-q1q5-the-rest-of-the-collection-openproblems).
- **Out of scope (layer 2):** all running-time claims, including the time bound of Lemma `int:lem:nf`.

### Theorem 4.21: `SCL ≡ LFP₁`, part of the proof for Q5 (`LFP1/*.lean`, `PF/*.lean`)
- **Main statement** (`scl_equiv_lfp1`, in `LFP1/FromSCL.lean`): `SCLEquivLFP1 τ` holds for every vocabulary `τ` with finitely many relation symbols (`[Fintype τ.Sym]`), in every universe. This is the dissertation's Theorem 4.21 ("SCL ≡ LFP₁. Furthermore, there are polynomial translations in both direction"), with the polynomials explicit:
  - `scl_le_lfp1`: every SCL formula `φ` has an equivalent well-formed `LFP₁` formula of length at most `c_τ (|φ|+1)²`, where `c_τ = 40 + 2^|τ| (4 + |τ| (Σ_R ar(R) + 3))` depends only on `τ` (`deltaBound τ + 26`).
  - `lfp1_le_scl`: every well-formed `LFP₁` formula `ψ` has an equivalent SCL formula of length at most `24 (|ψ|+1)`. This direction holds for every vocabulary.
  - *Equivalent* means the same truth value in every structure under every assignment, so the theorem covers formulas, not only sentences. Length is `len`, the symbol count: an atom costs its arity plus one, and `[LFP_{X,x̄} φ](ū)` costs `|φ| + 2|x̄| + 1`.
  - "Polynomial" is read for each fixed finite vocabulary: `c_τ` is exponential in the number of symbols of `τ`, through the sentence `Θ` for one-element structures (below).
  - The proof cites no published result.
- **Definitions** (`LFP1/Defs.lean`):
  - `Vocab.ext` is `τ ∪ {X}`.
  - `LFP1` is first-order formulas and atoms `[LFP_{X,x̄} φ](ū)`, closed under `∧ ∨ ∃ ∀`. The body `φ` may have parameters.
  - `WF`: first-order parts have no claims and no labels, `x̄` is duplicate-free, and the body is positive in `X` (`XPol`).
  - `Sat`: `[LFP_{X,x̄} φ](ū)` holds iff `s(ū)` lies in every relation closed under the operator of `φ`. `lfp_isLeast` checks that this is the least fixed point.
  - `len` and `SCLEquivLFP1`.
- **`LFP₁ → SCL`** (`LFP1/ToSCL.lean`, `PF/Defs.lean`, `PF/Compile.lean`). This is the dissertation's translation `[x̄ := ū] L φ*`, where every `X(ȳ)` becomes `[x̄ := ȳ] C_L`.
  - It is proved for positive formulas with nested fixed points (`PF.Fml`, which 012 also needs): `holds_toSCL`, with length at most `12 |φ|` (`len_toSCL`).
  - The dissertation's "no variable is re-quantified" is built in, by renaming bound variables apart.
  - `LFP₁` formulas enter through the negation normal form of their first-order parts (`toPF`, at most twice the length).
- **`SCL → LFP₁`** (`LFP1/FromSCL.lean`). This is the dissertation's polynomial version (p. 101: "it suffices to use two auxiliary variables", and "sufficiently large" means at least two elements).
  - A position of the evaluation game is a path, an assignment and a polarity. It is coded by a one-hot tag over the nodes `(path, polarity)` of `φ`, followed by the values of the variables of `φ` (`enc`). The tag has `o` at the position's node and `z` elsewhere, where `z ≠ o` are two existentially quantified variables.
  - The body of the single fixed point is the disjunction, over nodes, of `t_node = o ∧ step(node)`.
  - `step` says that the position is a controllable predecessor of the fixed point (`sat_step`). It is checked case by case on the occurrence: atoms, `¬`, `∧`, `∨`, `∃`, `∀`, claims (a jump to the label) and labels.
  - The least fixed point contains exactly the codes of the Verifier's winning positions (`mem_attr_iff_lfpRel`). Tuples that code no position are handled by quantifying over all positions with a given code.
  - One-element structures are decided by the first-order sentence `δ` of 010 (`SCL/Determined/Small.lean`). It is the disjunction of the diagrams of the one-element models of `φ` over the whole vocabulary: at most `2^|τ|` disjuncts. This is the dissertation's `Θ`, and the only use of the finiteness of `τ`.
  - Length (`len_tr`): `δ` has length bounded by a constant of `τ` (`len_delta_le`). There are at most `2|φ|` nodes and `|φ|` registers, and each disjunct of the body has length `O(|φ|)`.
  - **Reorganization.** The dissertation first gives a translation with one variable for each subformula and each polarity, and then indicates the polynomial version with two auxiliary variables without details. Only the polynomial version is formalized. The tag is one-hot over the nodes, as in 010, and nodes are occurrences (paths), not subformulas.

### 012 / Q5, layer 1, Part I (`SCL/Bounded/*.lean`): proved (2026-12-21), no cited results
- **Statement** (`Part1`, in `SCL/Bounded/Defs.lean`). Some ordinal `δ` is at once:
  - the least `α` with `αSCL ≰ SCL`;
  - the least `α` such that "well-order of type `< α`" (`B_α`) is not SCL-definable on non-empty well-orders (`δ_SCL`);
  - the least `α` such that `B_α` is not `∀SO`-definable there (`δ_USO`).

  Moreover `ω < δ < ω₁` and `δ` is a limit.
- **Proved, with no hypothesis** (`part1`, `SCL/Bounded/Part1.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`). `part1_of` (`SCL/Bounded/Main.lean`) proves `Part1` from nine statements, given as named `Prop`s. They are lemmas of the manuscript, plus the containment `SCL ≤ ∀SO` of the dissertation (Corollary 4.20). None is a cited result, and all nine are proved.
  - Proved (2026-12-21):
    - `CountableFormulas` (`countableFormulas`, `SCL/Bounded/Count.lean`): an injection into a countable shadow type.
    - `SegmentTest` (`segmentTest`, `SCL/Bounded/Cuts.lean`): relativization to initial segments, an instance of Lemma `ord:interpret`.
    - `SuccCut` and `FiniteCuts` (`succCut`, `finiteCuts`, `SCL/Bounded/Cuts.lean`), from "Reduction to ordinal cuts".
    - `CutBackward` (`cutBackward`, `SCL/Bounded/Chi.lean`), the second half of Lemma `ord:cut`. On a well-order of type `β`, the root of the descending-chain sentence `χ` is in stage `6·β + 1`, and it is not in any stage `≤ β` (the manuscript's `β ≤ r_χ(β) ≤ k·β + d`, with `k = 6`, `d = 1`, stages counted from 1). For a limit `l`, `β < l` gives `6·β + 1 < l`.
    - `CutForward` (`cutForward`, `SCL/Bounded/Forward.lean`), the first half of Lemma `ord:cut`: if `B_α` is SCL-definable then `αSCL ≤ SCL`. The proof is the manuscript's.
      - **Rank comparison** (Lemma `ord:compare` inside one game; `Games/Compare.lean`). `S(u,v)` means "`u` is winning, and `v` is not winning or has larger rank". `S` is the least fixed point of `S(u,v) ↔ W(u) ∧ v ∈ cpre_F {v' | u ∈ cpre_V {u' | S(u',v')}}` (`Arena.slt_pre`, `Arena.slt_least`). `L(u,v) ↔ u ∈ cpre_V {u' | S(u',v)}` (`Arena.sle_iff_cpre`).
      - **As formulas** (`SCL/Bounded/Compare.lean`). `W`, `S` and `L` are positive formulas with nested fixed points on codes of positions (`sat_wF`, `sat_sF`, `sat_lF`). They are built from the body of Theorem 4.21. Each relation atom of the body is replaced by the formula for the set (`cpre_V`), or the atom's complement is replaced at the negated body (`cpre_F`). Codes of positions are recognized by `vdP`/`vdN` (`sat_vdP_iff`).
      - **The interpretation** (`fwdT`, `fwdValid`). The domain is `D(u) = S(u, v₀)` and its complement is "not a code, or `L(v₀, u)`". Equality is `L(u,v) ∧ L(v,u)`, and the order is `S`. These are exactly the manuscript's choices. The projection sends a code to the rank of its position in `r(v₀)`. It is onto because every rank below `r(v₀)` is realized (`Arena.exists_rk_eq`). Positions with the same code have the same rank.
      - **The formula** (`mainF`) is `∃z∃o (z ≠ o ∧ W(v₀) ∧ (∀ū ¬D(ū) ∨ θ^I))`, with `z`, `o` the tag values of Theorem 4.21. The disjunct `∀ū ¬D(ū)` is the manuscript's "handle rank zero directly". One-element structures are decided by `deltaLT α φ`, which lists the one-element structures where `φ` holds with rank `< α`, as `δ` does in 010. The case `α = 0` is `⊥`.
      - **Size.** The manuscript states no size bound for this translation, and none is proved here. Informally the length is polynomial in `|φ|` for fixed `τ` and `θ`: three nested levels, each putting a formula of polynomial length at the `O(|φ|)` relation atoms of the body. The sentence `deltaLT` is a constant of `τ`.
      - The auxiliary definitions (`Arena.rk`, `SLt`, `SLe`, the templates, `domF`) occur only inside proofs. The statement uses only `CutDefSCL`, `BoundedLE` and `HoldsLT`.
    - `SCLtoUSO` (`sclToUSO`, `SCL/Bounded/USO.lean`): `SCL ≤ ∀SO`, over every finite vocabulary (`ToUSO.sat_usoOf`). This is Corollary 4.20 of the dissertation (p. 99), that is, Theorem 4.17 (p. 97) without its bound on the number of variables.
      - The formula is `∀X (δ ∨ (∃z∃o z ≠ o ∧ ∀z∀o (z = o ∨ ¬∀x̄ (¬body(X, x̄) ∨ X x̄) ∨ X ū)))`. Here `body`, `x̄` and `ū` come from the Theorem 4.21 translation, and `δ` decides one-element structures. "`ū` is in every relation closed under the body" is the least fixed point.
      - The tag values `z`, `o` are quantified universally inside `∀X`: any two distinct elements give the same fixed point (`ToLFP1.sat_lfp_holds`).
      - **Reorganization.** The dissertation proves Theorem 4.17 by a first-order axiomatization of the game (Lemma 4.16). The proof here takes the route the dissertation mentions after Corollary 4.20: Theorem 4.21, and least fixed points in `∀SO`. That route does not keep the number of variables, so the `k`-variable form of Theorem 4.17 is not formalized. Part I does not need it.
      - Size: no bound proved. Informally the formula is linear in the length of the Theorem 4.21 translation, which is polynomial (`len_tr`).
    - `CutArith` (`cutArith`, `SCL/Bounded/Arith.lean`), Lemma `ord:arithmetic`. The proofs are the manuscript's.
      - **Addition** (`cutDef_add`). For `b > 0`, `ξ < a + b` iff `ξ ≤ a`, or some `x` has at most `a` predecessors and the order from `x` on has type `< b`. `B_{a+1}` (from `SuccCut`) is tested below `x`; a minimal `x` passes directly. `B_b` is tested on the tail from `x`. The ordinal facts are `ξ = typein x + type(tail)` (`type_eq_typein_add`), `i + j ≤ a + j < a + b`, and left cancellation.
      - **Multiplication** (`cutDef_mul`). For `a, b > 0`, `ξ < a·b` iff `ξ < a`, or `ξ < b`, or some initial segments `I`, `J` (the whole order included) have `type I ≤ a`, `type J ≤ b` and `ξ < type I · type J`. The segment `I` is `{u | u < x ∨ x = x'}`, which is the whole order when `x = x'`. The product `I × J`, lexicographic with `J` major, is a two-dimensional interpretation (`prodT`, `prodValid`). Its type is `type I · type J` (Mathlib's `Ordinal.type_prod_lex`).
      - **Comparison of order types** (`SCL/Bounded/OrdCmp.lean`). For two interpreted well-orders, "`x̄` and `ȳ` have the same rank" is the least fixed point of `x ≅ y ⟺ (∀x' < x ∃y' < y x' ≅ y') ∧ (∀y' < y ∃x' < x x' ≅ y')` (`lfpF_iso`). From it, `<` and `≤` of the order types, in both directions, are positive formulas (`sat_ltF`, `sat_leF`, `sat_gtF`, `sat_geF`).
    - `CodingSim` (`codingSim`, `SCL/Bounded/Sim.lean`), Lemmas `ord:coding` and `ord:uso`. It gives a property `C` of order types with four facts: its complement is SCL-definable, it implies infinity, it holds at every `δ > ω` closed under `+` and `·`, and on countably infinite well-orders satisfying it every `∀SO` formula has an SCL equivalent.
      - **Pairing** (`SCL/Bounded/Pairing.lean`). Pairs are ordered by their larger coordinate, then lexicographically (`ml`), which is first order (`ml_iff`). `C` is `Codes ξ`: `ξ` is a limit, and the pairs from a well-order of type `ξ` have `ml`-type `≤ ξ`. The code `pr x y` is the element whose rank is one more than the `ml`-rank of `(x, y)`. It is injective and never the least element, and its graph is a positive formula (`PrF`, `sat_PrF`, by the comparison of `OrdCmp.lean`).
      - **The first three facts.** (a) `¬C` is "a greatest element, or `type < type ml`" (`sat_notCodesF`). (b) A limit is `≥ ω`. (c) If `δ > ω` is closed under `+` and `·`, a pair whose larger coordinate lies below `M'` has `ml`-rank below `typein(M')³`, by an embedding into a lexicographic product of three copies of the segment below `M'` (`codes_of_closed`).
      - **The lazy game** (`SCL/Bounded/Lazy.lean`). A round evaluates `θ` from the initial assignment. The Falsifier's choices are recorded in a history under keys made of the node and the values of the quantified variables, and a choice that contradicts a recorded one loses. A false first-order literal restarts the game with the current history. A literal `Xᵢ(ȳ)` wins if the history records the value that makes it true; otherwise the opposite value is recorded and the game restarts. `lazy_iff`: on a countable domain, the Verifier wins from the empty history (least fixed point) iff `θ` holds under every interpretation of `X̄`. If `θ` fails under `P`, the Falsifier plays `P` and a positional falsifying strategy (`round_fal`). If `θ` always holds and the Verifier does not win, the Falsifier survives a round for each of the Verifier's finite choice sequences (`round_trap`). Its records define a `P` and a strategy, and the Verifier's winning play against them (`win`) gives a contradiction.
      - **The simulation** (`SCL/Bounded/Sim.lean`). Lists are coded by `pr`, starting from the least element; records and histories are lists. Positive formulas say "`c` codes these values", "the history is extended by a record" and "the history records another value under this key", the last a fixed point along the list (`sat_listF`, `sat_consF`, `sat_confF`). `roundF` translates a round node by node, and a restart is the relation variable of the outer fixed point at the new history (`sat_roundF`). In a fixed point the other variables keep their outer values, so every restart begins from the initial assignment, as in the game (`lfp_transfer`). `simF`: for some `z ≠ o`, the code of the empty history is in the least fixed point (`sat_simF`).
      - **Reorganizations.** The manuscript's `C` asserts infinitude and the existence of codes for all pairs. Here `C` says that `ξ` is a limit and `ml` has type at most `ξ`. This makes the code of `(x, y)` one more than its rank and its graph positive. The manuscript Skolemizes `∃X̄ ¬θ`, and the Falsifier supplies truth values and Skolem function values. Here its first-order choices are recorded under keys instead, which makes its strategy positional and replaces the Skolem functions. As in the manuscript, the Verifier loses an infinite play.
      - **Size.** Not formalized. By inspection `simF` has length `O(|Ψ|²)`: one visit per node of `θ`, with keys of length `O(|Ψ|)`. `toSCL` is linear (`len_toSCL`), so the SCL formula is polynomial.
      - `Codes`, `ml`, `pr`, the codes and the game occur only inside proofs. The statement uses only `CodingSim`, `ordVocab`, `ordInterp` and `USO`.
- **Lemma `ord:interpret`** (`SCL/Bounded/Interp.lean`, `Tmpl.sat_interp`), proved for interpretations of `{<}` in any vocabulary.
  - It is `k`-dimensional, with parameters. Domain, equality and order are given by positive templates for both polarities.
  - Relation variables are interpreted by pullbacks. The fixed-point case is two pre-fixed-point arguments.
  - Formulas pass through positive formulas (Theorem 4.21) in both directions.
  - Because the projection `π` is a function, the interpreted relations need no invariance hypothesis.
- **Reorganizations, Part I:**
  - `B_ω` is defined by the first-order sentence "a greatest element, and an immediate predecessor for every element that has a predecessor" (`omegaF`). The manuscript uses the abstract reachability test instead. Any definition of `B_ω` serves.
  - `B_1 = ⊥` on non-empty orders: `SuccCut` at `α = 0` is a separate case.
  - Lemma `ord:compare` is formalized only for two positions of the same game, which is all `ord:cut` uses. `L` is eliminated, so `S` is a single least fixed point with `W` nested inside, and the simultaneous system is not needed. The two-arena form compares interpreted well-orders in `ord:arithmetic` and `ord:coding`. It is replaced there by the back-and-forth fixed point of `SCL/Bounded/OrdCmp.lean`, which compares ranks directly.
  - In `ord:cut` the quotient by equal rank becomes the projection to ranks (`Tmpl.Valid` takes a function `π`).
- **The assembly** (proved, no hypotheses beyond the nine):
  - `δ` is the least `α` with `B_α` not SCL-definable. It exists and is countable because there are countably many formulas but uncountably many countable cuts (`exists_not_cutDef`).
  - `FiniteCuts` and `SuccCut` make `δ` a limit `> ω`.
  - `CutArith` closes it under `+` and `·`, using ordinal subtraction and division.
  - `CutForward` and `CutBackward` make it the least `α` with `αSCL ≰ SCL`.
  - `SCLtoUSO` gives `δ_SCL ≤ δ_USO`.
  - `δ_USO ≤ δ_SCL` is the first half of Lemma `ord:reflectlower`, without the constructible hierarchy. "Every proper initial segment, and the whole order, satisfies `¬C ∨ G_Ψ`" would define `B_δ` in SCL.
- **Definitions** (`SCL/Bounded/Defs.lean`):
  - `HoldsLT α` is `⊨_α`: the root has rank `< α` (`Arena.RankLT`).
  - `BoundedLE α` is `αSCL ≤ SCL`, over every finite vocabulary, in all structures under all assignments.
  - `ordVocab` and `ordInterp`.
  - `CutDefSCL` and `CutDefUSO`: definability of `B_α` on non-empty well-orders, under every assignment.
  - `USO`: `∀X̄ θ` with `θ` first-order over `τ ∪ X̄` (`Vocab.extN`), full semantics.
  - `Part1`.
- Formulas are combined through positive formulas (`sclAnd` and `sclOr`), using the two translations of Theorem 4.21.

## Beyond Q1–Q5: the rest of the collection (`OpenProblems/`)

**Scope decision (author, 2026-12-22).** The formalization extends to the other problems of the collection, except the four MFCS 2022 problems (006–009), which are left for later. That is 001, 002, 003 beyond Q2, the remaining items of 005, 013, 014 and 015. The mathematical content is formalized; complexity classes and running times are not. A hardness result becomes its reduction: the map, its correctness and an explicit polynomial bound on its size. A membership result becomes a bound on the size of witnesses. The hardness of the *source* problems of the reductions is well known and is not stated, not even as a hypothesis. Plan: `notes/collection-plan.md`.

The code is a second library, `OpenProblems` (namespace `OpenProblems`). Terms of general relation algebra and their semantics are in `GRA/Basic.lean`, with the manuscripts' conventions for degenerate arities. It builds with no `sorry`. `CheckOpenProblems.lean` (`lake env lean CheckOpenProblems.lean`) prints the axioms of its main theorems: only `propext`, `Classical.choice` and `Quot.sound`. No theorem takes a cited result as a hypothesis.

Formalized so far: the mathematical content of 001, 002, 013, 014 and 015, the remaining results of 005, and the results of 003 beyond Q2.

### 001: GRA(s, E, ¬, C, ∩, ∃) (`Alg/Basic.lean`, `AlgFinite/*.lean`, `AlgUpper/*.lean`, `AlgLower/*.lean`)

`Alg/Basic.lean` defines the fragment (`algOps`) and the manuscript's abbreviations `∪`, `∀ᵏ`, `⊤`, `⊥` and equations `T = S` (`eqn`).

- **Lemma `alg:lem:bijections`** (`AlgFinite.bijections`; `bijections_finite` with `Nat.card`). For binary terms `R`, `S`: every row `{v₂ | R(a, v₂)}` has the same cardinality as `{v₂ | S(a, v₂)}` iff the structure has an expansion by a ternary `B` and quaternary `B⁺`, `(sB)⁺` that satisfies the sentence of the proof (`bijSent`). Proved for structures of every cardinality. The sentence contains the defining equations `∃T⁺ = T = ∀T⁺` of the two lifts, which the proof calls "defining lifts".
- **Theorem `alg:thm:main`: the reduction for finite satisfiability** (`AlgFinite.red_correct`, `red_finSat`, `red_uses`, `voc_arity_le`, `red_size`). The proof starts from sentences built from clauses `∀v₁v₂ α`, `∀v₁∃v₂ β` and `∀v₁(U(v₁) → ∃^{=50%}v₂ γ)` (`Sent`). They translate into sentences of `GRA(s, E, ¬, C, ∩, ∃)` whose predicates have arity at most four, of size at most `100|φ| + 9`. A finite structure satisfies the source sentence iff it has an expansion, on the same domain, that satisfies the translation. So finite satisfiability is preserved in both directions.
  - Not stated: the undecidability of the source fragment (from Hilbert's tenth problem, by the reduction in the proof of Theorem 6 of Bednarczyk, Orłowska, Pacanowska and Tan, FSTTCS 2021), and Σ⁰₁-membership and completeness.
- **Upper bound of Theorem `alg:thm:exact`, as a certificate bound** (`AlgUpper.sat_iff_cert`, `sound`, `complete`, in `AlgUpper/Main.lean`). A term `T` of the fragment is satisfiable iff it has a valid certificate of size at most `B(n) = 2^2^2^2^(64(n + 1)²)`, where `n = T.size` is the number of nodes of `T`. Arities are not counted, so the bound holds whatever the arities, also when they are written in binary.
  - **Certificates** (`Cert`, `Node`, in `AlgUpper/Defs.lean`; Subsection `alg:quant:cert`). A certificate is a finite tree with one level per arity of the normal system of `T`. A node gives a finite core `H` with its diagram; tail classes, with their unary type, profile support and mask of fixed coordinates; and tail records, each an individual vertex or a pattern of infinite multiplicity, with their edges to `H` and their slot counts. It also gives a finite partial edge diagram on the individual tail vertices, a destination class for every unbounded type and a default type for every pair of classes. Every core vertex and every tail record has a child certificate for the section system.
  - **Validity** (`Valid`, `Node.OK`): the tests of Subsection `alg:quant:cert` at every node. The children get as external counts the boundary marginals `(alg:quant:marg)` of the profiles computed at their parent. `Valid` quantifies only over the finite data of the certificate, never over structures.
  - **Size** (`csize`): for each node, the cube of the number of core vertices, classes, records, 2-types and nullary symbols, plus all slot counts written in unary; summed over the nodes.
  - **The route.** The arities are first compressed to at most `n + 2`, as in the paragraph "Preprocessing arities" (`sat_compress_iff`, `arity_compress_le`). Then the term becomes a normal system (`normSys_of_sat`, `sat_of_normSys`) with at most `4n² + 14n + 2` symbols, and the certificates have depth at most `n + 2` (`card_preds_nsys_le`, `lvl_le`).
- **Lemma `alg:lem:glue`** (`AlgUpper.glue`, `section_model`). A countable model of the base equations expands to a model of the system iff every profile is admissible. The sections of a model of any cardinality are models of the section system with the boundary marginals (`section_model`).
- **Lemma `alg:quant:pump`** (`AlgUpper.pump_model`), with the constants `s₀`, `L`, `D`, `e_k`, `A_k`, `K_k` of the manuscript. Here `d` only has to bound the number of 2-types and of nullary symbols at every level, and the given model may have any cardinality, so no Löwenheim–Skolem step is needed. The form with certificates, by recursion over the levels, is `complete_core`. The remark after the proof, that a system forcing an output to stay finite forces at most a polynomial in the input cardinalities, is `forced_finite_bound`.
- No gap was found in Sections `alg:sec:normal` and `alg:sec:quant`. Where the proofs differ from the manuscript's, they take routes that are easier to formalize: the tail is completed by a forest unravelling instead of fair scheduling; tail classes with the same unary type, support and mask are merged, and the re-rounding terminates by a potential function; the default type is found by an asymmetric count; and the sizes follow an explicit recursion (`Sz`), which gives the same fourfold exponential bound (`Sz_tower`).
- Not stated: 4-NExpTime membership, the polynomial-time verification of certificates, and the running times.
- **Lower bound of Theorem `alg:thm:exact`: the reduction** (`AlgLower.red`, `red_spec`, `red_correct`, `red_correct_fin`, in `AlgLower/Tiling.lean` and `AlgLower/TilingModel.lean`). The source problem is a tiling problem on the square of side `exp4 m = 2^2^2^2^m`, with `m` in unary (`TilingInst`, `TilingInst.Yes`). An instance gives the tiles, the horizontal and vertical compatibility tables, the tiles allowed in the left and right columns, an initial word on the bottom row with the tiles allowed after it, and the accepting tiles, one of which must occur in the top row.
  - The term `red x` uses only the operations of the fragment, its predicates have arity at most five, and it has at most `240000(m + 2)² + 60000(d + 1)² + 60000|init| + 12000007` nodes, for `d` tiles. It is satisfiable iff the square can be tiled, and the same holds for finite satisfiability.
  - The map `red` is built from the instance by syntax alone; it depends on no axioms.
  - Not stated: the hardness of the tiling problem, that is, the simulation of nondeterministic machines with time bound `Exp₄(p(n))` by such tilings, which the manuscript calls the usual bounded tiling simulation; and the running time of the reduction.
- **Compilation into the algebra** (`AlgLower.out`, `sat_out_iff`, `finSat_out_iff`, `uses_out`, `size_out`; Subsection "Compilation into the algebra"). Systems of formulas in variable notation (`Fm`) compile into terms of the fragment, using the right lifts of Section `alg:sec:normal`. Satisfiability and finite satisfiability are preserved, and a system of formulas in five variables, of total size `s`, compiles to at most `600s + 7` nodes.
- **Lemma `alg:lem:large`** (`AlgLower.largeTerm_forces`, `largeTerm_finSat`, `largeTerm_size`, `largeTerm_predArity`). The term `largeTerm m` has at most `240000(m + 2)² + 7` nodes and predicates of arity at most five. In every model, finite or infinite, its unary sort `A` has exactly `exp4 m` elements, and it has a finite model. This holds for every `m`, not only `m ≥ 1`.
- **Lemma `alg:lem:grid`** (`AlgLower.grid_sound`, `grid_complete`; for terms, `profTerm_grid`). A fixed system makes the unary sort `V` a `k × k` grid with horizontal and vertical steps (`IsGrid`) whenever `A` has `k` elements, in every model and for every `k`. For `k ≥ 1`, a structure with `|A| = k` and at least `2(k²)³ + 2k²` elements has such an expansion.
- **Corollary `alg:cor:profiles`** (`AlgLower.profTerm_profiles`, `profTerm_coord`, `profTerm_finSat`, `profTerm_size`). The terms `profTerm m`, the size and grid constructions without tiles, have at most `240000(m + 2)² + 12000007` nodes and a finite model. Every model realizes at least `exp4(m)²` distinct profiles, and some finite profile coordinate is at least `(exp4(m)² − 1)/|Ω|`. This is proved for every model, not only countable ones (profiles count in cardinals), and for the 2-types over any list of symbols that contains the tournament symbol `Tour` of the grid construction.
- No gap was found in Section `alg:sec:fourfold`. Where the proofs differ from the manuscript's: the depth labels use `m + 1` bits; the positions of the initial word are reached by horizontal steps from the corner instead of degree equations; and the remark on arities after the reduction concerns the manuscript's construction. Here the tile formulas need arity two (`tile_predArity`), and the whole term arity five.

### 002: GRA without cyclic permutation (`Monadic/*.lean`, `NoCyclic/*.lean`, `Ord/*.lean`)

- **The reduction of the lower bound** (`NoCyclic.red_sat`, `red_finSat`, `red_uses`, `red_size`). An equality-free monadic first-order sentence is first put in prenex form with a CNF matrix (`Monadic.toCNF_sat`, `toCNF_finSat`). The result becomes a closed term of `GRA(I, ¬, J, ∃)` that is satisfiable (finitely satisfiable) iff the sentence is, of quadratic size. Not stated: the NExpTime-hardness of the monadic class (Lewis).
- **Theorem 6.13 of the Master's thesis** that the upper bound cites (R. Jaakkola, *Algebraic Fragments of First-Order Logic*, Master's thesis, Tampere University, 2021): `Ord.thesis_6_13`. Every satisfiable term `T` of `GRA(s, I, ¬, C, ∩, ∃)` has a model with at most `2^(9(|T|+m+1)²)` elements, where `|T|` counts the nodes of `T` and `m` is the largest arity of a subterm of `T`. With arities at most `|T|`, as the thesis assumes (proof of its Theorem 6.15), this is `2^O(|T|²)`.
  - **The proof in the thesis has a gap.** It gives a witness `d` to a tuple `b`, then copies the type of `(a₁, …, a_{k-1}, c, a_k)` to the swapped tuple `(b₁, …, b_{k-1}, d, b_k)`. But `(a₁, …, a_{k-1}, c)` need not be similar to `(b₁, …, b_{k-1}, d)`, so the universal conjuncts of the normal form can fail. The Lean proof uses another construction (`Ord.core`, explained in `Ord/Construction.lean`) and no normal form.
  - The thesis's operator `C` is `cyl` here when its second argument is unary, and `test` when it is nullary, so `ordOps` contains the thesis's algebra. The thesis's constants `⊥` and `⊤` are not terms here. Each can be replaced by `X ∩ ¬X` or `¬(X ∩ ¬X)` for a fresh relation symbol `X` of the same arity.
  - **Lemmas 6.9 and 6.11 of the thesis** (`Ord/Types.lean`). Item 1 of Lemma 6.9, read literally, is false (`lemma_6_9_literal_false`: one ternary relation on two elements). The swap of the last two coordinates, which is what the proofs use, preserves types (`SameType.swap`), and so does item 2 (`SameType.dup`). Lemma 6.11 needs one more hypothesis: the two structures agree on nullary relation symbols (`lemma_6_11`). Without it the lemma fails (`lemma_6_11_needs_nullary`). Neither affects Theorem 6.13: its Lean proof does not use these lemmas, and in the thesis's construction the two structures agree on nullary symbols.
- **The upper bound** for the fragment `G(e, s, I, ¬, J, ∃)` (`NoCyclic.rotOps`).
  - **Lemma `rot:lem:prod`** (`NoCyclic.lemma_prod`). A closed term becomes a list of at most `2|T|` chain definitions, each of at most `|T|` steps, whose intermediate arities are at most the largest arity `m` of a subterm. The last name gives the truth value of the term in every structure, with `e` read as equality.
  - **Lemma `rot:lem:eq`** (`NoCyclic.lemma_eq`, `forward_model`, `backward_model`, `size_transl_le`). The definitions with the final bit asserted are equisatisfiable with a term of the ordered algebra of size at most `610(N + L + m + 2)⁴`, for `N` definitions with chains of at most `L` steps. A model of the translation yields a model of the definitions on a subset of its domain, so model sizes transfer. The Ehrenfeucht–Fraïssé step of the paragraph on chains starting at `e` is proved directly on chains (`chain_ef`, `chain_pullback`).
  - **Theorem `rot:thm`, upper bound** (`NoCyclic.upper_bound`, `sat_iff_finSat`). Every satisfiable term `T` has a model with at most `2^(2^43(|T| + m + 1)⁸)` elements, so satisfiability and finite satisfiability coincide. If `n` is the length with leaf arities written in unary (`explicitLen`), the bound is `2^(2^59 n⁸)` (`upper_bound_explicitLen`).
  - **Binary arity declarations** (`NoCyclic.upper_bound_nodes`, `upper_bound_binLen`). Whatever the arities, a satisfiable term with `n` syntax nodes has a model with at most `2^(2^59(n + 5)¹⁶)` elements. The same bound holds when `n` is the length with leaf arities written in binary. As in the manuscript, the proof works on domains with at least two elements. There it replaces each occurrence of a symbol of arity above `2n + 2` by a fresh symbol of arity `n + 2`.
  - Not stated: NExpTime membership and the polynomial running times.

### 003: the results beyond Q2 (`PBML/*.lean`)

The answer to Q2, Theorems `mod:th:pos` and `mod:th:sign`, is in the first library (section 003 / Q2 above). These files prove the other results of the manuscript, on the Kripke models of the first library.
- `PBML/Syntax.lean` defines `PML(I, p, s, ¬, ∩)` with tests of equality between coordinates (`Term`, `Fml`, `Fml.Sat`). The length `Fml.size` counts every node of a term, every connective and every argument position, so it bounds the arities in the formula.
- `PBML/Graded.lean` defines graded `PML(p, s, ¬)` (`GFml`). A graded diamond `⟨≥ h T⟩` counts distinct successor tuples as a cardinal (`Set.encard`), so models of every cardinality are allowed. `GFml.size` counts the binary digits of each threshold, and `GFml.usize` counts a threshold `h` as `h` symbols.

The results:
- **Lower bounds of `mod:th:pos` and `mod:th:sign`.** The manuscript takes them from the fragments `ML + ⟨E⟩` and `PML(¬)`, by the identity. Here these are only the inclusions of the fragments (`compFree_of_plain`, `eFree_of_negOnly`, which unfold the definitions). The hardness of the fragments is not stated.
- **Theorem `mod:th:eq`, lower bound** (`eq_lower`). Over any signature, in particular a fixed binary one, `ofPML` maps a formula of `ML + ⟨E⟩` to a formula of `PML(I, ¬, ∩)` of length at most `6|φ|`, replacing `⟨E⟩ψ` by `⟨¬(I ∩ ¬I)⟩ψ`. The two formulas are true at the same worlds of the same models. This is the second route of the manuscript; the theorem of Lutz, Sattler and Wolter is not used. The hardness of `ML + ⟨E⟩` is not stated.
- **Theorem `mod:th:eq`, upper bound** (`EqUp.eq_upper`, `eq_counts`; `EqCert.lean`, `EqSound.lean`, `EqComplete.lean`). Let the signature be finite, and let every diamond of `φ` have arity at most `a`. Then `φ` is satisfiable iff there are names `N` with at most `(a − 1)P` named elements that pass the checks of step 1 (`Valid1`) and the final checks against the descriptions surviving the deletion rounds of steps 2–4 (`FinalN N (survivors N)`). Here `P = famSize φ a` is the number of lists of the Hall families. The checks are finite tests on Boolean types, tables of facts and names.
  - The deletion reaches the largest set of descriptions closed under witnesses (`passes_iff`).
  - Counts (`eq_counts`): for `b` symbols of arity at most `a`, `P ≤ (a + 1)(|φ|aᵃ)^(2^(b·aᵃ))`, polynomial in `|φ|` for fixed `a` and `b`. There are at most `2^(|φ| + b(c + 1)ᵃ)` descriptions for `c` names.
  - Where the proof differs from the manuscript's: the facts of names and descriptions are complete tables over all tuples instead of diagrams on sets of at most `a` elements, and the admissibility tests are vacuous on larger sets. The fresh copies of the soundness proof form a tree indexed by obligations instead of an enumeration.
- **Lemma `mod:lem:hall`** (`EqUp.lemma_hall`). Over a finite signature, for lists of `d` typed elements:
  - no diagram is admissible iff the types satisfy the entries of some list of the Hall family `Fam φ d`;
  - in every model, each list of the family has a non-empty `J ⊆ [d]` with `|⋃_{j ∈ J} β_j^M| < |J|`, by Hall's theorem for finite families of possibly infinite sets;
  - the family has at most `|Test d|^|Dg d|` members.

  The conjunctions `β_j` are represented as predicates on Boolean types. Listing the family in polynomial time is a claim about running time and is not formalized.
- **Theorem `mod:th:arity`, upper bound** (`Small.small_model`). Proved directly, for the whole language `PML(I, p, s, ¬, ∩)` with coordinate equality tests, over any signature and with unbounded arities. A formula is satisfiable iff it holds in a model with at most `smallBound |φ|` worlds, where `smallBound n = A + 3(A + 1)n²2ⁿ` with `A = 2ⁿn(1 + n²)`. The route of the manuscript, through the uniform one-dimensional fragment with equality (Kieroński), is not used.
- **Theorem `mod:th:arity`, lower bound** (`Arity.arity_lower`). The reduction of the manuscript (`Arity.red`), from binary `ML(¬, ∩)` with symbols `R₀, …, R_{m−1}` to `PML(p, ¬, ∩)` with one symbol `S` of arity `m + 2`. The symbol `Rⱼ` becomes `pʲS`, and `⟨T⟩ψ` becomes `⟨T*⟩(O ∧ ψ̂, D₁, …, D_m)`. The output has length at most `(m + 3)(|φ| + 5)`, where `m` is the number of symbols of the source signature. It is satisfiable iff `φ` is, and finitely satisfiable iff `φ` is. The case `m = 0`, which the manuscript excludes, is covered as well. The NExpTime-hardness of binary `ML(¬, ∩)` is not stated.
- **Theorem `mod:th:count`, lower bound** (`count_lower`). The source problem is concept satisfiability with respect to general inclusions in `ALCQIO` (Tobies). Its constructors are concept names, nominals, `¬`, `⊓` and `≥ n R.C`; the others are linear abbreviations. Distinct nominals may name the same element. The output (`red`) has binary relations only and the words `[]`, `[¬]` and `[s]`. Its length with unary thresholds is at most `20(n + 1)` for an instance of length `n` with unary numbers. It is satisfiable iff the instance is. The NExpTime-hardness of the source problem is not stated.
- **Lemma `mod:lem:polar`** (`Count.polar`, `polar_H`). Proved with `2K + 1` in place of `H`; `polar_H` is the form of the manuscript. The sets may be infinite. A bounded sign is stated by the consequence that the proof uses: every vertex at that position has fewer than `K` tuples of the sign.
- **Lemma `mod:lem:marginal`** (`Count.marginal`). The statement of the manuscript, for countable sets. The bipartite graph is built by a blockwise enumeration of stubs; the Gale–Ryser computation and the greedy matching of the manuscript were replaced, not verified.
- **Theorem `mod:th:count`, upper bound** (`CountUp.count_upper`, `count_upper_size`; `CountCert.lean`, `CountSound.lean`, `CountComplete.lean`, `CountReduce.lean`). A graded formula, with any arities and binary thresholds, is satisfiable iff it has a valid certificate (`Cert.Valid`) with:
  - at most `2^(4(n + 3)²)` distinguished elements;
  - at most `2^(12(n + 3)²)` profiles of positive multiplicity;
  - multiplicities and red totals that are infinite or below `2^(2^(16(n + 3)²))`.

  Here `n = |φ|`. The other data of a certificate are tables over the parts, the cells and the profiles, and at most `B` listed tuples per cell. `Valid` collects the checks of the manuscript: the cases of the cells, Lemma `mod:lem:polar`, relation `mod:eq:mass` and the truth checks. `count_counts` and `count_size` bound the numbers of parts, cells, rows and profiles.
  - Where the proof differs from the manuscript's: models of every cardinality are handled directly, without Löwenheim–Skolem. Profiles are full tables over all cells. There are rows for every part, every (cell, sign, part) and every (cell, position), so the number `D` of rows is larger than the manuscript's, though still `2^O(|φ|²)`.
  - The support bound of the certificates is `D + D·4(D + K + 2) + 1`, from the pigeonhole argument of Eisenbrand and Shmonin, proved directly. The bound of the manuscript, `D + 2D log₂(4DK)`, is proved only for the generic step (`Support.reduceE_log`, with the logarithm rounded up and `D, K ≥ 1`).
  - The bounds on the finite numbers come from a gap argument (levels `(K + 1)Aʲ`), in place of the bound of Papadimitriou on integer programs.
- **The difference modality** (`DiffSyntax.lean`, `DiffElim.lean`, `DiffUpper.lean`, `DiffLower.lean`). The syntax `DFml` has the difference diamond as a primitive: `⟨d⟩ψ` holds at `w` iff some world other than `w` satisfies `ψ`. The fragment `PML(p, s) + ⟨d⟩` (`DFml.CompFree`) allows any arities and any number of symbols. The translation `toFml` into `PML(I, p, s, ¬, ∩)` sends `⟨d⟩ψ` to `⟨¬I⟩ψ` and preserves truth (`sat_dia_neg_diag`, `sat_toFml`).
  - Upper bound (`Diff.sat_iff_elim`, from `dsatisfiable_of_final` and `final_of_sat`). A formula of `PML(p, s) + ⟨d⟩` is satisfiable iff, for some guess, the types surviving the allowed-tuple elimination of Theorem `mod:th:pos` pass the final checks. A guess gives each argument of `⟨d⟩` one of the classes zero, one and at least two, and a type for the class one. A type contains no argument of class zero, contains an argument of class one only if it is the type chosen for it, and makes `⟨d⟩ψ` false, equivalent to `¬ψ`, or true according to the class of `ψ`. The final checks: some type contains the input, each chosen type survives, and, counting one copy of each chosen type and two copies of every other survivor, the number of copies containing each argument fits its class. All checks are finite tests on the guess and on sets of subformulas.
  - Counts (`card_cand_le`, `card_survivors_le`, `card_guess_le`, `card_tuples_le`): at most `2^|φ|` types, so at most `2^|φ|` deletion rounds; at most `3^|φ|·2^(|φ|²)` guesses; at most `2^(|φ|²)` tuples of types for each witness search.
  - Small models (`Diff.small_model`): a satisfiable formula of `PML(p, s) + ⟨d⟩` has a model with at most `2·2^|φ|` worlds.
  - Where the proof differs from the manuscript's: a type is guessed for every argument of `⟨d⟩`, not only for the singleton arguments, and is read only for the class one; the count of guesses includes these. The manuscript's check that each chosen type survives is kept; it also follows from the count checks and the exclusions (`chosen_of_card`).
  - Lower bound (`Diff.diff_lower`, `red_sat_iff`, `red_sat_iff_on`, `size_red_le`, `props_red`). The reduction `Diff.red` maps a formula of `ML + ⟨E⟩` over any signature, in particular a binary one, to a formula of `PML(p, s) + ⟨d⟩` with empty words. Every occurrence of a subformula gets a fresh label, and its defining equivalence is asserted globally as `θ ∧ [d]θ`; the label of `⟨E⟩χ` is defined by `ℓ ∨ ⟨d⟩ℓ` (`sat_dor_diff`). The output has length at most `55|φ|`. The length counts each proposition as one symbol, so the propositions are kept small: those of `φ` doubled, and odd numbers below `2|φ|`. The output is satisfiable iff `φ` is, on the same domains, so finite satisfiability is preserved as well. The manuscript introduces labels only when global operators are nested; here they are introduced for every input. The hardness of `ML + ⟨E⟩` is not stated.
- Not stated: the complexity classes and the running times (ExpTime and NExpTime membership, the polynomial running times of the reductions and of the listing of the Hall family, the integer program), and the hardness of the source problems.
- No statement of these sections turned out false. Where the proofs take other routes (above), the steps of the manuscript were replaced, not verified.

### 005: the remaining results (`UGF1/*.lean`)

The core of 005 is in the first library (section 005 / §1.1.2 above). These files prove the remaining results with the definitions of that core: formulas, `IsGF`, `IsUGF1`, `Entails`, size and DAG-size. An interpolant for `φ ⊨ ψ` is a UGF₁ sentence `θ` over the common symbols with `φ ⊨ θ ⊨ ψ`. As for `UGF.cip`, the relation symbols have positive arity. Below, `n = |φ| + |ψ|`.

- **Corollary `int:cor:width`** (`UGF1.width_interpolant`). If every guard of `φ` and `ψ` has at most `b` variables (`GuardWidth b`), every valid `φ ⊨ ψ` has an interpolant of DAG-size at most `2^(220(b + 1)^(b + 1)(n + 4)²)`, whatever the arities. In the construction only the separators `Θ_T` are restricted to the recorded atoms; the elimination runs on full tables.
  - GF² sentences are UGF₁ sentences (`isUGF1_of_twoVar`). Their interpolant is again in GF², in the variables `{0, 1}`, with DAG-size at most `2^(220·27(n + 4)²)` (`twoVar_interpolant`).
- **Theorem `int:thm:reduction`** (`UGF1.reduction`). Let `c` bound propositional interpolation (`PL.InterpBound c`): every valid propositional implication of size at most `N` has an interpolant of DAG-size at most `c(N)`. Propositional formulas have `⊤`, `⊥`, `¬`, `∧`, `∨`, each of size one.
  - Then every valid `φ ⊨ ψ` has an interpolant of DAG-size at most `2^p(n)(1 + c(2^p(n)))`, with `p(n) = 245(n + 4)³`.
  - The least such `c` is `c_PL` (`PL.cPL`, `interpBound_cPL`, `cPL_le`, `cPL_max`), so `c_UGF₁(n) ≤ 2^p(n)(1 + c_PL(2^p(n)))`.
- **Corollary `int:cor:conditional`** (`UGF1.conditional`). If `c_PL(N) ≤ 2^(C(log₂ N + 1)^d)`, every valid `φ ⊨ ψ` has an interpolant of DAG-size at most `2^(p(n) + C(p(n) + 1)^d + 1)`. For the second statement only the propositional step is proved: formulas over the common variables for the projections of the left formula are interpolants (`PL.interpBound_of_projection`). That `NP ⊆ P/poly` gives small such formulas is not formalized.
- **Lemma `int:lem:tableau`** (`Tableau.lean`, `TableauSem.lean`, `TableauLemma.lean`, `TableauSize.lean`).
  - Nondeterministic machines are replaced by tableau constraint systems (`WSys`). Such a system has finitely many cell labels, the labels allowed in the first row, the allowed windows between consecutive rows, and the accepting labels. `Accepts M r m w` says that some labelling of the `2^r × 2^r` tableau, with an input `w` of length `2^m`, meets these constraints.
  - For two systems, `alphaT` and `betaT` are UGF₁ sentences with symbols of arity `4r + 2` (`alphaT_ugf1`, `betaT_ugf1`). Their common symbols are `G` and `I` (`syms_common`). Their combined size is at most `1400(k₀ + k₁ + 1)⁴(r + 1)⁴`, for `k₀` and `k₁` labels (`size_tableau`).
  - (i) If no input is accepted by both systems, `α ∧ β` is unsatisfiable (`not_sat_both`).
  - (ii), (iii) For `m < r`, if the first (second) system accepts `w`, the two-element structure `C_w` has an expansion satisfying `α` (`β`) (`expands_alpha`, `expands_beta`). Every atom of `C_w` is a truth constant or an input bit (`leafT_leaf`).
- **Theorem `int:thm:reverse`** (`UGF1.reverse`, `reverse_quasi`). Let `c` bound UGF₁ interpolation (`UGFBound c`). Take two systems that accept no common input, and `m < r`. There is a propositional formula over the input bits, of DAG-size at most `c(s)·2^(8r + 5)`, that is true on every input the first system accepts and false on every input the second accepts (`Separates`). Here `s` is the size bound of the tableau sentences, and DAG-size of propositional formulas is the measure of circuit size.
  - From an interpolant to the separator: `separator_of_interpolant`, by compiling the evaluation of the interpolant on `C_w` (`Compile.lean`).
  - If the second system accepts exactly the inputs that the first rejects, the separator computes the language of the first (`computes_of_separates`).
  - Padding to the lengths `2^m`: `padW_inj`, `separates_restrict`.
- **Corollary `int:cor:lowerconditional`** (`UGF1.lower_conditional`, `lower_conditional_exp`). Its hypothesis, a circuit lower bound, is open; here it is an explicit hypothesis about the given pair of systems. If every separator has DAG-size at least `S`, every interpolant of `α ⊨ ¬β` has DAG-size at least `S/2^(8r + 5)`. For `S = 2^(2^e)`, this is at least `2^(2^e − (8r + 5))`.
- Not formalized: the running times; the translation of nondeterministic machines into tableau constraint systems with `r = O(m)`, the usual tableau description that 005 invokes; and the statements about complexity classes (`NP`, `coNP`, `P/poly`, quasipolynomial size at all lengths).
- No gap was found in these sections of 005.

### 013: counterfactual explanations (`CF/*.lean`)

`CF/Basic.lean` has the definitions, following the manuscript's paragraph "Decision problem":
- propositional formulas, with the manuscript's size (symbol occurrences; `size(⊥) = 0`);
- instances `(S, φ, ψ)`, with `s = ⋀S`, `A = φ ∧ ¬ψ`, `B = ¬φ ∧ ψ`;
- triples `(θ, θ′, χ)`, with `E = θ ∧ χ` and `E′ = θ′ ∧ χ`;
- the feasibility conditions of the two problems (`Feasible`);
- the threshold question `Yes O π I k`, for the output class `O` (arbitrary formulas or CNFs).

**Theorem `exp:thm:main`, row by row, for both problems** (`CF/Main.lean`: `CF.row1_upper` to `CF.row4_lower`).
- **Witness bounds.** Every yes-instance has a feasible triple over the input symbols, with a representation of at most `3·cost + 6` nodes. Its cost is at most the budget `k`, and also at most `|s| + n` in rows 1 and 2 (row 2 with CNF inputs) and `n·2ⁿ + n` in row 4, where `n` is the number of input symbols. Feasibility is decidable by evaluation over the assignments.
- **Reductions.**
  - Rows 1 and 3 (`siRed`): from Shortest Implicant. The instance has size `|F| + 5` and the budget is at most `|F| + 2`.
  - Row 2 (`eaRed`): from ∃∀-SAT, with CNF inputs. A 3-DNF matrix gives 4-CNF and 2-CNF inputs. The size is at most `8|Q| + 10` and the budget is `m + 2`.
  - Row 4 (`cnfRed`): from succinct 3-SAT. The size is at most `2000(m + a + g + 1) + 8`, and the budget, written in binary, is at most `2^(40(m + a + g + 1)) + 1`. `row4_lower_pos` covers the encoding with literal positions.
- **Lemma `exp:lem:marker`** (`CF.marker`): the optimum is `si(F) + 2`, for every output class that contains the CNFs. Here `s = p` is taken up to equivalence.
- **Proposition `exp:prop:dnf`** (`CF.dnf_witness`, `CF.Succ.dnfRed_correct`, `CF.Succ.dnfRed_size`): a minimum equivalent DNF has at most `n·2ⁿ` literals, and the reduction from succinct 3-SAT.
- **Inequality (1)** (`CF.ineq1`), via the cover number `τ` of the hypergraph and the subcube property. `τ = 3·2ᵐ` exactly when the instance is satisfiable.
- Also proved:
  - the transfer to the explanation problems (`CF.transfer_opt`);
  - the three parallel evaluations;
  - the worked example;
  - the remark on maximizing `size(χ)`.
- Not stated:
  - the complexity classes and the running times, including the `NP^NP` procedure;
  - the hardness of the source problems: Umans's Shortest Implicant, ∃∀-SAT and succinct 3-SAT.

### 014: description complexity (`DescGraph/*.lean`)

**Measure and notions.** Sentences are those of `FO/Basic.lean`: negation normal form, with unit cost for each literal, binary connective and quantifier. This is the measure of [graph:entropy] that *Beyond graphs* adopts. There are three description complexities:
- `descAll`: defining among all structures;
- `descCard`: defining among the structures on `Fin n`;
- `descGraph`: defining among the graphs on `Fin n`.

They satisfy `descGraph ≤ descCard ≤ descAll`. Upper bounds are proved for `descAll` and lower bounds for `descCard` or `descGraph`, so the `Θ` bounds hold for all three. Below, `ℓ = ⌊log₂ n⌋`.

- **Theorem `new:polycomp`** (vocabularies of maximum arity `r ≥ 2`).
  - `DescGraph.polycomp_upper`: every structure on `n ≥ 2` elements has a defining sentence of size at most `(32 + |τ|(21r + 210))·nʳ/(ℓ + 1)`.
  - `polycomp_max`: some structure needs size `nʳ/(Cℓ)`, with an explicit `C`.
  - `polycomp_avg_labeled`, `polycomp_avg_classes`: the same lower bound on average, over labeled structures and over isomorphism classes.
  - `polycomp_biased`: the same for the biased law. One relation of arity `r` contains each tuple independently with probability `p`, and nothing is assumed about the other relations. The constant depends on `p`.
- **The graph theorem.**
  - `graph_upper`: every graph has a defining sentence of size at most `284n²/(ℓ + 1)`.
  - `graph_almost_all_labeled`, `graph_almost_all_unlabeled`: for `n ≥ 1024`, all labeled graphs except a fraction `2^(−⌊n²/8⌋)` need size `n²/(192ℓ)`. The same holds for unlabeled graphs.
  - `tendsto_good_labeled`, `tendsto_good_unlabeled`: the limit statements.
- **Theorem `graph:thm:circuit`.**
  - `circuit_upper`, `descAll_le_circuit_log`: an adjacency circuit with `s` gates of fan-in `D` gives `descAll ≤ 72n(ℓ + 1) + 2(2^D(2D + 5) + 4)·s`.
  - `circuit_lower_family`, `circuit_lower_family_odd`: a lower bound `c·4ᵏ ≤ d·k·descAll(G_k)` for graphs on `2ᵏ` vertices forces adjacency circuits of size `Ω(4ᵏ/k)` at input length `2k`, and at `2k + 1` by restriction.
- **Other measures** (`DescGraph/Full.lean`, `DescGraph/IffSyntax.lean`, `DescGraph/IffCount.lean`, `DescGraph/Iff.lean`).
  - With `¬`, `∧`, `∨`, `→` at unit cost, the complexities change by a factor of at most 2 (`fdescAll_sandwich` and its variants), and the main theorems are restated for this measure.
  - Counting every symbol occurrence changes them by a factor of at most `r + 2` (`symDescAll_sandwich`).
  - With every connective at unit cost, `↔` included (`BFml`, with `⊤`, `⊥`, `¬`, `∧`, `∨`, `→`, `↔`): the complexities are at most those with `¬`, `∧`, `∨`, `→` (`bdescAll_le_fdescAll`), so the upper bounds hold with their constants doubled. Pushing negations inward can blow up a formula with `↔` exponentially, so the lower bounds are proved again by counting (`BFml.card_le_sentBound_pow`); they hold with their constants tripled. All main theorems are restated for this measure: `polycomp_upper_bfml`, `polycomp_max_bfml`, `polycomp_avg_labeled_bfml`, `polycomp_avg_classes_bfml`, `polycomp_biased_bfml`, `graph_upper_bfml` (`568n²/(ℓ + 1)`), `graph_almost_all_labeled_bfml` and `graph_almost_all_unlabeled_bfml` (`n²/(576ℓ)`), `tendsto_good_labeled_bfml`, `tendsto_good_unlabeled_bfml`, `circuit_upper_bfml`, `circuit_lower_family_bfml` and `circuit_lower_family_odd_bfml`.
- Not stated: the membership of the constructed language in E, which is about running times.

### 015: description complexity of unary structures (`DescUnary/*.lean`)

**Notions.** Sentences and their size are those of 014 (`FO/Basic.lean`): negation normal form, with unit cost for literals, conjunctions, disjunctions and quantifiers. This is the measure of the CSL 2025 paper that the manuscript adopts. A structure has `k` unary predicates (`uvoc k`) and the domain `Fin n`. `mult I π` is the number of elements of complete type `π`, and `m₂ I` the second-largest of these counts, counting zeros and ties. `C I` is the least size of a sentence defining `I` among the structures on `Fin n`. For a law `q` on the `2ᵏ` types, `secondR q` is its second-largest probability, with ties counted. A random structure draws the types of its elements independently from `q`; expectations are finite sums over all assignments of types (`structOf`, `wt`).

- **Theorem `una:thm:det`** (`DescUnary.det_bounds`): `3m₂ − 3 ≤ C ≤ 3m₂ + 2000(2ᵏ + 2)⁴·√(m₂ + 1)`, for every `k` and `n`.
  - The lower bound (`lower_bound`), which the manuscript takes from Theorem 8 of the CSL 2025 paper, is proved directly.
  - In the upper bound (`upper_bound_nat`), the blocks have capacity `⌊√m₂⌋ + 1` instead of `⌈√m₂⌉`. The figure (`figure_example`), the count `2m + 2H − 1` for the table (`size_tableD_eq`) and the bounds on the blocks hold as stated.
- **Lemma `una:lem:share`** (`DescUnary.share`). On domains with at least two elements, let `Φ(R)` be a formula in negation normal form in which the binary `R` occurs only positively. With `R` interpreted by `D(u, v)`, `Φ` becomes a formula with exactly one occurrence of `D` and size at most `|D| + 8|Φ| + 7`. As in the proof's renaming, `u ≠ v`, and `u` and `v` are not free in `Φ`.
- **The at-least formula** (`holds_atLeast`, `size_atLeast`): it has size `|ψ| + 3d − 2`.
- **Theorem `una:thm:weighted`** (`DescUnary.weighted`, `weighted_tendsto`). For every law `q` and every `n`, `E|C − 3n·q₍₂₎| ≤ 2ᵏ(2000(2ᵏ + 2)⁴ + 6)(1 + √(n·q₍₂₎))`. Along any sequence of sizes and laws with `n·q₍₂₎ → ∞`, `E C/(3n·q₍₂₎) → 1`. The inequalities of the proof hold as stated (`Steps.lean`).
- **Equation `una:eq:product`** (`DescUnary.eq_product`), and the remarks after it on the most likely type, flips, ties at a fair coordinate and literal weights (`Product.lean`).
- **The closing remarks.**
  - When every `pᵢ = 1/2`, `q₍₂₎ = 2⁻ᵏ` (`uniform_second`), so over uniformly random structures `E C ∼ 3n/2ᵏ` (`uniform_bound`, `uniform_tendsto`). The manuscript identifies this case with Theorem 12 of the CSL 2025 paper.
  - When every predicate is deterministic, `E C ≤ 2k + 3` (`deterministic_E_le`).
  - For the first `n` draws of one infinite sample, `C/n → 3q₍₂₎` almost surely (`slln`). The draws need only be pairwise independent and identically distributed.
- **The comparison with the CSL 2025 paper.** Let `m₁` be the largest count.
  - For one predicate and the counts `(m, 3m)`: `3m − 3 ≤ C ≤ 3m + K√(m + 1)`, while `3·min(m₁, 2m₂) = 6m` (`example_m_3m`).
  - No constant `c` makes `3·min(m₁, 2m₂) ≤ C + c` hold for all structures over one predicate (`not_additive_tight`), not even among those with `m₁ = 2m₂` (`not_additive_tight_boundary`). That paper bounds `C` above by `min(3m₁, 6m₂) + O(1)` (its Theorem 1), for the same `C`, and conjectures that this bound is tight up to an additive constant. These two theorems refute the conjecture.
  - Along any sequence of structures with `m₂ → ∞`, `C/(3m₂) → 1` (`leading_term`).
- **The worked example** (`worked_example`): on seven elements with one predicate `P`, two structures are isomorphic if and only if they have the same `|P|`.
- **Theorem 1 of the CSL 2025 paper, the upper bound** (`DescUnary.csl_upper`, `csl_upper_m₁`, `csl_upper_m₂`, in `DescUnary/CSLUpper.lean`), which the manuscript cites for comparison: `C ≤ min(3m₁, 6m₂) + (2ᵏ + 3)(8k + 21)`, for every `k` and `n`. When a single type is realized, `m₂ = 0` and the bound is the constant.
  - The defining sentences are constructed here; the paper's own proof is not used. For `3m₁`, one block of `m₁` witnesses, shared by all types through a universally quantified element `z`, bounds the count of every type by its count in the structure (`defines_phiA`); the counts add up to `n`, so they are all equal. For `6m₂`, the same construction with `m₂` witnesses and its dual for lower bounds fix every count except that of a most frequent type (`defines_phiB`). The sizes are `size_phiA` and `size_phiB`.

## Cited hypotheses (named `Prop`s)

No main statement, in either library, depends on a cited hypothesis at present. Aguilera–Pakhomov, Lemma 23 is needed only for the `σ_lf` form of 012, which is out of scope (see Caveats). Part I of 012 does not carry it: `part1` depends only on `propext`, `Classical.choice` and `Quot.sound`.

- **`Determined.NegClosedFin`** (`SCL/Determined/Main.lean`), formerly the cited hypothesis of 010: closure of SCL under negation on finite structures.
  - Statement: for every SCL sentence `φ` there is an SCL sentence `ψ` such that, on every finite non-empty structure, `ψ` holds iff `φ` does not.
  - Source: dissertation p. 101 ("if we restrict our attention to finite models, one can show that SCL is closed under negation"), from Theorem 4.21 (`SCL ≡ LFP¹`, polynomial translations in both directions) and Immerman's theorem that `LFP¹` is closed under negation on finite structures ([31]: N. Immerman, *Relational queries computable in polynomial time*, Information and Control 68 (1986)).
  - **Discharged on 2026-12-18**: `Complement.negClosedFin` proves it in every universe, without `LFP¹` (see 010 above). `determined_equivalent_of` keeps the form with the hypothesis.

## Pending obligations

1. ~~012 / Q5, layer 1, Part I~~: done on 2026-12-21 (`part1`, with no hypothesis; all nine lemmas of `part1_of` are proved). Part II, the `σ_lf` form, is out of scope by the author's decision of 2026-12-20 (see Caveats). Plan and order of work: `notes/012-plan.md`.
2. ~~005 / §1.1.2, remaining items~~: done on 2026-12-22 (`OpenProblems/UGF1/`), except the running times, the translation of machines into tableau constraint systems, and the complexity classes.
3. ~~Discharge `NegClosedFin`~~: done on 2026-12-18 (see 010).
4. ~~Layer 2 (complexity classes)~~: out of scope by the author's decision of 2026-12-17 (see Caveats).

## Existing libraries checked (2026-12-17)

- **Senellart–Gnatenko `descriptive-complexity`** (Lean 4.36.0, Mathlib fc4f59e: the same pin as here). *Read from documentation pages only.* 010 no longer needs it: closure under negation is proved directly in SCL.
  - `LFPDefinable` is one simultaneous Horn-rule fixed point plus a first-order output sentence, over *finite ordered* structures.
  - So its `LFPDefinable.compl` is trivial (negate the output sentence) and ordered-only. It does not give Immerman's closure of LFP under complement on *unordered* finite structures, which the manuscript's route for 010 would need.
- **Complexitylib V1** (Lean 4.35.0-rc3; development moved to cslib-community/complexitylib).
  - Has DTIME/NTIME, P, NP, EXP, NEXP, Cook–Levin and Savitch, and a weak time hierarchy.
  - No NEXP- or EXP-complete problem. Its pin differs from ours.
- **lean4-pdl** (Lean 4.36.0, Mathlib v4.36.0): Craig interpolation for PDL. Completeness status not visible from its pages.
- **Not found:** formalizations of the guarded fragment, FO², SCL, polyadic modal logic, Immerman's LFP normal form / stage comparison, or admissible ordinals.

## Build

Needs [elan](https://github.com/leanprover/elan) and git on `PATH`. The toolchain (`lean-toolchain`) is Lean 4.36.0, and Mathlib is pinned in `lakefile.toml`.
```
lake exe cache get            # download the Mathlib build cache
lake build                    # both libraries (root modules Dissertation.lean, OpenProblems.lean)
lake env lean Check.lean      # axioms of the main results
lake env lean CheckOpenProblems.lean   # the same for the OpenProblems library
```
Write Lean files without a UTF-8 BOM (PowerShell 5.1 `Set-Content -Encoding utf8` adds one and Lean rejects it).
