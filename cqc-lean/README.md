# Lean formalization of *Undecidability of conjunctive query containment under bag semantics* (draft, 11 Dec 2026)

Lean 4 (`v4.37.0-rc2`) + Mathlib (commit `af91b10639455980660a841248276e69b23846b7`, pinned in
`lake-manifest.json`). About 15 000 lines, no `sorry`, no added axioms.

The note is [`note.pdf`](note.pdf). Section, lemma and equation numbers below refer to it.

## Main result: TCS500 problem 34 ([TCS-0492](https://vaclavrozhon.github.io/TCS500/index.html#TCS-0492))

```lean
-- CQC/Final/Main.lean
theorem CQC.not_bagContainment : ¬ TCS500.Full.D.bagContainment
```

There is no TCS500 bit machine that halts on every input and accepts exactly the inputs
`seqCode code σ ++ code c ++ code r ++ a.bits ++ b.bits` with `a ⊆ b` under bag semantics. The
theorem has **no hypotheses**. `#print axioms CQC.not_bagContainment` gives only `propext`,
`Classical.choice`, `Quot.sound`.

Further unconditional results:

```lean
theorem CQC.entropyBackground : EntropyBackground   -- the four entropy facts
theorem CQC.lemma3All : Lemma3All                   -- Lemma 3 of the note
theorem CQC.bagCont_not_computable : ¬ ComputablePred bagCont
theorem CQC.Univ.haltsCode_not_computable : ¬ ComputablePred haltsCode
theorem CQC.computablePred_of_decidableTM {L} : decidableTM L → ComputablePred L
```

### The statement

`CQC/TCS500/{BitMachine,Relational,Databases}.lean` are copies of
`Atlas500/GroupD/{BitMachine,Relational,Databases}.lean` from `vaclavrozhon/TCS500` at commit
`b8c7c680650176a0e5b4a613c7f16a5b1df24065`. The only change is the `import` lines, from
`GroupD.X` to `CQC.TCS500.X`. `TCS500.Full.D.bagContainment` is defined in `Databases.lean`.

**Toolchain.** At that commit, these files belong to TCS500's `Atlas500` Lake project, which pins
Lean `v4.30.0` and Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`. TCS500 also builds them in
Prove2Me's environment, Lean `v4.33.1` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`;
`v4.33.1` is the version in the repository's top-level `lean-toolchain`. Here the copies are
compiled with Lean `v4.37.0-rc2` and the Mathlib above. The proof has not been built inside the
TCS500 repository or with either of its toolchains.

### How the proof goes (`CQC/Final/`)

| File | Content |
|---|---|
| `UnivChain`, `Embed`, `Universal`, `UnivPrimrec` | Halting of partial recursive codes reduces to blank-tape halting of the note's coded machines (`MCode`). This goes through Mathlib's chain PartrecToTM2 → TM2to1 → TM1to0 and a verified embedding of TM0 machines with an input-writing prefix. The reduction is primitive recursive, so `haltsCode_not_computable` follows. |
| `BitSim` | Simulation of TCS500's multitape bit transducer on a finite representation of its configurations: `decidableTM L → ComputablePred L`. |
| `ConcQ`, `ConcMachine`, `ConcRules`, `ConcForm`, `ConcRed`, `ConcPrim` | The reduction `cred : MCode → NCQ × NCQ` computed on natural-number codes: symbols, rules, the form (4), coordinates, and `Q₁`/`Q₂`. `cred_spec : bagCont (cred c) ↔ ¬ haltsCode c` holds because the lists `S_ℓ`, `T_j` are permutations of those of `reduce` (`machine_spec_perm`). `primrec_cred` proves it primitive recursive. |
| `TCSCode`, `TCSBag` | The bit encoding `toBits : NCQ × NCQ → Bits` into TCS500's format. A relation `R` of arity `k` becomes the symbol `Nat.pair R k`, and variables are renumbered. `code` is prefix-free, so the input determines the queries uniquely. TCS500's `BagCQ.eval` equals `count`. Together: `lang_toBits : Lang (toBits p) ↔ bagCont p`. |
| `EntShannon`, `EntApprox`, `EntTypes` | The four entropy facts. The Shannon inequalities and the conditional support bound come from Gibbs' inequality. Rational approximation comes from continuity of `negMulLog`. The type-class size uses orbit–stabilizer (`\|T\|·∏(mk_z)! = (m∑k)!`) and Stirling. |
| `Assemble`, `Main` | `haltToBag = toBits ∘ cred ∘ haltRed` is computable, and `Lang (haltToBag e) ↔ ¬ (e.eval 0).Dom`. So a decider for `bagContainment` would decide Mathlib's halting problem. |

Every module passes the bundled kernel replay (`lake env leanchecker CQC`).

## Status of the note

| Part of the paper | Status |
|---|---|
| §2 Shannon tools, inequalities (1)–(3) | proved |
| the four textbook entropy facts the note uses without proof (`EntropyBackground`) | **proved** (`entropyBackground`) |
| Lemma 3 (Ahlswede–Körner extension) | **proved** (`lemma3All`) |
| §3 machine encoding, rule list R, properties 1 and 2 | proved |
| §4 the inequality (4) | defined (`delta`, `lhs`, `Ineq4`), and as an explicit integer form (`form4`) |
| Lemma 4 (with 100^r δ and 100^(r+1) δ) | proved |
| §6 (9), (10), (11)–(13), series, limit | proved |
| §7 linear counterexample (δ = 0, LHS > 0) | proved |
| **Theorem 2** | **proved** |
| §8 queries `Q₁`, `Q₂`, `#Q₁ = Z^q`, path formula for `#Q₂` | proved |
| **Proposition 5**, both directions | **proved** |
| no repeated identical atoms, α-acyclicity of both queries | proved |
| **Theorem 1, varying schema**: `M` halts ⟺ `Q₁(M) ⊄ Q₂(M)` (bag and bag-set) | **proved** |
| **Theorem 1**: undecidability of bag containment | **proved** (`bagCont_not_computable`, and `not_bagContainment` in TCS500's format) |
| Theorem 1: co-r.e.-completeness, bag-set undecidability | proved from the named hypotheses below |
| **Lemma 6** for the explicit tags | **proved** |
| §9 fragments, host graphs, one binary relation | proved |
| **Theorem 1, one binary relation**: `M` halts ⟺ `F_{Q₁(M)} ⊄ F_{Q₂(M)}` | **proved** |
| Theorem 1, one binary relation: undecidability, co-r.e.-completeness | proved from the named hypotheses below |

### Remaining hypotheses (only for the statements marked above)

| Hypothesis | Used for |
|---|---|
| `HaltingComplete`: blank-tape halting of coded machines is r.e.-complete | co-r.e.-hardness (`theorem1`, `theorem1_bin`) |
| `Computable reduce`, `Computable reduceBin` (the original definitions; the computable reduction actually used is `Conc.cred`) | `theorem1*`, `theorem1_bin*` |
| `REPred fun p => ¬ bagCont p`, same for `setCont` | membership in co-r.e. |

## Lemma 3 and the final statements (`CQC/AK/`)

```lean
-- the class `C` (finitely supported limits of positive multiples of entropy vectors)
def AlmostEnt (h : Finset α → ℝ) : Prop := ...
theorem almostEnt_akClosed (hTC : TypeClassBound) (hRA : RationalApprox α)
    (hCS : CondSupport α) : AKClosed (AlmostEnt (α := α))
theorem lemma3 (hTC : TypeClassBound) (hRA : RationalApprox α) (hSh : ShannonIneq α)
    (hCS : CondSupport α) : Lemma3 α

theorem theorem2_nonhalting_bg (hbg : EntropyBackground) (M : Machine Q Γ) (hM : ¬ M.Halts)
    (X : FinRV (Obs (Sym Q Γ))) : Ineq4 M.ruleSystem X.entropy
theorem reduce_spec_bg (hbg : EntropyBackground) (c : MCode) :
    (haltsCode c ↔ ¬ bagCont (reduce c)) ∧ (haltsCode c ↔ ¬ setCont (reduce c))
theorem reduceBin_spec_bg (hbg : EntropyBackground) (c : MCode) :
    (haltsCode c ↔ ¬ bagCont (reduceBin c)) ∧ (haltsCode c ↔ ¬ setCont (reduceBin c))
theorem theorem1_bg (hbg : EntropyBackground) (hH : HaltingComplete) (hF : Computable reduce)
    (hREb : REPred fun p => ¬ bagCont p) (hREs : REPred fun p => ¬ setCont p) :
    CoREComplete bagCont ∧ CoREComplete setCont
theorem theorem1_bin_bg (hbg : EntropyBackground) (hH : HaltingComplete)
    (hF : Computable reduceBin) (hREb : REPred fun p => ¬ bagCont p)
    (hREs : REPred fun p => ¬ setCont p) : CoREComplete bagCont ∧ CoREComplete setCont
-- and `theorem1_undecidable_bg`, `theorem1_bin_undecidable_bg`
```

## Theorem 1 (`CQC/Theorem1.lean`, `CQC/Shape.lean`)

```lean
-- for every machine (and injective coding of observations), assuming Lemma 3
theorem machine_spec (M : Machine Q Γ) (hcode : Function.Injective code)
    (hL3 : Lemma3 (Obs (Sym Q Γ))) :
    (M.Halts ↔ ¬ BagContained (redQ1 code (form4 M.ruleSystem)) (redQ2 code (form4 M.ruleSystem)))
      ∧ (M.Halts ↔ ¬ SetContained (redQ1 code (form4 M.ruleSystem)) (redQ2 code (form4 M.ruleSystem)))

-- concrete queries: atoms (relation name, variables) with names and variables in ℕ
theorem reduce_spec (hL3 : Lemma3All) (c : MCode) :
    (haltsCode c ↔ ¬ bagCont (reduce c)) ∧ (haltsCode c ↔ ¬ setCont (reduce c))
theorem reduce_nodup (c : MCode) : (reduce c).1.Nodup ∧ (reduce c).2.Nodup
theorem reduce_acyclic (c : MCode) : AlphaAcyclic (reduce c).1 ∧ AlphaAcyclic (reduce c).2

theorem theorem1_undecidable (hL3 : Lemma3All) (hH : ¬ ComputablePred haltsCode)
    (hF : Computable reduce) : ¬ ComputablePred bagCont ∧ ¬ ComputablePred setCont

theorem theorem1 (hL3 : Lemma3All) (hH : HaltingComplete) (hF : Computable reduce)
    (hREb : REPred fun p => ¬ bagCont p) (hREs : REPred fun p => ¬ setCont p) :
    CoREComplete bagCont ∧ CoREComplete setCont
```

## Theorem 1 over one binary relation (`CQC/Theorem1Bin.lean`)

```lean
-- reduceBin c = (F_{Q₁}, F_{Q₂}) for the machine coded by c, variables renamed into ℕ
theorem reduceBin_spec (hL3 : Lemma3All) (c : MCode) :
    (haltsCode c ↔ ¬ bagCont (reduceBin c)) ∧ (haltsCode c ↔ ¬ setCont (reduceBin c))
theorem reduceBin_schema (c : MCode) :
    (∀ a ∈ (reduceBin c).1, a.1 = 0 ∧ a.2.length = 2) ∧
      (∀ a ∈ (reduceBin c).2, a.1 = 0 ∧ a.2.length = 2)

theorem theorem1_bin_undecidable (hL3 : Lemma3All) (hH : ¬ ComputablePred haltsCode)
    (hF : Computable reduceBin) : ¬ ComputablePred bagCont ∧ ¬ ComputablePred setCont

theorem theorem1_bin (hL3 : Lemma3All) (hH : HaltingComplete) (hF : Computable reduceBin)
    (hREb : REPred fun p => ¬ bagCont p) (hREs : REPred fun p => ¬ setCont p) :
    CoREComplete bagCont ∧ CoREComplete setCont

-- Lemma 6 (`Lemma6.lean`)
theorem lemma6 (s : ℕ) : Lemma6 s
```

`bagCont`/`setCont` are the same predicates as for the varying schema, so these theorems say the
problem stays undecidable (co-r.e.-complete) when restricted to queries over the one relation `0`.

`#Q(D)` is defined literally as `∑_{f : vars(Q) → dom(D)} ∏_{R(x) ∈ Q} m_R(f(x))`
(`CQ.count`), containment quantifies over finite databases on finite domains, and bag-set
containment over those with multiplicities in `{0, 1}`. `AlphaAcyclic Q` means that some ordering
of the atoms has the running intersection property (the join-tree characterisation).

## Main theorems (`CQC/Main.lean`)

```lean
-- nonhalting: (4) holds for every member of any AK-closed class of polymatroids
theorem theorem2_nonhalting (M : Machine Q Γ) (hM : ¬ M.Halts)
    {K} (hK : AKClosed K) (hKp : ∀ h, K h → IsPoly h) {h} (hKh : K h) :
    Ineq4 M.ruleSystem h

-- the same, literally for finite random variables, assuming Lemma 3
theorem theorem2_nonhalting_entropy (M : Machine Q Γ) (hM : ¬ M.Halts)
    (hL3 : Lemma3 (Obs (Sym Q Γ))) (X : FinRV (Obs (Sym Q Γ))) :
    Ineq4 M.ruleSystem X.entropy

-- halting: (4) fails for the entropy vector of linear images of a uniform F₂-vector
theorem theorem2_halting_entropy (M : Machine Q Γ) (hM : M.Halts) :
    ∃ (N m : ℕ) (_ : NeZero m),
      ¬ Ineq4 M.ruleSystem (fun S => entUnif (jointObs (N := N) (m := m) M.row S))
```

`theorem2` packages both directions with the rank-function form of the counterexample;
`theorem2_halting` additionally states `IsPoly`, `δ = 0` and `0 < LHS`.

## Where things are

| Paper | Lean |
|---|---|
| §2, (1), (2), (3) | `Entropy.lean`: `IsPoly`, `H`, `MI`, `IsPoly.H_trans`, `IsPoly.H_remove`, `IsPoly.MI_le3` |
| Lemma 3 | `Lemma4.lean`: `AKClosed`; `Main.lean`: `Lemma3` |
| §4 | `Labels.lean`: `Idx`, `Obs`, `Code`, `Code2`, `ruleTerm`, `liveTerm`, `delta`, `lhs`, `Ineq4` |
| (5), (6), (7), (8), cross bound | `Lemma4.lean`: `ineq5`, `ineq6`, `ineq7`, `lemma4_index`, `lemma4_cross` |
| Lemma 4 | `Lemma4.lean`: `lemma4` |
| (9), (10) | `Validity.lean`: `propagate` |
| (11)–(13) | `Validity.lean`: `growth_index`, `growth` |
| series, limit | `Validity.lean`: `sum_cst_le`, `ineq4_of_nonhalt` |
| §3 | `Machine.lean`: `rules`, `cell_step`, `step_sound`, `phase_sound`, `prop1`, `prop2`, `nonhaltRows` |
| §7 | `Linear.lean`: `LinModel.*`, `rule_key`, `live_key`, `delta_zero`, `lhs_pos`, `ineq4_fails` |
| entropy of the linear model | `Bridge.lean`: `entUnif`, `hlin_eq_entropy`, `FinRV.entropy` |
| §1 queries, `#Q(D)`, containment | `Query.lean`: `CQ`, `DB`, `CQ.count`, `BagContained`, `SetContained`, `count_rename`, `count_eq_sigma` |
| (14), `Q₁`, `Q₂`, Proposition 5 | `Prop5.lean`: `Q1`, `Q2`, `count_Q1`, `count_Q2`, `gibbs`, `ent`, `path_ineq`, `prop5_pos`, `setDB`, `prop5_neg` |
| (4) as an integer form | `Form.lean`: `LForm`, `form4`, `eval_form4`, `ineq4_iff` |
| (4) ⇒ (14), `⋆`, the linear set database | `Reduction.lean`: `Slist`, `Tlist`, `valid14_of_entropy`, `not_setContained_of_linear` |
| Theorem 1 | `Theorem1.lean`: `machine_spec`, `MCode`, `reduce`, `reduce_spec`, `theorem1_undecidable`, `theorem1` |
| no repeated atoms, α-acyclicity | `Shape.lean`: `reduce_nodup`, `reduce_acyclic` |
| §9 substitution of fragments, `hom(F_Q, G) = #Q(D_G)`, tags, positive direction | `Binary1.lean`: `subst`, `fragDB`, `count_subst`, `jAdj`, `tagAdj`, `frag`, `binQ1`, `binQ2`, `bin_pos` |
| `#Q` is monotone, scales, and is multiplicative under direct powers | `Binary2.lean`: `count_mono`, `count_push`, `dpow`, `count_pow` |
| statement of Lemma 6, host graph `G_D`, triangles, rigidity | `Binary3.lean`: `Lemma6`, `hostDB`, `tri_same`, `rigid` |
| fragment homomorphisms are facts | `Binary4.lean`: `frag_valid`; `Binary5.lean`: `frag_upper`, `frag_lower` |
| amplification by `D^m`, negative direction | `Binary6.lean`: `amplify`, `sP`, `fragDB_upper`, `fragDB_lower`, `bin_neg` |
| Lemma 6 | `Lemma6.lean`: `jAdj_triFree`, `myc_lower`, `tag_lower`, `tag_clique_bound`, `tri_hub`, `lemma6` |
| Theorem 1, one binary relation | `Theorem1Bin.lean`: `bin_transfer`, `reduceBin`, `reduceBin_spec`, `reduceBin_schema`, `theorem1_bin_undecidable`, `theorem1_bin` |
| Lemma 3: background statements, the class `C` | `AK/Background.lean`: `typeClass`, `TypeClassBound`, `RationalApprox`, `ShannonIneq`, `CondSupport`, `AlmostEnt`, `AlmostEnt.isPoly` |
| type classes, uniform marginals by coordinate permutations | `AK/Types.lean`: `T0`, `Tm`, `exists_perm_of_cnt`, `fiber_card_mul`, `Tm_eq_filter`, `tendsto_Tm` |
| covering by a list | `AK/Cover.lean`: `exists_cover`, `cover_count` |
| the extension: uniform law on the type class, first-index observation `A` | `AK/Construct.lean`: `idx`, `akRV`, `akRV_old`, `akRV_UA`, `akRV_A_le`, `akRV_BA_le`, `akRV_UBA_le` |
| `H_n / n` estimates | `AK/Approx.lean`: `approx_AK` |
| convergent subsequence, Lemma 3 | `AK/Lemma3.lean`: `approx_step`, `almostEnt_akClosed`, `lemma3` |
| main theorems from the background facts | `AK/Final.lean`: `lemma3All_of_background`, `*_bg` |

## Modelling choices

* Observations are labels `X i | W i | E i j | Z i j | D i a r` with `r : ℕ`; a vector in `C` is a
  set function `h : Finset (Obs Sym) → ℝ`. `IsPoly` = monotone and submodular (no `h ∅ = 0`
  needed).
* `AKClosed K`: for `h ∈ K`, sets `U, V` and a label `a ∉ U ∪ V` there is `h' ∈ K` agreeing with
  `h` on every set avoiding `a`, with `H(a|U) = 0` and `H(B|a) = H(B|V)` for `B ⊆ U`. Lemma 3 says
  the finitely supported almost-entropic set functions form such a class.
* `δ` is a sum over coded terms; a term whose free indices must be pairwise distinct contributes
  `0` when they are not.
* Sections 6 and 7 use abstract hypotheses on the rows (`NonhaltRows`, `HaltRows`); they are
  proved for machines in `Machine.lean` and `Main.lean`.
* Linear model: `σ ∈ {+,-}^n` is encoded as `c < 2^n`, `F_s : (n,c,j) ↦ (n+1, 2c+s, j)`;
  positions are in `ZMod m`.
* §9: tags are indexed from `0`, so `H_i = K_{i+2} + J_{2(s-i-1)+2}` for `i < s` (the paper's
  `H_{i+1}`), with clique number `i + 4` and chromatic number `2s - i + 2`; vertex `0` (a clique
  vertex) is the root. Graphs are given by Boolean adjacency on `ℕ`; `E(u, v)` is the relation `0`,
  and every undirected edge is written in both directions. Types are coded in `ℕ` (values `0`,
  tuples of `r` as `2r + 1`, position `j` of `r` as `2⟨r, j⟩ + 2`) and `s = sP S` is a bound on the
  codes that occur.
* Lemma 3: the class `C` is taken for set functions supported on a finite set of labels
  (`AlmostEnt`), which is all that Theorem 2 needs. The random list of the note is replaced by
  the same union bound done by counting lists (`exists_cover`, list length
  `⌈(N/D)(ln U + 1)⌉`); only `log₂ |T| / n → H` is used, so all error terms are `o(n)`. The new
  coordinates are bounded by `H(T a) ≤ H(T) + log₂ L` (the note: "`H(A) ≤ H(U)` bounds the new
  coordinates"). The extended family lives on the type class with the uniform law; its old
  variables are the old sequences, coded in `ℕ`.
* §9, negative direction: instead of the exact identity `hom(F_Q, G_D) = c_Q #Q(D)`, the proof uses
  `#Q(D) ≤ hom(F_Q, G_D) ≤ C · #Q(D)` (each fact has at least one, and at most a fixed number of,
  fragment images), which is all the amplification step needs.

## Notes from the formalization

* Section 8: empty sets need not be omitted from (14) (they are kept; `⋆` makes every `T_j` a
  proper subset and every `S_ℓ ∪ {⋆}` nonempty). Proposition 5 needs no entropy fact beyond
  Gibbs' inequality, which is proved; the path entropy is handled by a backward induction over
  the path instead of a Markov chain.
* The coefficient `12 000 000` is kept inside the pairs of `form4`, so the list `S_ℓ` repeats
  each set millions of times; the queries are astronomically large but explicit.

* No step of §§3–7 failed; every stated constant suffices.
* (5) uses `I(X_i; Z_ij) ≤ δ`, which is not itself a term of list I; it follows from
  `I(Z_ij; X_i X_k) ≤ δ` by monotonicity (a third index exists since `|I| = 6`).
* The series of §6 is at most `1/(1 - 10⁴/2¹⁶)² ≈ 1.393`, so the constant could be lowered to
  about 8.4 million.
* The argument needs `1 ≤ |u| ≤ 3` and `b ≤ 2` for every rule (true for `R`), so that `δ` only
  mentions positions `≤ 2` and occurrences in §7 do not wrap around `ℤ/m` (`|w_n| + 2 ≤ m`).
* The "at most one head" and "nonhalting head" filters of the §3 enumeration are not needed for
  properties 1 and 2 (extra rules never fire); they are kept for fidelity.

## Building

From the root of this repository:

```sh
cd cqc-lean
lake exe cache get   # Mathlib build cache
lake build
```

Do not run `lake update`. `lakefile.toml` asks for Mathlib `master`, so updating would replace the
Mathlib commit pinned in `lake-manifest.json`.

`lakefile.toml` sets `allowNonModules = true`. Without it, this Lake version copies its
"non-module file imports a module-system package" warnings into every downstream build log, and the
logs double in size along the import chain (gigabytes by the last modules).
