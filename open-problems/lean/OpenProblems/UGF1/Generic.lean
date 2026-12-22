import Dissertation.UGF1.Dag

/-!
# 005: the elimination with an exchangeable left separator

Corollary `int:cor:width` and Theorem `int:thm:reduction` of 005 keep the type elimination of §3
and change only one ingredient of the separators: the disjunction over left witness tables in
equation `int:eq:delta`. This file sets up the elimination with that ingredient as a parameter.

* `Builder`: a function giving, for a setup, a set of pairs `Z`, the separators `sep` of the
  previous round, a pair `p` and a variable `v`, a candidate separator for `p`, to be used when `p`
  is defective because of a left chase requirement. `Builder.OK` says that it is a type separator
  (Definition `int:def:pairsep`) whenever the separators of the previous round are.
* `sepAtG L S`: the separators of all rounds (Lemma `int:lem:pairsep`), as in the proof in §3 of
  005: a right failure is handled by exchanging the sides and negating. `sepAtG_ok`.
* `propSepG L S`, `interpG L φ ψ`: the sentence of equation `int:eq:sentsep` and the interpolant
  of equation `int:eq:final`. `interpG_ok`: if `φ ⊨ ψ` and `L` satisfies the contract, then
  `interpG L φ ψ` is a UGF₁ interpolant (Theorem `int:thm:cip` with the new separators).
* DAG-size accounting: `nodesG L S i` collects the nodes of the separators of the rounds up to
  `i`. `dagS_step_le` adds one round on top of the earlier ones and of a further set `X` of shared
  nodes. `dag_interpG_le` bounds the DAG-size of the interpolant by the nodes of all rounds and
  the top part.
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml Dissertation.UGF.Setup

open scoped Classical

namespace UGF1

variable {τ : Vocab}

/-- A builder of separators for pairs that are defective because of a left chase requirement:
given a setup, a set of pairs `Z`, the separators of the previous round, a pair and a variable. -/
abbrev Builder (τ : Vocab) :=
  Setup τ → Finset (Pair τ) → Setup.SepFam τ → Pair τ → ℕ → Fml τ ℕ

/-- The contract of a builder (the induction step of Lemma `int:lem:pairsep`): for every setup,
every `Z ⊆ Z₀` and separators for the pairs outside `Z`, the builder gives a type separator for
every pair of `Z` that is defective because of a left chase requirement. -/
def Builder.OK (L : Builder τ) : Prop :=
  ∀ S : Setup τ, S.OK → ∀ Z : Finset (Pair τ), Z ⊆ S.Z0 → ∀ sep : Setup.SepFam τ,
    S.SepsOK.{u} Z sep → ∀ p ∈ Z, S.leftDef Z p → S.IsSep.{u} p (L S Z sep p)

section Rounds

variable (L : Builder τ) (S : Setup τ)

/-- The separators of round `i`, for the pairs outside `Z_i` (Lemma `int:lem:pairsep`), with the
left separators given by `L`. -/
noncomputable def sepAtG : ℕ → Setup.SepFam τ
  | 0 => S.diagSep
  | i + 1 => fun p v =>
    if p ∉ S.Zr i then sepAtG i p v
    else if S.leftDef (S.Zr i) p then L S (S.Zr i) (sepAtG i) p v
    else neg (L S.swap (swapZ (S.Zr i)) (fun q x => neg (sepAtG i q.swap x)) p.swap v)

variable {L S}

theorem sepAtG_succ_of_not_mem {i : ℕ} {p : Pair τ} (hi : p ∉ S.Zr i) :
    sepAtG L S (i + 1) p = sepAtG L S i p := by
  funext v
  simp only [sepAtG, hi, not_false_eq_true, ite_true]

theorem sepAtG_succ_of_left {i : ℕ} {p : Pair τ} (hi : p ∈ S.Zr i) (hl : S.leftDef (S.Zr i) p) :
    sepAtG L S (i + 1) p = L S (S.Zr i) (sepAtG L S i) p := by
  funext v
  simp only [sepAtG, hi, not_true_eq_false, ite_false, hl, ite_true]

theorem sepAtG_succ_of_right {i : ℕ} {p : Pair τ} (hi : p ∈ S.Zr i)
    (hl : ¬ S.leftDef (S.Zr i) p) :
    sepAtG L S (i + 1) p = fun v => neg (L S.swap (swapZ (S.Zr i))
      (fun q x => neg (sepAtG L S i q.swap x)) p.swap v) := by
  funext v
  simp only [sepAtG, hi, not_true_eq_false, ite_false, hl]

/-- **Lemma `int:lem:pairsep`** with the separators of `L`: for every round `i`, `sepAtG L S i`
gives type separators for all pairs of admissible 1-types outside `Z_i`. -/
theorem sepAtG_ok (hL : Builder.OK.{u} L) (hS : S.OK) :
    ∀ i, S.SepsOK.{u} (S.Zr i) (sepAtG L S i)
  | 0 => fun p h1 h2 hp => diagSep_ok hS h1 h2 hp
  | i + 1 => fun p h1 h2 hp => by
    by_cases hi : p ∈ S.Zr i
    · have hdef : S.defective (S.Zr i) p := by
        by_contra hnd
        exact hp (by rw [Zr_succ, Finset.mem_filter]; exact ⟨hi, hnd⟩)
      by_cases hl : S.leftDef (S.Zr i) p
      · rw [sepAtG_succ_of_left hi hl]
        exact hL S hS _ (S.Zr_subset_Z0 i) _ (sepAtG_ok hL hS i) p hi hl
      · have hr : S.swap.leftDef (swapZ (S.Zr i)) p.swap := hdef.resolve_left hl
        rw [sepAtG_succ_of_right hi hl]
        exact IsSep.of_swap (hL S.swap hS.swap _ (swapZ_subset (S.Zr_subset_Z0 i)) _
          (sepsOK_swap (sepAtG_ok hL hS i)) _ (mem_swapZ.2 hi) hr)
    · rw [sepAtG_succ_of_not_mem hi]
      exact sepAtG_ok hL hS i p h1 h2 hi

variable (L S)

/-- The sentence `ϑ` of equation `int:eq:sentsep`, with the separators of `L`. -/
noncomputable def propSepG : Fml τ ℕ :=
  if h : ∃ t ∈ S.nL.T, ¬ ∃ p ∈ S.Zs, Sat (tI (oneT p.1)) t.lam fun _ => 0 then
    S.propSepL S.Zs (sepAtG L S S.Z0.card) h.choose
  else if h' : ∃ t ∈ S.nR.T, ¬ ∃ p ∈ S.Zs, Sat (tI (oneT p.2)) t.lam fun _ => 0 then
    neg (S.swap.propSepL (swapZ S.Zs) (fun q x => neg (sepAtG L S S.Z0.card q.swap x))
      h'.choose)
  else eq 0 0

variable {L S}

/-- **Proposition `int:prop:separator`** with the separators of `L`. -/
theorem propSepG_ok (hL : Builder.OK.{u} L) (hS : S.OK) (hP : ¬ S.Passes) :
    S.IsPropSep.{u} (propSepG L S) := by
  have hseps : S.SepsOK.{u} S.Zs (sepAtG L S S.Z0.card) := sepAtG_ok hL hS _
  by_cases h : ∃ t ∈ S.nL.T, ¬ ∃ p ∈ S.Zs, Sat (tI (oneT p.1)) t.lam fun _ => 0
  · have e : propSepG L S = S.propSepL S.Zs (sepAtG L S S.Z0.card) h.choose := dif_pos h
    rw [e]
    exact propSepL_ok hS hseps h.choose_spec.1 h.choose_spec.2
  · by_cases h' : ∃ t ∈ S.nR.T, ¬ ∃ p ∈ S.Zs, Sat (tI (oneT p.2)) t.lam fun _ => 0
    · have e : propSepG L S = neg (S.swap.propSepL (swapZ S.Zs)
          (fun q x => neg (sepAtG L S S.Z0.card q.swap x)) h'.choose) := by
        rw [propSepG, dif_neg h, dif_pos h']
      rw [e]
      refine IsPropSep.of_swap (propSepL_ok hS.swap (sepsOK_swap hseps) h'.choose_spec.1 ?_)
      rintro ⟨q, hq, hlam⟩
      exact h'.choose_spec.2 ⟨q.swap, mem_swapZ.1 hq, hlam⟩
    · exfalso
      apply hP
      push Not at h h'
      exact ⟨h, h'⟩

end Rounds

/-! ### The interpolant -/

/-- The interpolant of equation `int:eq:final`, with the separators of `L`. -/
noncomputable def interpG (L : Builder τ) (φ ψ : Fml τ ℕ) : Fml τ ℕ :=
  disjS 0 ((runs φ).toList.map fun G =>
    conjS 0 ((runs (neg ψ)).toList.map fun G' => propSepG L (setupOf φ ψ G G')))

section Interp

variable {L : Builder τ} {φ ψ : Fml τ ℕ}

variable (hτ : ∀ R, 0 < τ.arity R) (hφ : φ.IsUGF1) (hφs : φ.IsSentence) (hψ : ψ.IsUGF1)
  (hψs : ψ.IsSentence)

include hτ hφ hφs hψ hψs

theorem propSepG_runs (hL : Builder.OK.{u} L) (hno : NoPass φ ψ) {G G' : Finset (Fml τ ℕ)}
    (hG : G ∈ runs φ) (hG' : G' ∈ runs (neg ψ)) :
    (propSepG L (setupOf φ ψ G G')).IsUGF1 ∧ (propSepG L (setupOf φ ψ G G')).IsSentence ∧
    (propSepG L (setupOf φ ψ G G')).syms ⊆ ↑(commonS φ ψ) ∧
    (∀ (A : Type u) (J : (extV τ ℕ).Interp A) (s : ℕ → A), (nfOf (gOf G) φ).HoldsAll J →
      Sat (reduct J) (propSepG L (setupOf φ ψ G G')) s) ∧
    (∀ (A : Type u) (J : (extV τ ℕ).Interp A) (s : ℕ → A),
      (nfOf (gOf G') (neg ψ)).HoldsAll J →
        ¬ Sat (reduct J) (propSepG L (setupOf φ ψ G G')) s) := by
  have h := propSepG_ok hL (setupOf_ok hτ hφ hφs hψ hψs G G')
    fun hP => hno ⟨G, hG, G', hG', hP⟩
  unfold Setup.IsPropSep at h
  rw [setupOf_nL, setupOf_nR, setupOf_S0] at h
  exact h

theorem interpG_syntax (hL : Builder.OK.{u} L) (hno : NoPass φ ψ) :
    (interpG L φ ψ).IsUGF1 ∧ (interpG L φ ψ).IsSentence ∧
      (interpG L φ ψ).syms ⊆ ↑(commonS φ ψ) := by
  refine disjS_ok fun θ hθ => ?_
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hθ
  refine conjS_ok fun θ' hθ' => ?_
  obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hθ'
  obtain ⟨h1, h2, h3, -, -⟩ := propSepG_runs hτ hφ hφs hψ hψs hL hno
    (Finset.mem_toList.1 hG) (Finset.mem_toList.1 hG')
  exact ⟨h1, h2, h3⟩

theorem interpG_left (hL : Builder.OK.{u} L) (hno : NoPass φ ψ) :
    Entails.{u} φ (interpG L φ ψ) := by
  intro A I s h
  obtain ⟨G, hG, hH⟩ := exists_run hτ hφs I s h
  rw [interpG, sat_disjS]
  refine ⟨_, List.mem_map.2 ⟨G, Finset.mem_toList.2 hG, rfl⟩, (sat_conjS _).2 fun θ hθ => ?_⟩
  obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hθ
  exact (propSepG_runs hτ hφ hφs hψ hψs hL hno hG (Finset.mem_toList.1 hG')).2.2.2.1
    A (intended I s) s hH

theorem interpG_right (hL : Builder.OK.{u} L) (hno : NoPass φ ψ) :
    Entails.{u} (interpG L φ ψ) ψ := by
  intro A I s h
  by_contra hψ'
  have hn : Sat I (neg ψ) s := hψ'
  obtain ⟨G', hG', hH⟩ := exists_run hτ (show (neg ψ).IsSentence from hψs) I s hn
  rw [interpG, sat_disjS] at h
  obtain ⟨θ, hθ, hsat⟩ := h
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hθ
  have := (sat_conjS _).1 hsat _ (List.mem_map.2 ⟨G', Finset.mem_toList.2 hG', rfl⟩)
  exact (propSepG_runs hτ hφ hφs hψ hψs hL hno (Finset.mem_toList.1 hG) hG').2.2.2.2
    A (intended I s) s hH this

/-- **Theorem `int:thm:cip` with the separators of `L`.** If `φ ⊨ ψ` and `L` satisfies its
contract, `interpG L φ ψ` is a UGF₁ sentence over the common symbols that is entailed by `φ` and
entails `ψ`. -/
theorem interpG_ok (hL : Builder.OK.{u} L) (h : Entails.{u} φ ψ) :
    (interpG L φ ψ).IsUGF1 ∧ (interpG L φ ψ).IsSentence ∧
      (interpG L φ ψ).syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ (interpG L φ ψ) ∧ Entails.{u} (interpG L φ ψ) ψ := by
  have hno : NoPass φ ψ := fun ⟨G, hG, G', hG', hP⟩ =>
    (entails_iff hτ hφ hφs hψ hψs).1 h G hG G' hG' hP
  obtain ⟨h1, h2, h3⟩ := interpG_syntax hτ hφ hφs hψ hψs hL hno
  refine ⟨h1, h2, fun R hR => ?_, interpG_left hτ hφ hφs hψ hψs hL hno,
    interpG_right hτ hφ hφs hψ hψs hL hno⟩
  have := h3 hR
  rw [commonS, Finset.coe_inter] at this
  exact ⟨mem_symsF.1 this.1, mem_symsF.1 this.2⟩

end Interp

/-! ### DAG-size accounting -/

section Accounting

variable {σ : Vocab} {V : Type}

/-- **One round of the accounting.** Adding the nodes of the formulas `f i` to a set `A` closed
under subformulas costs at most the nodes of a further set `X` closed under subformulas plus the
costs of the `f i` when the members of `A` and `X` cost nothing. -/
theorem dagS_step_le {A X : Finset (Fml σ V)} (hA : SubClosed A) (hX : SubClosed X) {ι : Type}
    (s : Finset ι) (f : ι → Fml σ V) {C : ℕ} (hc : ∀ i ∈ s, cost (A ∪ X) (f i) ≤ C) :
    dagS (A ∪ s.biUnion fun i => (f i).subF) ≤ dagS A + dagS X + s.card * C := by
  have h1 : dagS (A ∪ s.biUnion fun i => (f i).subF) ≤
      dagS ((A ∪ X) ∪ s.biUnion fun i => (f i).subF) := by
    refine dagS_mono ?_
    intro χ hχ
    rcases Finset.mem_union.1 hχ with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h
  have h2 := dagS_union_biUnion_le (hA.union hX) s f
  have h3 := dagS_union_le A X
  have h4 : ∑ i ∈ s, cost (A ∪ X) (f i) ≤ s.card * C := by
    refine (Finset.sum_le_card_nsmul _ _ C hc).trans ?_
    rw [Nat.nsmul_eq_mul]
  omega

end Accounting

section Nodes

variable (L : Builder τ) (S : Setup τ)

/-- The nodes of the separators of the rounds up to `i`, for the relevant pairs and every
variable of the pool. -/
noncomputable def nodesG : ℕ → Finset (Fml τ ℕ)
  | 0 => (S.pairs ×ˢ Finset.range S.w).biUnion fun q => (sepAtG L S 0 q.1 q.2).subF
  | i + 1 => nodesG i ∪
      (S.pairs ×ˢ Finset.range S.w).biUnion fun q => (sepAtG L S (i + 1) q.1 q.2).subF

variable {L S}

theorem nodesG_zero :
    nodesG L S 0 = (S.pairs ×ˢ Finset.range S.w).biUnion fun q => (sepAtG L S 0 q.1 q.2).subF :=
  rfl

theorem nodesG_succ (i : ℕ) : nodesG L S (i + 1) = nodesG L S i ∪
    (S.pairs ×ˢ Finset.range S.w).biUnion fun q => (sepAtG L S (i + 1) q.1 q.2).subF :=
  rfl

theorem subClosed_nodesG : ∀ i, SubClosed (nodesG L S i)
  | 0 => by
    rw [nodesG_zero]
    exact subClosed_biUnion _ fun q _ => subClosed_subF _
  | i + 1 => by
    rw [nodesG_succ]
    exact (subClosed_nodesG i).union (subClosed_biUnion _ fun q _ => subClosed_subF _)

theorem sepAtG_mem_nodesG {q : Pair τ} (hq : q ∈ S.pairs) {x : ℕ} (hx : x < S.w) :
    ∀ i, sepAtG L S i q x ∈ nodesG L S i
  | 0 => by
    rw [nodesG_zero]
    exact Finset.mem_biUnion.2 ⟨(q, x), Finset.mem_product.2 ⟨hq, Finset.mem_range.2 hx⟩,
      self_mem_subF _⟩
  | i + 1 => by
    rw [nodesG_succ]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(q, x),
      Finset.mem_product.2 ⟨hq, Finset.mem_range.2 hx⟩, self_mem_subF _⟩)

/-- **The DAG recurrence.** If the first round costs at most `D` and every further round adds at
most `D` to the total label size, the nodes of the first `i + 1` rounds have total label size at
most `(i + 1) D`. -/
theorem dagS_nodesG_le {D : ℕ} (h0 : dagS (nodesG L S 0) ≤ D)
    (hstep : ∀ i, dagS (nodesG L S (i + 1)) ≤ dagS (nodesG L S i) + D) :
    ∀ i, dagS (nodesG L S i) ≤ (i + 1) * D
  | 0 => by omega
  | i + 1 => by
    have h1 := dagS_nodesG_le h0 hstep i
    have h2 := hstep i
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The first round consists of the separators `diagSep`. -/
theorem dagS_nodesG_zero_le : dagS (nodesG L S 0) ≤ S.pairs.card * S.w * (S.aS + 5) := by
  rw [nodesG_zero]
  have h := dagS_union_biUnion_le (A := ∅) subClosed_empty (S.pairs ×ˢ Finset.range S.w)
    fun q => sepAtG L S 0 q.1 q.2
  rw [Finset.empty_union, dagS_empty, zero_add] at h
  refine h.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (S.aS + 5) fun q _ => ?_).trans ?_
  · exact (cost_le_size _ _).trans (size_diagSep_le q.1 q.2)
  · rw [Nat.nsmul_eq_mul, Finset.card_product, Finset.card_range]

/-- **A round of the recurrence.** If the separators of round `i + 1` cost at most `C` relative
to the earlier nodes and a set `X` closed under subformulas with total label size at most `Dx`,
then round `i + 1` adds at most `Dx + |pairs| w C`. -/
theorem dagS_nodesG_succ_le (i : ℕ) {X : Finset (Fml τ ℕ)} (hX : SubClosed X) {Dx C : ℕ}
    (hDx : dagS X ≤ Dx)
    (hC : ∀ p ∈ S.pairs, ∀ v < S.w, cost (nodesG L S i ∪ X) (sepAtG L S (i + 1) p v) ≤ C) :
    dagS (nodesG L S (i + 1)) ≤ dagS (nodesG L S i) + (Dx + S.pairs.card * S.w * C) := by
  rw [nodesG_succ]
  have := dagS_step_le (subClosed_nodesG (L := L) (S := S) i) hX (S.pairs ×ˢ Finset.range S.w)
    (fun q => sepAtG L S (i + 1) q.1 q.2) (C := C) fun q hq =>
      hC q.1 (Finset.mem_product.1 hq).1 q.2 (Finset.mem_range.1 (Finset.mem_product.1 hq).2)
  rw [Finset.card_product, Finset.card_range] at this
  have e : S.pairs.card * S.w * C = S.pairs.card * S.w * C := rfl
  omega

/-- The top part `ϑ` of equation `int:eq:sentsep` costs little once the separators of the last
round are shared. -/
theorem cost_propSepG_le (hw : 0 < S.w) {P : ℕ} (hP1 : S.piL.card ≤ P) (hP2 : S.piR.card ≤ P) :
    cost (nodesG L S S.Z0.card) (propSepG L S) ≤ P * (P * 2 + 7) + 11 := by
  have hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR,
      cost (nodesG L S S.Z0.card) (sepAtG L S S.Z0.card (π, π') 0) ≤ 1 := fun π hπ π' hπ' => by
    rw [cost_eq_zero (sepAtG_mem_nodesG (mem_pairs hπ hπ') hw S.Z0.card)]
    omega
  unfold propSepG
  split_ifs with h1 h2
  · have := cost_propSepL_le (nodesG L S S.Z0.card) hP1 hP2 (Z := S.Zs) hsep h1.choose
    simp only [Nat.reduceAdd] at this
    omega
  · have hsep' : ∀ π ∈ S.swap.piL, ∀ π' ∈ S.swap.piR, cost (nodesG L S S.Z0.card)
        ((fun (q : Pair τ) (x : ℕ) => neg (sepAtG L S S.Z0.card q.swap x)) (π, π') 0) ≤ 1 := by
      intro π hπ π' hπ'
      show cost _ (neg (sepAtG L S S.Z0.card (π', π) 0)) ≤ 1
      refine (cost_neg_le _ _).trans ?_
      rw [cost_eq_zero (sepAtG_mem_nodesG (mem_pairs (S := S) hπ' hπ) hw S.Z0.card)]
    have := cost_propSepL_le (S := S.swap) (nodesG L S S.Z0.card) hP2 hP1 (Z := swapZ S.Zs)
      (sep := fun (q : Pair τ) (x : ℕ) => neg (sepAtG L S S.Z0.card q.swap x)) hsep' h2.choose
    simp only [Nat.reduceAdd] at this
    refine (cost_neg_le _ _).trans ?_
    omega
  · exact (cost_le_size _ _).trans (by simp [size])

end Nodes

section Final

variable {L : Builder τ} {φ ψ : Fml τ ℕ}

/-- The nodes of the separators of all pairs of runs. -/
noncomputable def allNodesG (L : Builder τ) (φ ψ : Fml τ ℕ) : Finset (Fml τ ℕ) :=
  (runs φ ×ˢ runs (neg ψ)).biUnion fun GG =>
    nodesG L (setupOf φ ψ GG.1 GG.2) (setupOf φ ψ GG.1 GG.2).Z0.card

/-- **The DAG-size of the interpolant**, from bounds `D` on the nodes of the separators of one
pair of runs and `C` on the cost of its top part. -/
theorem dag_interpG_le (D C : ℕ)
    (hD : ∀ G G', dagS (nodesG L (setupOf φ ψ G G') (setupOf φ ψ G G').Z0.card) ≤ D)
    (hC : ∀ G G', cost (nodesG L (setupOf φ ψ G G') (setupOf φ ψ G G').Z0.card)
      (propSepG L (setupOf φ ψ G G')) ≤ C) :
    (interpG L φ ψ).dag ≤ 2 * ((runs φ).card * (runs (neg ψ)).card * D +
      ((runs φ).card * ((runs (neg ψ)).card * (C + 1) + 9 + 4) + 10)) := by
  have hW : SubClosed (allNodesG L φ ψ) :=
    subClosed_biUnion _ fun GG _ => subClosed_nodesG _
  have h1 := dag_le_two_dagS (interpG L φ ψ)
  have h2 : dagS (interpG L φ ψ).subF ≤ dagS (allNodesG L φ ψ ∪ (interpG L φ ψ).subF) :=
    dagS_mono Finset.subset_union_right
  have h3 := dagS_union_subF_le (interpG L φ ψ) hW
  have h4 : dagS (allNodesG L φ ψ) ≤ (runs φ).card * (runs (neg ψ)).card * D := by
    refine (dagS_biUnion_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ D fun GG _ => hD GG.1 GG.2).trans ?_
    rw [Nat.nsmul_eq_mul, Finset.card_product]
  have h5 : cost (allNodesG L φ ψ) (interpG L φ ψ) ≤
      (runs φ).card * ((runs (neg ψ)).card * (C + 1) + 9 + 4) + 10 := by
    unfold interpG
    refine (cost_disjS_le _ 0 _ ((runs (neg ψ)).card * (C + 1) + 9) fun χ hχ => ?_).trans ?_
    · obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hχ
      refine (cost_conjS_le _ 0 _ C fun χ hχ => ?_).trans ?_
      · obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hχ
        have hsub : nodesG L (setupOf φ ψ G G') (setupOf φ ψ G G').Z0.card ⊆
            allNodesG L φ ψ := by
          intro χ hχ
          unfold allNodesG
          exact Finset.mem_biUnion.2 ⟨(G, G'), Finset.mem_product.2 ⟨Finset.mem_toList.1 hG,
            Finset.mem_toList.1 hG'⟩, hχ⟩
        exact (cost_anti hsub _).trans (hC G G')
      · rw [List.length_map, Finset.length_toList]
    · rw [List.length_map, Finset.length_toList]
  omega

end Final

end UGF1

end OpenProblems
