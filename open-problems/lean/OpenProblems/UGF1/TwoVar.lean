import OpenProblems.UGF1.WidthBound
import Dissertation.UGF1.Lower

/-!
# 005: two-variable interpolants

**Corollary `int:cor:width` of 005, the two-variable case**: for entailments between sentences of
the two-variable guarded fragment `GF²`, the construction gives `GF²` interpolants of DAG-size
`2^(n^O(1))`, even with relation symbols of unbounded arity used with repeated variables.

A `GF²` sentence is a guarded sentence all of whose variables, free or bound, are among `0` and
`1` (`Fml.vars ⊆ {0, 1}`); as in the preliminaries of 005, vacuous quantifiers are deleted, so every
quantifier block is assumed nonempty.

* `isUGF1_of_twoVar`: such a sentence is in UGF₁ (005 calls UGF₁ a polyadic generalization of
  `GF²`): with two variables every subformula is a Boolean combination of relative atoms for its
  free variables, and a nonempty block binds one of the two variables.
* `guardWidth_two`: in such a sentence every guard has at most two variables, so Corollary
  `int:cor:width` applies with `b = 2`.
* `vars_sepAtG`, `vars_propSepG`, `vars_interpG`: every variable of the separators and of the
  interpolant `interpG leftSepW φ ψ` is a variable of the pool `0, …, w - 1`. For two-variable
  input the pool has at most two variables (`w_setupOf_le_width`): this is the proof's remark that
  the witnessing blocks introduce at most one variable besides the free one, with the variables
  `x, y` alternating (the pool positions `xv w v j`).
* `twoVar_interpolant`: **Corollary `int:cor:width` for `GF²`**: the interpolant is a UGF₁
  sentence over the common symbols with all variables among `0, 1`, of DAG-size at most
  `2^(220 · 27 · (|φ| + |ψ| + 4)²)`.
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml Dissertation.UGF.Setup

open scoped Classical

namespace UGF1

/-! ### Variables of formulas -/

section Vars

variable {σ : Vocab} {X : Finset ℕ}

theorem varsG_rel {R : σ.Sym} {xs : Fin (σ.arity R) → ℕ} (h : ∀ i, xs i ∈ X) :
    (rel R xs : Fml σ ℕ).vars ⊆ X := by
  intro z hz
  simp only [Fml.vars, Finset.mem_image] at hz
  obtain ⟨i, -, rfl⟩ := hz
  exact h i

theorem varsG_eq {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) : (eq x y : Fml σ ℕ).vars ⊆ X := by
  intro z hz
  simp only [Fml.vars, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

theorem varsG_neg {φ : Fml σ ℕ} (h : φ.vars ⊆ X) : (neg φ).vars ⊆ X := h

theorem varsG_conj {φ ψ : Fml σ ℕ} (h1 : φ.vars ⊆ X) (h2 : ψ.vars ⊆ X) :
    (conj φ ψ).vars ⊆ X := Finset.union_subset h1 h2

theorem varsG_ex {ys : Finset ℕ} {φ : Fml σ ℕ} (hys : ys ⊆ X) (h : φ.vars ⊆ X) :
    (ex ys φ).vars ⊆ X := Finset.union_subset hys h

theorem varsG_disj {φ ψ : Fml σ ℕ} (h1 : φ.vars ⊆ X) (h2 : ψ.vars ⊆ X) :
    (disj φ ψ).vars ⊆ X := Finset.union_subset h1 h2

theorem varsG_bigConj {e : Fml σ ℕ} (he : e.vars ⊆ X) :
    ∀ l : List (Fml σ ℕ), (∀ φ ∈ l, φ.vars ⊆ X) → (bigConj e l).vars ⊆ X
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => Finset.union_subset (h φ (List.mem_cons_self ..))
      (varsG_bigConj he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

theorem varsG_bigDisj {e : Fml σ ℕ} (he : e.vars ⊆ X) :
    ∀ l : List (Fml σ ℕ), (∀ φ ∈ l, φ.vars ⊆ X) → (bigDisj e l).vars ⊆ X
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => varsG_disj (h φ (List.mem_cons_self ..))
      (varsG_bigDisj he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

theorem varsG_conjL {x : ℕ} (hx : x ∈ X) {l : List (Fml σ ℕ)} (h : ∀ φ ∈ l, φ.vars ⊆ X) :
    (conjL x l).vars ⊆ X := varsG_bigConj (varsG_eq hx hx) l h

theorem varsG_disjL {x : ℕ} (hx : x ∈ X) {l : List (Fml σ ℕ)} (h : ∀ φ ∈ l, φ.vars ⊆ X) :
    (disjL x l).vars ⊆ X := varsG_bigDisj (varsG_neg (varsG_eq hx hx)) l h

theorem varsG_exU {x : ℕ} (hx : x ∈ X) {φ : Fml σ ℕ} (h : φ.vars ⊆ X) : (exU x φ).vars ⊆ X :=
  varsG_ex (Finset.singleton_subset_iff.2 hx) (varsG_conj (varsG_eq hx hx) h)

theorem varsG_topS {x : ℕ} (hx : x ∈ X) : (topS x : Fml σ ℕ).vars ⊆ X :=
  varsG_exU hx (varsG_eq hx hx)

theorem varsG_conjS {x : ℕ} (hx : x ∈ X) {l : List (Fml σ ℕ)} (h : ∀ φ ∈ l, φ.vars ⊆ X) :
    (conjS x l).vars ⊆ X := varsG_bigConj (varsG_topS hx) l h

theorem varsG_disjS {x : ℕ} (hx : x ∈ X) {l : List (Fml σ ℕ)} (h : ∀ φ ∈ l, φ.vars ⊆ X) :
    (disjS x l).vars ⊆ X := varsG_bigDisj (varsG_neg (varsG_topS hx)) l h

theorem freeVars_subset_vars : ∀ φ : Fml σ ℕ, φ.freeVars ⊆ φ.vars
  | rel _ _ => le_rfl
  | eq _ _ => le_rfl
  | neg φ => freeVars_subset_vars φ
  | conj φ ψ => Finset.union_subset_union (freeVars_subset_vars φ) (freeVars_subset_vars ψ)
  | ex _ φ => Finset.sdiff_subset.trans ((freeVars_subset_vars φ).trans Finset.subset_union_right)

theorem vars_subset_of_mem_sub : ∀ {φ χ : Fml σ ℕ}, χ ∈ φ.sub → χ.vars ⊆ φ.vars
  | rel R xs, χ, h => by
    simp only [sub, Set.mem_singleton_iff] at h
    subst h
    exact le_rfl
  | eq x y, χ, h => by
    simp only [sub, Set.mem_singleton_iff] at h
    subst h
    exact le_rfl
  | neg φ, χ, h => by
    rcases h with h | h
    · subst h
      exact le_rfl
    · exact vars_subset_of_mem_sub (φ := φ) h
  | conj φ ψ, χ, h => by
    rcases h with h | h | h
    · subst h
      exact le_rfl
    · exact (vars_subset_of_mem_sub (φ := φ) h).trans Finset.subset_union_left
    · exact (vars_subset_of_mem_sub (φ := ψ) h).trans Finset.subset_union_right
  | ex ys φ, χ, h => by
    rcases h with h | h
    · subst h
      exact le_rfl
    · exact (vars_subset_of_mem_sub (φ := φ) h).trans Finset.subset_union_right

/-- In a formula with variables among `0, 1` every guard has at most two variables. -/
theorem guardWidth_two {φ : Fml σ ℕ} (h : φ.vars ⊆ {0, 1}) : GuardWidth 2 φ := by
  intro ys α ψ hsub
  have hα : α ∈ φ.sub := sub_trans hsub (sub_trans mem_sub_body.1
    (Set.mem_insert_of_mem _ (Or.inl (self_mem_sub α))))
  exact (Finset.card_le_card (((freeVars_subset_vars α).trans
    (vars_subset_of_mem_sub hα)).trans h)).trans Finset.card_le_two

end Vars

/-! ### `GF²` is contained in UGF₁ -/

section TwoVarGF

variable {σ : Vocab}

/-- With at most two variables in total, a relative atom for `X` is one for every larger `X'`. -/
theorem relAtom_two {X X' : Finset ℕ} (hX : X ⊆ X') (hX' : X' ⊆ {0, 1}) {ψ : Fml σ ℕ}
    (h : RelAtom X ψ) : RelAtom X' ψ := by
  obtain ⟨hgf, h⟩ := h
  refine ⟨hgf, ?_⟩
  have hfv : ψ.freeVars = X → ψ.freeVars = ∅ ∨ (∃ x ∈ X', ψ.freeVars = {x}) ∨ X = X' := by
    intro he
    by_cases hXX : X = X'
    · exact Or.inr (Or.inr hXX)
    · have h1 : X.card < X'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hX, hXX⟩)
      have h2 : X'.card ≤ 2 := (Finset.card_le_card hX').trans Finset.card_le_two
      rcases fv_cases_of_card_le_one (show ψ.freeVars.card ≤ 1 by rw [he]; omega) with
        h0 | ⟨x, hx, hx'⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨x, hX (he ▸ hx), hx'⟩)
  rcases h with h | ⟨x, hx, hx'⟩ | ⟨x, y, hx, hy, rfl⟩ | h | ⟨zs, α, χ, rfl, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨x, hX hx, hx'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, y, hX hx, hX hy, rfl⟩))
  · cases ψ with
    | rel R xs =>
      have he : (rel R xs : Fml σ ℕ).freeVars = X := h
      rcases hfv he with h0 | h1 | hXX
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hXX ▸ h))))
    | eq _ _ => exact absurd h (by simp [IsXAtom])
    | neg _ => exact absurd h (by simp [IsXAtom])
    | conj _ _ => exact absurd h (by simp [IsXAtom])
    | ex _ _ => exact absurd h (by simp [IsXAtom])
  · rcases hfv he with h0 | h1 | hXX
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨zs, α, χ, rfl, hXX ▸ he⟩)))

/-- A guarded formula with variables among `0, 1` is a Boolean combination of relative atoms
for its free variables. -/
theorem boolComb_two :
    ∀ θ : Fml σ ℕ, θ.IsGF → θ.vars ⊆ {0, 1} → BoolComb (RelAtom θ.freeVars) θ
  | rel R xs, hgf, _ => .base ⟨hgf, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | eq x y, hgf, _ =>
    .base ⟨hgf, Or.inr (Or.inr (Or.inl ⟨x, y, by simp [freeVars], by simp [freeVars], rfl⟩))⟩
  | neg θ, hgf, hv => .neg (boolComb_two θ (by cases hgf; assumption) hv)
  | conj θ₁ θ₂, hgf, hv => by
    have ⟨h1, h2⟩ : θ₁.IsGF ∧ θ₂.IsGF := by cases hgf; constructor <;> assumption
    have hv1 : θ₁.vars ⊆ {0, 1} := Finset.subset_union_left.trans hv
    have hv2 : θ₂.vars ⊆ {0, 1} := Finset.subset_union_right.trans hv
    have hX : (conj θ₁ θ₂).freeVars ⊆ {0, 1} := (freeVars_subset_vars _).trans hv
    exact .conj ((boolComb_two θ₁ h1 hv1).mono fun ψ hψ =>
        relAtom_two Finset.subset_union_left hX hψ)
      ((boolComb_two θ₂ h2 hv2).mono fun ψ hψ => relAtom_two Finset.subset_union_right hX hψ)
  | ex ys χ, hgf, _ => by
    refine .base ⟨hgf, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    cases hgf with
    | ex _ _ _ _ => exact ⟨ys, _, _, rfl, rfl⟩

/-- **`GF²` sentences are UGF₁ sentences.** A guarded formula whose variables are among `0, 1`
and whose quantifier blocks are not vacuous is in UGF₁. -/
theorem isUGF1_of_twoVar {φ : Fml σ ℕ} (hgf : φ.IsGF) (hv : φ.vars ⊆ {0, 1})
    (hne : ∀ ys χ, ex ys χ ∈ φ.sub → ys.Nonempty) : φ.IsUGF1 := by
  refine ⟨⟨hgf, fun ψ hψ => boolComb_two ψ (hgf.of_mem_sub hψ)
    ((vars_subset_of_mem_sub hψ).trans hv)⟩, fun ys χ hsub => ?_⟩
  have hgf' : (ex ys χ).IsGF := hgf.of_mem_sub hsub
  have hv' : (ex ys χ).vars ⊆ {0, 1} := (vars_subset_of_mem_sub hsub).trans hv
  obtain ⟨y, hy⟩ := hne ys χ hsub
  cases hgf' with
  | @ex _ α ψ _ _ hψα hys =>
    have hvα : ∀ z ∈ α.freeVars, z ∈ ({0, 1} : Finset ℕ) := fun z hz =>
      hv' (Finset.mem_union_right _ (Finset.mem_union_left _ (freeVars_subset_vars α hz)))
    have h1 : (ex ys (conj α ψ)).freeVars ⊆ ({0, 1} : Finset ℕ).erase y := by
      intro z hz
      simp only [freeVars, Finset.mem_sdiff, Finset.mem_union] at hz
      obtain ⟨hz1, hz2⟩ := hz
      have hzα : z ∈ α.freeVars := hz1.elim id (fun h => hψα h)
      exact Finset.mem_erase.2 ⟨fun h => hz2 (h ▸ hy), hvα z hzα⟩
    have h2 : (({0, 1} : Finset ℕ).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (hvα y (hys hy)), Finset.card_pair (by omega)]
    exact (Finset.card_le_card h1).trans h2.le

end TwoVarGF

/-! ### The variables of the separators -/

section SetupVars

variable {τ : Vocab} {S : Setup τ}

theorem vars_diagSep (p : Pair τ) {v : ℕ} (hv : v < S.w) :
    (S.diagSep p v).vars ⊆ Finset.range S.w := by
  have hv' : v ∈ Finset.range S.w := Finset.mem_range.2 hv
  unfold diagSep
  split_ifs
  · exact varsG_rel fun _ => hv'
  · exact varsG_neg (varsG_rel fun _ => hv')
  · exact varsG_eq hv' hv'

theorem vars_Dsep {X : Finset ℕ} {Z : Finset (Pair τ)} {sep : SepFam τ}
    {π : Finset (extV τ ℕ).Sym} {x : ℕ} (hx : x ∈ X) (h : ∀ π', (sep (π, π') x).vars ⊆ X) :
    (S.Dsep Z sep π x).vars ⊆ X := by
  unfold Dsep
  exact varsG_conjL hx fun φ hφ => by
    obtain ⟨π', -, rfl⟩ := List.mem_map.1 hφ
    exact h π'

theorem vars_Hsep {X : Finset ℕ} {Z : Finset (Pair τ)} {sep : SepFam τ} (h0 : 0 ∈ X)
    (h : ∀ π π', (sep (π, π') 0).vars ⊆ X) : (S.Hsep Z sep).vars ⊆ X := by
  unfold Hsep
  exact varsG_disjS h0 fun φ hφ => by
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hφ
    exact varsG_exU h0 (vars_Dsep h0 fun π' => h π π')

theorem vars_thetaW {Z : Finset (Pair τ)} {sep : SepFam τ}
    (hsep : ∀ q, ∀ x < S.w, (sep q x).vars ⊆ Finset.range S.w) {κ : Key τ}
    (hk : κ.1 + 1 ≤ S.w) {v : ℕ} (hv : v < S.w) :
    (thetaW S Z sep κ v).vars ⊆ Finset.range S.w := by
  obtain ⟨k, c, ty⟩ := κ
  have hxv : ∀ j : Fin (k + 1), xv S.w v j ∈ Finset.range S.w :=
    fun j => Finset.mem_range.2 (xv_lt hv hk j)
  have hv' : v ∈ Finset.range S.w := Finset.mem_range.2 hv
  refine varsG_ex ?_ (varsG_conj ?_ ?_)
  · intro y hy
    unfold ysK at hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact hxv j
  · unfold gamK
    split_ifs with h
    · exact varsG_rel fun i => hxv _
    · exact varsG_eq hv' hv'
  · unfold bodyW
    refine varsG_conjL hv' fun φ hφ => ?_
    simp only [List.mem_append] at hφ
    rcases hφ with (hφ | hφ) | hφ
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
      unfold litK
      split_ifs
      · exact varsG_rel fun i => hxv _
      · exact varsG_neg (varsG_rel fun i => hxv _)
    · unfold dist at hφ
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
      exact varsG_neg (varsG_eq (hxv _) (hxv _))
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      exact vars_Dsep (hxv j) fun π' => hsep _ _ (xv_lt hv hk j)

theorem vars_leftSepW {Z : Finset (Pair τ)} {sep : SepFam τ} (hw : 0 < S.w)
    (hsep : ∀ q, ∀ x < S.w, (sep q x).vars ⊆ Finset.range S.w) (p : Pair τ) {v : ℕ}
    (hv : v < S.w) : (leftSepW S Z sep p v).vars ⊆ Finset.range S.w := by
  have hv' : v ∈ Finset.range S.w := Finset.mem_range.2 hv
  have h0 : 0 ∈ Finset.range S.w := Finset.mem_range.2 hw
  show (if h : S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v (((visW S h.choose p.1).image (keyW S)).toList.map
      fun κ => thetaW S Z sep κ v)) else eq v v).vars ⊆ _
  split_ifs with hd
  · refine varsG_disj (vars_Hsep h0 fun π π' => hsep _ 0 hw) (varsG_disjL hv' fun φ hφ => ?_)
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hφ
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hκ)
    exact vars_thetaW hsep (κ := keyW S T) (mem_visW.1 hT).1.1 hv
  · exact varsG_eq hv' hv'

/-- **The separators use only the variables of the pool.** -/
theorem vars_sepAtG (hw : 0 < S.w) :
    ∀ i p, ∀ v < S.w, (sepAtG leftSepW S i p v).vars ⊆ Finset.range S.w
  | 0, p, _, hv => vars_diagSep p hv
  | i + 1, p, v, hv => by
    by_cases h1 : p ∈ S.Zr i
    · by_cases h2 : S.leftDef (S.Zr i) p
      · rw [sepAtG_succ_of_left h1 h2]
        exact vars_leftSepW hw (fun q x hx => vars_sepAtG hw i q x hx) p hv
      · rw [sepAtG_succ_of_right h1 h2]
        exact varsG_neg (vars_leftSepW (S := S.swap) hw
          (fun q x hx => varsG_neg (vars_sepAtG hw i q.swap x hx)) p.swap hv)
    · rw [sepAtG_succ_of_not_mem h1]
      exact vars_sepAtG hw i p v hv

theorem vars_propSepL {Z : Finset (Pair τ)} {sep : SepFam τ} (hw : 0 < S.w)
    (hsep : ∀ q, (sep q 0).vars ⊆ Finset.range S.w) (t : TReq (extV τ ℕ) ℕ) :
    (S.propSepL Z sep t).vars ⊆ Finset.range S.w := by
  have h0 : 0 ∈ Finset.range S.w := Finset.mem_range.2 hw
  unfold propSepL
  refine varsG_exU h0 (varsG_disjL h0 fun φ hφ => ?_)
  obtain ⟨π, -, rfl⟩ := List.mem_map.1 hφ
  exact vars_Dsep h0 fun π' => hsep _

theorem vars_propSepG (hw : 0 < S.w) : (propSepG leftSepW S).vars ⊆ Finset.range S.w := by
  by_cases h : ∃ t ∈ S.nL.T, ¬ ∃ p ∈ S.Zs, Sat (tI (oneT p.1)) t.lam fun _ => 0
  · have e : propSepG leftSepW S =
        S.propSepL S.Zs (sepAtG leftSepW S S.Z0.card) h.choose := dif_pos h
    rw [e]
    exact vars_propSepL hw (fun q => vars_sepAtG hw S.Z0.card q 0 hw) _
  · by_cases h' : ∃ t ∈ S.nR.T, ¬ ∃ p ∈ S.Zs, Sat (tI (oneT p.2)) t.lam fun _ => 0
    · have e : propSepG leftSepW S = neg (S.swap.propSepL (swapZ S.Zs)
          (fun q x => neg (sepAtG leftSepW S S.Z0.card q.swap x)) h'.choose) := by
        rw [propSepG, dif_neg h, dif_pos h']
      rw [e]
      exact varsG_neg (vars_propSepL (S := S.swap) (Z := swapZ S.Zs)
        (sep := fun q x => neg (sepAtG leftSepW S S.Z0.card q.swap x)) hw
        (fun q => varsG_neg (vars_sepAtG hw S.Z0.card q.swap 0 hw)) h'.choose)
    · have e : propSepG leftSepW S = eq 0 0 := by
        rw [propSepG, dif_neg h, dif_neg h']
      rw [e]
      exact varsG_eq (Finset.mem_range.2 hw) (Finset.mem_range.2 hw)

/-- **The interpolant uses only the variables of the pools.** -/
theorem vars_interpG {φ ψ : Fml τ ℕ} {W : ℕ} (hW : 1 ≤ W)
    (h : ∀ G G', (setupOf φ ψ G G').w ≤ W) :
    (interpG leftSepW φ ψ).vars ⊆ Finset.range W := by
  have h0 : 0 ∈ Finset.range W := Finset.mem_range.2 hW
  unfold interpG
  refine varsG_disjS h0 fun θ hθ => ?_
  obtain ⟨G, -, rfl⟩ := List.mem_map.1 hθ
  refine varsG_conjS h0 fun θ' hθ' => ?_
  obtain ⟨G', -, rfl⟩ := List.mem_map.1 hθ'
  exact (vars_propSepG (w_setupOf_pos G G')).trans (Finset.range_subset_range.2 (h G G'))

end SetupVars

section Main

variable {τ : Vocab} {φ ψ : Fml τ ℕ}

/-- **005, Corollary `int:cor:width` for `GF²`.** Let `φ ⊨ ψ`, where `φ` and `ψ` are sentences of
the guarded fragment all of whose variables are among `0, 1` and whose quantifier blocks are not
vacuous. The arities are not bounded and atoms may repeat variables. Then `interpG leftSepW φ ψ`
is a UGF₁ (in particular guarded) sentence with all variables among `0, 1`, it is an interpolant
over the common symbols, and its DAG-size is at most `2 ^ (220 · 27 · (|φ| + |ψ| + 4)²)`. -/
theorem twoVar_interpolant (hτ : ∀ R, 0 < τ.arity R) (hφ : φ.IsGF) (hφs : φ.IsSentence)
    (hφv : φ.vars ⊆ {0, 1}) (hφne : ∀ ys χ, ex ys χ ∈ φ.sub → ys.Nonempty) (hψ : ψ.IsGF)
    (hψs : ψ.IsSentence) (hψv : ψ.vars ⊆ {0, 1}) (hψne : ∀ ys χ, ex ys χ ∈ ψ.sub → ys.Nonempty)
    (h : Entails.{u} φ ψ) :
    (interpG leftSepW φ ψ).IsUGF1 ∧ (interpG leftSepW φ ψ).IsSentence ∧
      (interpG leftSepW φ ψ).vars ⊆ {0, 1} ∧
      (interpG leftSepW φ ψ).syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ (interpG leftSepW φ ψ) ∧ Entails.{u} (interpG leftSepW φ ψ) ψ ∧
      (interpG leftSepW φ ψ).dag ≤ 2 ^ (220 * (27 * (φ.size + ψ.size + 4) ^ 2)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    width_interpolant hτ (isUGF1_of_twoVar hφ hφv hφne) hφs (isUGF1_of_twoVar hψ hψv hψne) hψs
      (guardWidth_two hφv) (guardWidth_two hψv) h
  have hv : (interpG leftSepW φ ψ).vars ⊆ Finset.range 2 :=
    vars_interpG (by omega) fun G G' =>
      w_setupOf_le_width (guardWidth_two hφv) (guardWidth_two hψv) G G'
  refine ⟨h1, h2, hv.trans fun x hx => ?_, h3, h4, h5, ?_⟩
  · rw [Finset.mem_range] at hx
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have e : (2 + 1) ^ (2 + 1) = 27 := by norm_num
    rw [e] at h6
    exact h6

end Main

end UGF1

end OpenProblems
