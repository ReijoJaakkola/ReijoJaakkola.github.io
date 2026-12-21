import Dissertation.UGF.NormalForm.Defs

/-!
# Uniform quantifier-free formulas see only exact supports

FoSSaCS Remark 1 and manuscript 004 (§"Normal form and exact supports") rely on one fact. Take a
uniform quantifier-free formula with variable set `X`. Its truth under an assignment depends only on
three things: the equalities among the variables, the one-types of their values, and the relational
table on the *exact* set of values of `X`.

* `UAtom X`: the atoms allowed, namely `x = y` with `x, y ∈ X`, relational atoms whose variable set is
  `X`, and relational atoms in a single variable of `X`.
* `atomsSat_of_boolComb`: a quantifier-free Boolean combination of relative `X`-atoms has only
  such atoms. This needs positive arities.
* `sat_iff_of_similar`: truth transfers between assignments that agree on that data.
* `NFMatrices`: the conjuncts of a strong normal form are uniform in this sense, which follows from
  Definition 3.

**Not yet author-audited.**
-/

universe u v

namespace Dissertation

namespace UGF

open Fml

variable {τ : Vocab} {V : Type}

/-- Every atom of a formula satisfies `P`. -/
def Fml.AtomsSat (P : Fml τ V → Prop) : Fml τ V → Prop
  | rel R xs => P (rel R xs)
  | eq x y => P (eq x y)
  | neg φ => φ.AtomsSat P
  | conj φ ψ => φ.AtomsSat P ∧ ψ.AtomsSat P
  | ex _ φ => φ.AtomsSat P

/-- The relation symbols occurring in a formula. -/
def Fml.syms : Fml τ V → Set τ.Sym
  | rel R _ => {R}
  | eq _ _ => ∅
  | neg φ => φ.syms
  | conj φ ψ => φ.syms ∪ ψ.syms
  | ex _ φ => φ.syms

theorem Fml.syms_subset_of_mem_sub {φ ψ : Fml τ V} (h : ψ ∈ φ.sub) : ψ.syms ⊆ φ.syms := by
  induction φ with
  | rel R xs => simp only [sub, Set.mem_singleton_iff] at h; subst h; exact le_rfl
  | eq x y => simp only [sub, Set.mem_singleton_iff] at h; subst h; exact le_rfl
  | neg φ ih =>
    rcases h with rfl | h
    · exact le_rfl
    · exact ih h
  | conj φ₁ φ₂ ih₁ ih₂ =>
    rcases h with rfl | h | h
    · exact le_rfl
    · exact (ih₁ h).trans Set.subset_union_left
    · exact (ih₂ h).trans Set.subset_union_right
  | ex ys φ ih =>
    rcases h with rfl | h
    · exact le_rfl
    · exact ih h

theorem Fml.sub_trans {φ ψ χ : Fml τ V} (h₁ : ψ ∈ φ.sub) (h₂ : χ ∈ ψ.sub) : χ ∈ φ.sub := by
  induction φ with
  | rel R xs => simp only [sub, Set.mem_singleton_iff] at h₁; subst h₁; exact h₂
  | eq x y => simp only [sub, Set.mem_singleton_iff] at h₁; subst h₁; exact h₂
  | neg φ ih =>
    rcases h₁ with rfl | h₁
    · exact h₂
    · exact Or.inr (ih h₁)
  | conj φ₁ φ₂ ih₁ ih₂ =>
    rcases h₁ with rfl | h₁ | h₁
    · exact h₂
    · exact Or.inr (Or.inl (ih₁ h₁))
    · exact Or.inr (Or.inr (ih₂ h₁))
  | ex ys φ ih =>
    rcases h₁ with rfl | h₁
    · exact h₂
    · exact Or.inr (ih h₁)

variable [DecidableEq V]

theorem Fml.IsAtomic.isGF {α : Fml τ V} (h : α.IsAtomic) : α.IsGF := by
  cases α with
  | rel R xs => exact .rel R xs
  | eq x y => exact .eq x y
  | _ => simp [IsAtomic] at h

theorem Fml.IsAtomic.sub_eq {α ψ : Fml τ V} (h : α.IsAtomic) (hψ : ψ ∈ α.sub) : ψ = α := by
  cases α with
  | rel R xs => simpa [sub] using hψ
  | eq x y => simpa [sub] using hψ
  | _ => simp [IsAtomic] at h

theorem NF.mem_conjuncts_T {n : NF τ V} {t : TReq τ V} (ht : t ∈ n.T) :
    t.toFml ∈ n.conjuncts := by
  simp only [NF.conjuncts, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨t, ht, rfl⟩)

theorem NF.mem_conjuncts_I {n : NF τ V} {r : ExReq τ V} (hr : r ∈ n.I) :
    r.toFml ∈ n.conjuncts := by
  simp only [NF.conjuncts, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨r, hr, rfl⟩)

theorem NF.mem_conjuncts_J {n : NF τ V} {r : UnReq τ V} (hr : r ∈ n.J) :
    r.toFml ∈ n.conjuncts := by
  simp only [NF.conjuncts, List.mem_append, List.mem_map]
  exact Or.inr ⟨r, hr, rfl⟩

theorem Fml.IsGF.of_mem_sub {φ ψ : Fml τ V} (hφ : φ.IsGF) (h : ψ ∈ φ.sub) : ψ.IsGF := by
  induction hφ with
  | rel R xs => simp only [sub, Set.mem_singleton_iff] at h; subst h; exact .rel R xs
  | eq x y => simp only [sub, Set.mem_singleton_iff] at h; subst h; exact .eq x y
  | neg hφ ih =>
    rcases h with rfl | h
    · exact .neg hφ
    · exact ih h
  | conj h₁ h₂ ih₁ ih₂ =>
    rcases h with rfl | h | h
    · exact .conj h₁ h₂
    · exact ih₁ h
    · exact ih₂ h
  | @ex ys α χ hα hχ hfv hys ih =>
    rcases h with rfl | rfl | h | h
    · exact .ex hα hχ hfv hys
    · exact .conj hα.isGF hχ
    · rw [hα.sub_eq h]; exact hα.isGF
    · exact ih h

theorem Fml.IsUniform.of_mem_sub {φ ψ : Fml τ V} (hφ : φ.IsUniform) (h : ψ ∈ φ.sub) :
    ψ.IsUniform := fun χ hχ => hφ χ (sub_trans h hχ)

/-- Uniform atoms over `X`. -/
def UAtom (X : Finset V) : Fml τ V → Prop
  | rel _ xs => Finset.univ.image xs = X ∨ ∃ x ∈ X, Finset.univ.image xs = {x}
  | eq x y => x ∈ X ∧ y ∈ X
  | _ => False

theorem freeVars_nonempty_of_qf (hτ : ∀ R, 0 < τ.arity R) :
    ∀ {χ : Fml τ V}, χ.IsQF → χ.freeVars.Nonempty
  | rel R xs, _ => ⟨xs ⟨0, hτ R⟩, by simp [freeVars]⟩
  | eq x y, _ => ⟨x, by simp [freeVars]⟩
  | neg χ, h => freeVars_nonempty_of_qf hτ (χ := χ) h
  | conj χ ψ, h => (freeVars_nonempty_of_qf hτ (χ := χ) h.1).mono (by simp [freeVars])
  | ex _ _, h => absurd h (by simp [IsQF])

/-- A quantifier-free formula in one variable `x ∈ X` has only uniform atoms over `X`. -/
theorem atomsSat_of_subset_singleton (hτ : ∀ R, 0 < τ.arity R) {X : Finset V} {x : V}
    (hx : x ∈ X) : ∀ {χ : Fml τ V}, χ.IsQF → χ.freeVars ⊆ {x} → χ.AtomsSat (UAtom X)
  | rel R xs, _, h => by
    refine Or.inr ⟨x, hx, ?_⟩
    apply Finset.Subset.antisymm h
    intro y hy
    rw [Finset.mem_singleton.1 hy]
    have : xs ⟨0, hτ R⟩ ∈ ({x} : Finset V) := h (by simp [freeVars])
    rw [Finset.mem_singleton] at this
    rw [← this]
    exact Finset.mem_image_of_mem xs (Finset.mem_univ _)
  | eq a b, _, h => by
    have ha : a ∈ ({x} : Finset V) := h (by simp [freeVars])
    have hb : b ∈ ({x} : Finset V) := h (by simp [freeVars])
    rw [Finset.mem_singleton] at ha hb
    subst ha
    subst hb
    exact ⟨hx, hx⟩
  | neg χ, hq, h => atomsSat_of_subset_singleton hτ hx (χ := χ) hq h
  | conj χ ψ, hq, h => by
    simp only [freeVars, Finset.union_subset_iff] at h
    exact ⟨atomsSat_of_subset_singleton hτ hx hq.1 h.1,
      atomsSat_of_subset_singleton hτ hx hq.2 h.2⟩
  | ex _ _, hq, _ => absurd hq (by simp [IsQF])

/-- A quantifier-free Boolean combination of relative `X`-atoms has only uniform atoms. -/
theorem atomsSat_of_boolComb (hτ : ∀ R, 0 < τ.arity R) {X : Finset V} {χ : Fml τ V}
    (h : BoolComb (RelAtom X) χ) (hq : χ.IsQF) : χ.AtomsSat (UAtom X) := by
  induction h with
  | @base ψ hψ =>
    obtain ⟨-, h1 | ⟨x, hx, h2⟩ | ⟨x, y, hx, hy, h3⟩ | h4 | ⟨zs, α, ξ, h5, -⟩⟩ := hψ
    · exact absurd h1 (freeVars_nonempty_of_qf hτ hq).ne_empty
    · exact atomsSat_of_subset_singleton hτ hx hq h2.le
    · subst h3
      exact ⟨hx, hy⟩
    · cases ψ <;> simp_all [IsXAtom, AtomsSat, UAtom]
    · subst h5
      exact absurd hq (by simp [IsQF])
  | neg _ ih => exact ih hq
  | conj _ _ ih₁ ih₂ => exact ⟨ih₁ hq.1, ih₂ hq.2⟩

/-- An atom whose free variables are exactly `X` is a uniform atom over `X`. -/
theorem atomsSat_of_atomic {X : Finset V} {α : Fml τ V} (hα : α.IsAtomic)
    (hX : α.freeVars = X) : α.AtomsSat (UAtom X) := by
  cases α with
  | rel R xs => exact Or.inl hX
  | eq x y =>
    simp only [freeVars] at hX
    subst hX
    simp [AtomsSat, UAtom]
  | _ => simp [IsAtomic] at hα

/-! ### Transfer -/

/-- `(I, s)` and `(J, s')` agree, for symbols in `S`, on everything a uniform quantifier-free formula
over `X` can see. That is: equalities among `X`; atoms whose variable set is `X`, i.e. the table on
the exact support; and atoms in one variable of `X`, i.e. one-types. -/
def Similar (S : Set τ.Sym) (X : Finset V) {A : Type u} {B : Type v} (I : τ.Interp A)
    (s : V → A) (J : τ.Interp B) (s' : V → B) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, (s x = s y ↔ s' x = s' y)) ∧
    ∀ R ∈ S, ∀ xs : Fin (τ.arity R) → V,
      (Finset.univ.image xs = X ∨ ∃ x ∈ X, Finset.univ.image xs = {x}) →
        (I R (s ∘ xs) ↔ J R (s' ∘ xs))

theorem sat_iff_of_similar {S : Set τ.Sym} {X : Finset V} {A : Type u} {B : Type v}
    {I : τ.Interp A} {s : V → A} {J : τ.Interp B} {s' : V → B} (h : Similar S X I s J s') :
    ∀ {χ : Fml τ V}, χ.IsQF → χ.AtomsSat (UAtom X) → χ.syms ⊆ S → (Sat I χ s ↔ Sat J χ s')
  | rel R xs, _, hu, hS => h.2 R (hS rfl) xs hu
  | eq x y, _, hu, _ => h.1 x hu.1 y hu.2
  | neg χ, hq, hu, hS => by
    simp only [sat_neg]
    rw [sat_iff_of_similar h (χ := χ) hq hu hS]
  | conj χ ψ, hq, hu, hS => by
    simp only [sat_conj]
    rw [sat_iff_of_similar h hq.1 hu.1 (fun R hR => hS (Or.inl hR)),
      sat_iff_of_similar h hq.2 hu.2 (fun R hR => hS (Or.inr hR))]
  | ex _ _, hq, _, _ => absurd hq (by simp [IsQF])

/-- Similarity is inherited by subsets of variables (when the smaller set has the same table). -/
theorem Similar.symm {S : Set τ.Sym} {X : Finset V} {A : Type u} {B : Type v}
    {I : τ.Interp A} {s : V → A} {J : τ.Interp B} {s' : V → B} (h : Similar S X I s J s') :
    Similar S X J s' I s :=
  ⟨fun x hx y hy => (h.1 x hx y hy).symm, fun R hR xs hxs => (h.2 R hR xs hxs).symm⟩

/-! ### The conjuncts of a strong normal form are uniform -/

/-- The uniformity facts about a strong normal form that manuscript 004 uses. -/
structure NFMatrices (n : NF τ V) : Prop where
  T : ∀ t ∈ n.T, t.lam.IsQF ∧ t.lam.AtomsSat (UAtom {t.z})
  Iα : ∀ r ∈ n.I, r.α.IsQF ∧ r.α.AtomsSat (UAtom r.xs)
  Iβψ : ∀ r ∈ n.I, (conj r.β r.ψ).IsQF ∧ (conj r.β r.ψ).AtomsSat (UAtom (r.xs ∪ r.ys)) ∧
    r.ψ.freeVars ⊆ r.xs ∪ r.ys
  Jκ : ∀ r ∈ n.J, r.κ.IsQF ∧ r.κ.AtomsSat (UAtom r.xs)
  Jθ : ∀ r ∈ n.J, r.θ.IsQF ∧ r.θ.AtomsSat (UAtom r.xs) ∧ r.θ.freeVars ⊆ r.xs
  Jγχ : ∀ r ∈ n.J, r.γ.IsQF ∧ r.γ.AtomsSat (UAtom (r.xs ∪ r.ys)) ∧
    r.χ.IsQF ∧ r.χ.AtomsSat (UAtom (r.xs ∪ r.ys)) ∧ r.χ.freeVars ⊆ r.xs ∪ r.ys

theorem nfMatrices (hτ : ∀ R, 0 < τ.arity R) {n : NF τ V} {φ : Fml τ V}
    (hφ : conjList n.conjuncts = some φ) (hu : φ.IsUGF) (hs : n.Strong) : NFMatrices n := by
  have hsub : ∀ ψ ∈ n.conjuncts, ψ ∈ φ.sub := sub_conjList hφ
  refine ⟨fun t ht => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_,
    fun r hr => ?_⟩
  · obtain ⟨hl, hz⟩ := hs.T t ht
    exact ⟨hl.isQF, atomsSat_of_atomic hl hz⟩
  · obtain ⟨-, -, hα, hαx, -⟩ := hs.I r hr
    exact ⟨hα.isQF, atomsSat_of_atomic hα hαx⟩
  · obtain ⟨-, -, -, -, hβ, hβx, hψ⟩ := hs.I r hr
    have hmem : r.toFml ∈ φ.sub := hsub _ (NF.mem_conjuncts_I hr)
    have hin : conj r.β r.ψ ∈ r.toFml.sub := by
      simp [ExReq.toFml, gall, sub, self_mem_sub]
    have hin' : ex r.ys (conj r.β r.ψ) ∈ r.toFml.sub := by
      simp [ExReq.toFml, gall, sub]
    have hgf := hu.1.of_mem_sub (sub_trans hmem hin')
    have hψβ : r.ψ.freeVars ⊆ r.β.freeVars := by
      cases hgf with
      | ex _ _ hfv _ => exact hfv
    have hfv : (conj r.β r.ψ).freeVars = r.xs ∪ r.ys := by
      simp only [freeVars]
      rw [Finset.union_eq_left.2 hψβ, hβx]
    have hbc := hu.2 _ (sub_trans hmem hin)
    rw [hfv] at hbc
    exact ⟨⟨hβ.isQF, hψ⟩, atomsSat_of_boolComb hτ hbc ⟨hβ.isQF, hψ⟩, hβx ▸ hψβ⟩
  · obtain ⟨-, -, hκ, hκx, -⟩ := hs.J r hr
    exact ⟨hκ.isQF, atomsSat_of_atomic hκ hκx⟩
  · obtain ⟨hne, hdisj, hκ, hκx, hθ, hγ, hγx, hχ⟩ := hs.J r hr
    have hmem : r.toFml ∈ φ.sub := hsub _ (NF.mem_conjuncts_J hr)
    -- the outer guarded quantifier is GF
    have hout : ex r.xs (conj r.κ (neg (imp r.θ (gall r.ys r.γ r.χ)))) ∈ r.toFml.sub := by
      simp [UnReq.toFml, gall, sub]
    have hgo := hu.1.of_mem_sub (sub_trans hmem hout)
    have hbody : (imp r.θ (gall r.ys r.γ r.χ)).freeVars ⊆ r.xs := by
      cases hgo with
      | ex _ _ hfv _ => simpa [freeVars, hκx] using hfv
    have hθx : r.θ.freeVars ⊆ r.xs := fun v hv => hbody (by simp [imp, freeVars, hv])
    -- the inner guarded quantifier is GF
    have hin : ex r.ys (conj r.γ (neg r.χ)) ∈ r.toFml.sub := by
      simp [UnReq.toFml, gall, imp, sub]
    have hgi := hu.1.of_mem_sub (sub_trans hmem hin)
    have hχγ : r.χ.freeVars ⊆ r.γ.freeVars := by
      cases hgi with
      | ex _ _ hfv _ => simpa [freeVars] using hfv
    have hG : (gall r.ys r.γ r.χ).freeVars = r.xs := by
      simp only [gall, freeVars]
      rw [Finset.union_eq_left.2 hχγ, hγx, Finset.union_sdiff_right]
      exact Finset.sdiff_eq_self_of_disjoint hdisj
    have hfv : (imp r.θ (gall r.ys r.γ r.χ)).freeVars = r.xs := by
      simp only [imp, freeVars]
      rw [hG, Finset.union_eq_right.2 hθx]
    have himp : imp r.θ (gall r.ys r.γ r.χ) ∈ r.toFml.sub := by
      simp [UnReq.toFml, gall, sub, self_mem_sub]
    have hbc := hu.2 _ (sub_trans hmem himp)
    rw [hfv] at hbc
    refine ⟨hθ, ?_, hθx⟩
    -- a relative `X`-atom headed by `¬` or `∧` has at most one free variable
    have one_var : ∀ ψ : Fml τ V, RelAtom r.xs ψ → ψ.freeVars = r.xs →
        (∀ a b, ψ ≠ eq a b) → (∀ R xs, ψ ≠ rel R xs) → (∀ zs χ, ψ ≠ ex zs χ) →
          r.θ.AtomsSat (UAtom r.xs) := by
      intro ψ hψ hψx hne1 hne2 hne3
      obtain ⟨-, h1 | ⟨x, hx, h2⟩ | ⟨x, y, -, -, h3⟩ | h4 | ⟨zs, α, ξ, h5, -⟩⟩ := hψ
      · exact absurd (hψx ▸ h1) hne.ne_empty
      · rw [hψx] at h2
        exact atomsSat_of_subset_singleton hτ hx hθ (h2 ▸ hθx)
      · exact absurd h3 (hne1 x y)
      · cases ψ with
        | rel R xs => exact absurd rfl (hne2 R xs)
        | _ => simp [IsXAtom] at h4
      · exact absurd h5 (hne3 zs _)
    cases hbc with
    | base h => exact one_var _ h hfv (by simp [imp]) (by simp [imp]) (by simp [imp])
    | neg h =>
      have hfv' : (conj r.θ (neg (gall r.ys r.γ r.χ))).freeVars = r.xs := by
        simpa [imp, freeVars] using hfv
      cases h with
      | base h => exact one_var _ h hfv' (by simp) (by simp) (by simp)
      | conj h₁ _ => exact atomsSat_of_boolComb hτ h₁ hθ
  · obtain ⟨-, -, -, -, -, hγ, hγx, hχ⟩ := hs.J r hr
    have hmem : r.toFml ∈ φ.sub := hsub _ (NF.mem_conjuncts_J hr)
    have hin : ex r.ys (conj r.γ (neg r.χ)) ∈ r.toFml.sub := by
      simp [UnReq.toFml, gall, imp, sub]
    have hgi := hu.1.of_mem_sub (sub_trans hmem hin)
    have hχγ : r.χ.freeVars ⊆ r.γ.freeVars := by
      cases hgi with
      | ex _ _ hfv _ => simpa [freeVars] using hfv
    have hfv : (conj r.γ (neg r.χ)).freeVars = r.xs ∪ r.ys := by
      simp only [freeVars]
      rw [Finset.union_eq_left.2 hχγ, hγx]
    have hconj : conj r.γ (neg r.χ) ∈ r.toFml.sub := by
      simp [UnReq.toFml, gall, imp, sub, self_mem_sub]
    have hbc := hu.2 _ (sub_trans hmem hconj)
    rw [hfv] at hbc
    have hat := atomsSat_of_boolComb hτ hbc ⟨hγ.isQF, hχ⟩
    exact ⟨hγ.isQF, hat.1, hχ, hat.2, hγx ▸ hχγ⟩

end UGF

end Dissertation
