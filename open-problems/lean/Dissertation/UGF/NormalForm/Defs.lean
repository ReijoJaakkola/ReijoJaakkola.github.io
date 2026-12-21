import Dissertation.UGF.Syntax

/-!
# Scott normal form (dissertation Definition 2.25 and p. 55)

A sentence of UGF is in *normal form* if it has the shape

  `⋀_t ∃z λ_t(z) ∧ ⋀_i ∀x̄(α_i(x̄) → ∃ȳ(β_i(x̄,ȳ) ∧ ψ_i(x̄,ȳ)))
      ∧ ⋀_j ∀x̄(κ_j(x̄) → (θ_j(x̄) → ∀ȳ(γ_j(x̄,ȳ) → ψ_j(x̄,ȳ))))`

with `T, I, J` non-empty, `λ_t, α_i, β_i, κ_j, γ_j` atomic, `ψ_i, θ_j, ψ_j` quantifier-free, and
the tuples `x̄` non-empty. This is the dissertation's form (Definition 2.25, Remark 2.26 and the
form with existential constraints on p. 55), slightly stricter: there `T` may be empty, `λ_t`
may be any quantifier-free formula, and `x̄` may be empty except in polyadic chase constraints. `∀`, `→` abbreviate `¬∃¬`, `¬(·∧¬·)` (see `gall`, `imp`).
`∃z λ(z)` is written `∃z(λ(z) ∧ λ(z))` to fit the GF syntax.

`NF.Strong` adds the variable conditions that the notation `α_i(x̄)`, `β_i(x̄,ȳ)`, ... suggests
and that manuscript 004 uses: every guard has exactly the displayed variables, `x̄ ∩ ȳ = ∅`.
-/

universe u

namespace Dissertation

namespace UGF

open Fml

variable {τ : Vocab} {V : Type}

/-- An existential constraint `∃z λ(z)`. -/
structure TReq (τ : Vocab) (V : Type) where
  z : V
  lam : Fml τ V

/-- An existential requirement `∀x̄(α → ∃ȳ(β ∧ ψ))`. -/
structure ExReq (τ : Vocab) (V : Type) where
  xs : Finset V
  ys : Finset V
  α : Fml τ V
  β : Fml τ V
  ψ : Fml τ V

/-- A universal requirement `∀x̄(κ → (θ → ∀ȳ(γ → χ)))`. -/
structure UnReq (τ : Vocab) (V : Type) where
  xs : Finset V
  ys : Finset V
  κ : Fml τ V
  θ : Fml τ V
  γ : Fml τ V
  χ : Fml τ V

/-- Normal-form data. -/
structure NF (τ : Vocab) (V : Type) where
  T : List (TReq τ V)
  I : List (ExReq τ V)
  J : List (UnReq τ V)

/-- The conjunction of a non-empty list (`none` for the empty list). -/
def conjList : List (Fml τ V) → Option (Fml τ V)
  | [] => none
  | φ :: l => some (match conjList l with
      | none => φ
      | some ψ => conj φ ψ)

variable [DecidableEq V]

def TReq.toFml (t : TReq τ V) : Fml τ V := ex {t.z} (conj t.lam t.lam)

def ExReq.toFml (r : ExReq τ V) : Fml τ V := gall r.xs r.α (ex r.ys (conj r.β r.ψ))

def UnReq.toFml (r : UnReq τ V) : Fml τ V := gall r.xs r.κ (imp r.θ (gall r.ys r.γ r.χ))

/-- The conjuncts, in the order `T`, `I`, `J`. -/
def NF.conjuncts (n : NF τ V) : List (Fml τ V) :=
  n.T.map TReq.toFml ++ n.I.map ExReq.toFml ++ n.J.map UnReq.toFml

/-- **Scott normal form**, in the slightly stricter form described above. -/
def IsNormalForm (φ : Fml τ V) : Prop :=
  φ.IsSentence ∧ φ.IsUGF ∧
    ∃ n : NF τ V, conjList n.conjuncts = some φ ∧ n.T ≠ [] ∧ n.I ≠ [] ∧ n.J ≠ [] ∧
      (∀ t ∈ n.T, t.lam.IsAtomic) ∧
      (∀ r ∈ n.I, r.α.IsAtomic ∧ r.β.IsAtomic ∧ r.ψ.IsQF ∧ r.xs.Nonempty) ∧
      (∀ r ∈ n.J, r.κ.IsAtomic ∧ r.γ.IsAtomic ∧ r.θ.IsQF ∧ r.χ.IsQF ∧ r.xs.Nonempty)

/-- The strengthened variable conditions used by manuscript 004. -/
structure NF.Strong (n : NF τ V) : Prop where
  T : ∀ t ∈ n.T, t.lam.IsAtomic ∧ t.lam.freeVars = {t.z}
  I : ∀ r ∈ n.I, r.xs.Nonempty ∧ Disjoint r.xs r.ys ∧ r.α.IsAtomic ∧ r.α.freeVars = r.xs ∧
    r.β.IsAtomic ∧ r.β.freeVars = r.xs ∪ r.ys ∧ r.ψ.IsQF
  J : ∀ r ∈ n.J, r.xs.Nonempty ∧ Disjoint r.xs r.ys ∧ r.κ.IsAtomic ∧ r.κ.freeVars = r.xs ∧
    r.θ.IsQF ∧ r.γ.IsAtomic ∧ r.γ.freeVars = r.xs ∪ r.ys ∧ r.χ.IsQF

/-- A sentence in normal form with the strengthened variable conditions. -/
def IsStrongNF (φ : Fml τ V) : Prop :=
  φ.IsSentence ∧ φ.IsUGF ∧
    ∃ n : NF τ V, conjList n.conjuncts = some φ ∧ n.T ≠ [] ∧ n.I ≠ [] ∧ n.J ≠ [] ∧ n.Strong

theorem IsStrongNF.isNormalForm {φ : Fml τ V} (h : IsStrongNF φ) : IsNormalForm φ := by
  obtain ⟨h1, h2, n, hn, hT, hI, hJ, hs⟩ := h
  refine ⟨h1, h2, n, hn, hT, hI, hJ, fun t ht => (hs.T t ht).1, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨hx, -, hα, -, hβ, -, hψ⟩ := hs.I r hr
    exact ⟨hα, hβ, hψ, hx⟩
  · obtain ⟨hx, -, hκ, -, hθ, hγ, -, hχ⟩ := hs.J r hr
    exact ⟨hκ, hγ, hθ, hχ, hx⟩

/-! ### Conjunctions of lists -/

theorem conjList_cons_isSome (φ : Fml τ V) (l : List (Fml τ V)) :
    ∃ ψ, conjList (φ :: l) = some ψ := ⟨_, rfl⟩

theorem sat_conjList {A : Type u} {I : τ.Interp A} :
    ∀ {l : List (Fml τ V)} {φ : Fml τ V}, conjList l = some φ →
      ∀ s, (Sat I φ s ↔ ∀ ψ ∈ l, Sat I ψ s)
  | [], φ, h, _ => by simp [conjList] at h
  | ψ :: l, φ, h, s => by
    simp only [conjList, Option.some.injEq] at h
    subst h
    cases hl : conjList l with
    | none =>
      have : l = [] := by
        cases l with
        | nil => rfl
        | cons _ _ => simp [conjList] at hl
      subst this
      simp
    | some χ =>
      simp only [sat_conj, List.mem_cons, forall_eq_or_imp]
      rw [sat_conjList hl s]

theorem sub_conjList :
    ∀ {l : List (Fml τ V)} {φ : Fml τ V}, conjList l = some φ → ∀ ψ ∈ l, ψ ∈ φ.sub
  | [], φ, h, _, _ => by simp [conjList] at h
  | ψ :: l, φ, h, χ, hχ => by
    simp only [conjList, Option.some.injEq] at h
    subst h
    cases hl : conjList l with
    | none =>
      have : l = [] := by
        cases l with
        | nil => rfl
        | cons _ _ => simp [conjList] at hl
      subst this
      simp only [List.mem_singleton] at hχ
      subst hχ
      exact self_mem_sub _
    | some ξ =>
      simp only
      rcases List.mem_cons.1 hχ with rfl | hχ
      · simp [sub, self_mem_sub]
      · have := sub_conjList hl χ hχ
        simp [sub, this]

theorem freeVars_conjList :
    ∀ {l : List (Fml τ V)} {φ : Fml τ V}, conjList l = some φ →
      ∀ v, v ∈ φ.freeVars ↔ ∃ ψ ∈ l, v ∈ ψ.freeVars
  | [], φ, h, _ => by simp [conjList] at h
  | ψ :: l, φ, h, v => by
    simp only [conjList, Option.some.injEq] at h
    subst h
    cases hl : conjList l with
    | none =>
      have : l = [] := by
        cases l with
        | nil => rfl
        | cons _ _ => simp [conjList] at hl
      subst this
      simp
    | some χ =>
      simp only [freeVars, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
      rw [freeVars_conjList hl v]

/-- Satisfaction of a normal-form sentence: every conjunct holds. -/
theorem sat_nf {A : Type u} {I : τ.Interp A} {n : NF τ V} {φ : Fml τ V}
    (h : conjList n.conjuncts = some φ) (s : V → A) :
    Sat I φ s ↔ (∀ t ∈ n.T, Sat I t.toFml s) ∧ (∀ r ∈ n.I, Sat I r.toFml s) ∧
      (∀ r ∈ n.J, Sat I r.toFml s) := by
  rw [sat_conjList h s]
  simp only [NF.conjuncts, List.mem_append, List.mem_map]
  constructor
  · intro H
    exact ⟨fun t ht => H _ (Or.inl (Or.inl ⟨t, ht, rfl⟩)),
      fun r hr => H _ (Or.inl (Or.inr ⟨r, hr, rfl⟩)),
      fun r hr => H _ (Or.inr ⟨r, hr, rfl⟩)⟩
  · rintro ⟨hT, hI, hJ⟩ ψ hψ
    rcases hψ with (⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
    · exact hT t ht
    · exact hI r hr
    · exact hJ r hr

end UGF

end Dissertation
