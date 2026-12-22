import OpenProblems.GRA.Basic

/-!
# General relation algebra: unfolding lemmas and sanity checks

Unfolding lemmas for the cases that the reductions use, and checks that the conventions for
degenerate arities are those stated in `GRA/Basic.lean` (001, opening section; 002, Section "The
fragment").
-/

universe u

namespace OpenProblems

open Dissertation

namespace GRA

namespace Term

variable {τ : Vocab} {A : Type u} {I : τ.Interp A}

theorem holds_neg {T : Term τ} {l : List A} :
    Holds I (neg T) l ↔ l.length = T.arity ∧ ¬ Holds I T l := Iff.rfl

theorem holds_proj_of_pos {T : Term τ} (h : 1 ≤ T.arity) {l : List A} :
    Holds I (proj T) l ↔ ∃ a, Holds I T (l ++ [a]) := by
  simp only [Holds, h, ↓reduceIte]

theorem holds_proj_of_zero {T : Term τ} (h : T.arity = 0) {l : List A} :
    Holds I (proj T) l ↔ Holds I T l := by
  have h' : ¬ 1 ≤ T.arity := by omega
  simp only [Holds, h', ↓reduceIte]

theorem arity_all (T : Term τ) : (all T).arity = T.arity - 1 := rfl

/-- The universal projection `∀ = ¬∃¬`. -/
theorem holds_all {T : Term τ} (h : 1 ≤ T.arity) {l : List A} (hl : l.length + 1 = T.arity) :
    Holds I (all T) l ↔ ∀ a, Holds I T (l ++ [a]) := by
  have h' : 1 ≤ (neg T).arity := h
  rw [all, holds_neg, holds_proj_of_pos h']
  simp only [holds_neg, List.length_append, List.length_singleton, arity]
  constructor
  · rintro ⟨-, hne⟩ a
    by_contra hc
    exact hne ⟨a, by omega, hc⟩
  · intro hall
    refine ⟨by omega, ?_⟩
    rintro ⟨a, -, hna⟩
    exact hna (hall a)

theorem arity_restrict {H U : Term τ} (hH : 1 ≤ H.arity) (hU : U.arity = 1) :
    (subst (join H U)).arity = H.arity := by
  have h2 : 2 ≤ (join H U).arity := by show 2 ≤ H.arity + U.arity; omega
  show (if 2 ≤ (join H U).arity then (join H U).arity - 1 else (join H U).arity) = _
  rw [ite_eq_left h2]
  show H.arity + U.arity - 1 = H.arity
  omega

/-- `H|U = I J(H, U)` restricts the last coordinate of `H` to the unary `U` (002, Section "The
lower bound"). -/
theorem holds_restrict {H U : Term τ} (hH : 1 ≤ H.arity) (hU : U.arity = 1) {l : List A}
    {a : A} : Holds I (subst (join H U)) (l ++ [a]) ↔ Holds I H (l ++ [a]) ∧ Holds I U [a] := by
  have h2 : 2 ≤ (join H U).arity := by simp only [arity]; omega
  simp only [Holds, h2, ↓reduceIte]
  constructor
  · rintro ⟨l', b, hl, l₁, l₂, he, h₁, h₂⟩
    obtain ⟨rfl, hab⟩ := List.append_inj' hl rfl
    have hb : a = b := by simpa using hab
    subst hb
    have hl₂ : l₂.length = 1 := by rw [holds_length U h₂, hU]
    have he' : (l ++ [a]) ++ [a] = l₁ ++ l₂ := by simpa using he
    obtain ⟨rfl, rfl⟩ := List.append_inj' he' (by simp [hl₂])
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨l, a, rfl, l ++ [a], [a], by simp, h₁, h₂⟩

/-- On nullary relations, the join is conjunction. -/
theorem holds_join_nil {S T : Term τ} :
    Holds I (join S T) ([] : List A) ↔ Holds I S [] ∧ Holds I T [] := by
  simp only [Holds]
  constructor
  · rintro ⟨l₁, l₂, h, h₁, h₂⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨[], [], rfl, h₁, h₂⟩

/-! ### Sanity checks of the conventions -/

/-- `e` is the binary diagonal. -/
theorem holds_diag {a b : A} : Holds I (diag : Term τ) [a, b] ↔ a = b := by
  simp only [Holds, List.cons.injEq, and_true]
  constructor
  · rintro ⟨c, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨a, rfl, rfl⟩

/-- `s` swaps the last two coordinates. -/
theorem holds_swap_snoc {T : Term τ} (h : 2 ≤ T.arity) {l : List A} {a b : A} :
    Holds I (swap T) (l ++ [a, b]) ↔ Holds I T (l ++ [b, a]) := by
  simp only [Holds, h, ↓reduceIte]
  constructor
  · rintro ⟨l', a', b', he, hT⟩
    have := List.append_inj' he rfl
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact hT
  · intro hT
    exact ⟨l, a, b, rfl, hT⟩

/-- `s` is the identity below arity two. -/
theorem holds_swap_of_lt {T : Term τ} (h : T.arity < 2) {l : List A} :
    Holds I (swap T) l ↔ Holds I T l := by
  have h' : ¬ 2 ≤ T.arity := by omega
  simp only [Holds, h', ↓reduceIte]

/-- `E` keeps the tuples whose last two coordinates are equal. -/
theorem holds_eq_snoc {T : Term τ} (h : 2 ≤ T.arity) {l : List A} {a b : A} :
    Holds I (eq T) (l ++ [a, b]) ↔ Holds I T (l ++ [a, b]) ∧ a = b := by
  simp only [Holds, h, forall_const]
  constructor
  · rintro ⟨hT, l', c, he⟩
    have := List.append_inj' he rfl
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨hT, rfl⟩
  · rintro ⟨hT, rfl⟩
    exact ⟨hT, l, a, rfl⟩

/-- `E` is the identity below arity two. -/
theorem holds_eq_of_lt {T : Term τ} (h : T.arity < 2) {l : List A} :
    Holds I (eq T) l ↔ Holds I T l := by
  have h' : ¬ 2 ≤ T.arity := by omega
  simp only [Holds, h', false_implies, and_true]

/-- `I` identifies the last two coordinates and deletes the last one. -/
theorem holds_subst_snoc {T : Term τ} (h : 2 ≤ T.arity) {l : List A} {a : A} :
    Holds I (subst T) (l ++ [a]) ↔ Holds I T (l ++ [a, a]) := by
  simp only [Holds, h, ↓reduceIte]
  constructor
  · rintro ⟨l', b, he, hT⟩
    obtain ⟨rfl, hab⟩ := List.append_inj' he rfl
    have hb : a = b := by simpa using hab
    subst hb
    exact hT
  · intro hT
    exact ⟨l, a, rfl, hT⟩

/-- `I` is the identity below arity two. -/
theorem holds_subst_of_lt {T : Term τ} (h : T.arity < 2) {l : List A} :
    Holds I (subst T) l ↔ Holds I T l := by
  have h' : ¬ 2 ≤ T.arity := by omega
  simp only [Holds, h', ↓reduceIte]

/-- The join is the Cartesian product. -/
theorem holds_join {S T : Term τ} {l₁ l₂ : List A} (h₁ : l₁.length = S.arity) :
    Holds I (join S T) (l₁ ++ l₂) ↔ Holds I S l₁ ∧ Holds I T l₂ := by
  simp only [Holds]
  constructor
  · rintro ⟨m₁, m₂, he, hS, hT⟩
    have hm : l₁.length = m₁.length := by rw [h₁, holds_length S hS]
    obtain ⟨rfl, rfl⟩ := List.append_inj he hm
    exact ⟨hS, hT⟩
  · rintro ⟨hS, hT⟩
    exact ⟨l₁, l₂, rfl, hS, hT⟩

/-- `C(T, U)` restricts the last coordinate of `T` to the unary `U`. -/
theorem holds_cyl_snoc {T U : Term τ} (hT : 1 ≤ T.arity) (hU : U.arity = 1) {l : List A}
    {a : A} : Holds I (cyl T U) (l ++ [a]) ↔ Holds I T (l ++ [a]) ∧ Holds I U [a] := by
  have h : 1 ≤ T.arity ∧ U.arity = 1 := ⟨hT, hU⟩
  simp only [Holds, h, and_self, ↓reduceIte]
  constructor
  · rintro ⟨hT', l', b, he, hb⟩
    obtain ⟨rfl, hab⟩ := List.append_inj' he rfl
    have : a = b := by simpa using hab
    subst this
    exact ⟨hT', hb⟩
  · rintro ⟨hT', hb⟩
    exact ⟨hT', l, a, rfl, hb⟩

/-- `C` also accepts its unary argument first. -/
theorem holds_cyl_snoc_swap {T U : Term τ} (hT : T.arity = 1) (hU : 2 ≤ U.arity) {l : List A}
    {a : A} : Holds I (cyl T U) (l ++ [a]) ↔ Holds I U (l ++ [a]) ∧ Holds I T [a] := by
  have h1 : ¬ (1 ≤ T.arity ∧ U.arity = 1) := by omega
  have h2 : T.arity = 1 ∧ 1 ≤ U.arity := ⟨hT, by omega⟩
  simp only [Holds]
  rw [ite_eq_right h1, ite_eq_left h2]
  constructor
  · rintro ⟨hU', l', b, he, hb⟩
    obtain ⟨rfl, hab⟩ := List.append_inj' he rfl
    have : a = b := by simpa using hab
    subst this
    exact ⟨hU', hb⟩
  · rintro ⟨hU', hb⟩
    exact ⟨hU', l, a, rfl, hb⟩

/-- `C` with no unary argument of the right kind is the false nullary relation. -/
theorem not_holds_cyl {T U : Term τ} (h : ¬ (1 ≤ T.arity ∧ U.arity = 1))
    (h' : ¬ (T.arity = 1 ∧ 1 ≤ U.arity)) {l : List A} : ¬ Holds I (cyl T U) l := by
  simp only [Holds, h, h', ↓reduceIte, not_false_eq_true]

theorem arity_cyl_of_not {T U : Term τ} (h : ¬ (1 ≤ T.arity ∧ U.arity = 1))
    (h' : ¬ (T.arity = 1 ∧ 1 ≤ U.arity)) : (cyl T U).arity = 0 := by
  simp only [arity, h, h', ↓reduceIte]

/-- Intersection of unequal arities is the false nullary relation. -/
theorem not_holds_inter {S T : Term τ} (h : S.arity ≠ T.arity) {l : List A} :
    ¬ Holds I (inter S T) l := fun hh => h hh.1

theorem arity_inter_of_ne {S T : Term τ} (h : S.arity ≠ T.arity) : (inter S T).arity = 0 := by
  simp only [arity, h, ↓reduceIte]

/-- Complementation is relative to the full relation of the same arity. -/
theorem holds_neg_iff {T : Term τ} {l : List A} (hl : l.length = T.arity) :
    Holds I (neg T) l ↔ ¬ Holds I T l := by
  simp only [holds_neg, hl, true_and]

end Term

end GRA

end OpenProblems
