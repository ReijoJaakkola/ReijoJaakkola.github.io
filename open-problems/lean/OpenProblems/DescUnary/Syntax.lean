import OpenProblems.FO.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# 015: semantic basics, big connectives and the counting formula

Problem 015 (*Description complexity of weighted unary structures*) works with the first-order
formulas of `OpenProblems.FO.Basic`: negation normal form with equality, size counting literals,
conjunctions, disjunctions and quantifiers.

This file collects the general facts used throughout:
* the coincidence lemma `holds_congr` (truth depends only on the free variables) and invariance
  under isomorphisms `holds_iso`;
* the true and false sentences `top` and `bot`, conjunctions and disjunctions of lists
  (`bigAnd`, `bigOr`) and blocks of quantifiers (`exL`, `allL`), with their semantics and sizes;
* the counting formula of the manuscript (the paragraph before Section 2),
  `∃^{≥d}_y ψ(y) = ∀u₁ ⋯ ∀u_{d-1} ∃y (ψ(y) ∧ ⋀_ℓ y ≠ u_ℓ)`, as `atLeast y us ψ` with
  `us = [u₁, …, u_{d-1}]`. It holds exactly when at least `d` elements satisfy `ψ`
  (`holds_atLeast`), and its size is `|ψ| + 3d − 2` (`size_atLeast`). In particular `h` names can
  be required to be distinct with a formula of size `5h − 3` (`holds_distinct`, `size_distinct`).
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

variable {τ : Vocab}

/-! ## Coincidence and isomorphism invariance -/

/-- **Coincidence lemma.** The truth of a formula depends only on the values of its free
variables. -/
theorem holds_congr {A : Type*} (I : τ.Interp A) (φ : Fml τ) :
    ∀ {s s' : ℕ → A}, (∀ z, φ.Free z → s z = s' z) → (φ.Holds I s ↔ φ.Holds I s') := by
  induction φ with
  | rel R xs =>
    intro s s' h
    have : s ∘ xs = s' ∘ xs := funext fun i => h _ ⟨i, rfl⟩
    simp only [Fml.Holds, this]
  | nrel R xs =>
    intro s s' h
    have : s ∘ xs = s' ∘ xs := funext fun i => h _ ⟨i, rfl⟩
    simp only [Fml.Holds, this]
  | eq x y =>
    intro s s' h
    simp only [Fml.Holds]
    rw [h x (Or.inl rfl), h y (Or.inr rfl)]
  | neq x y =>
    intro s s' h
    simp only [Fml.Holds]
    rw [h x (Or.inl rfl), h y (Or.inr rfl)]
  | and φ ψ ihφ ihψ =>
    intro s s' h
    simp only [Fml.Holds]
    rw [ihφ (fun z hz => h z (Or.inl hz)), ihψ (fun z hz => h z (Or.inr hz))]
  | or φ ψ ihφ ihψ =>
    intro s s' h
    simp only [Fml.Holds]
    rw [ihφ (fun z hz => h z (Or.inl hz)), ihψ (fun z hz => h z (Or.inr hz))]
  | ex x φ ih =>
    intro s s' h
    simp only [Fml.Holds]
    refine exists_congr fun a => ih fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · simp only [Function.update_of_ne hzx]; exact h z ⟨hzx, hz⟩
  | all x φ ih =>
    intro s s' h
    simp only [Fml.Holds]
    refine forall_congr' fun a => ih fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · simp only [Function.update_of_ne hzx]; exact h z ⟨hzx, hz⟩

/-- A sentence has the same truth value under all assignments. -/
theorem holds_sentence {A : Type*} (I : τ.Interp A) {φ : Fml τ} (hφ : φ.IsSentence)
    (s s' : ℕ → A) : φ.Holds I s ↔ φ.Holds I s' :=
  holds_congr I φ fun z hz => absurd hz (hφ z)

/-- On a non-empty domain a sentence is a consequence of the structure exactly when it holds
under one assignment. -/
theorem models_iff_holds {A : Type*} (I : τ.Interp A) {φ : Fml τ} (hφ : φ.IsSentence)
    (s : ℕ → A) : Models I φ ↔ φ.Holds I s :=
  ⟨fun h => h s, fun h s' => (holds_sentence I hφ s s').mp h⟩

/-- **Isomorphism invariance.** -/
theorem holds_iso {A B : Type*} {I : τ.Interp A} {J : τ.Interp B} (e : Iso I J) (φ : Fml τ) :
    ∀ s : ℕ → A, φ.Holds I s ↔ φ.Holds J (e.toEquiv ∘ s) := by
  induction φ with
  | rel R xs => intro s; exact e.map_rel R (s ∘ xs)
  | nrel R xs => intro s; exact not_congr (e.map_rel R (s ∘ xs))
  | eq x y => intro s; simp [Fml.Holds]
  | neq x y => intro s; simp [Fml.Holds]
  | and φ ψ ihφ ihψ => intro s; simp only [Fml.Holds]; rw [ihφ, ihψ]
  | or φ ψ ihφ ihψ => intro s; simp only [Fml.Holds]; rw [ihφ, ihψ]
  | ex x φ ih =>
    intro s
    simp only [Fml.Holds]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨e.toEquiv a, ?_⟩
      rw [← Function.comp_update]
      exact (ih _).mp ha
    · rintro ⟨b, hb⟩
      refine ⟨e.toEquiv.symm b, (ih _).mpr ?_⟩
      rw [Function.comp_update, Equiv.apply_symm_apply]
      exact hb
  | all x φ ih =>
    intro s
    simp only [Fml.Holds]
    constructor
    · intro h b
      have := (ih _).mp (h (e.toEquiv.symm b))
      rwa [Function.comp_update, Equiv.apply_symm_apply] at this
    · intro h a
      refine (ih _).mpr ?_
      rw [Function.comp_update]
      exact h _

/-! ## Truth constants, big connectives and quantifier blocks -/

/-- The true sentence `∀x₀ (x₀ = x₀)`. -/
def top : Fml τ := .all 0 (.eq 0 0)

/-- The false sentence `∃x₀ (x₀ ≠ x₀)`. -/
def bot : Fml τ := .ex 0 (.neq 0 0)

@[simp] theorem holds_top {A : Type*} (I : τ.Interp A) (s : ℕ → A) : (top : Fml τ).Holds I s := by
  simp [top, Fml.Holds]

@[simp] theorem not_holds_bot {A : Type*} (I : τ.Interp A) (s : ℕ → A) :
    ¬ (bot : Fml τ).Holds I s := by
  simp [bot, Fml.Holds]

theorem not_free_top (z : ℕ) : ¬ (top : Fml τ).Free z := by
  rintro ⟨h1, h2 | h2⟩ <;> exact h1 h2.symm

theorem not_free_bot (z : ℕ) : ¬ (bot : Fml τ).Free z := by
  rintro ⟨h1, h2 | h2⟩ <;> exact h1 h2.symm

@[simp] theorem size_top : (top : Fml τ).size = 2 := rfl

@[simp] theorem size_bot : (bot : Fml τ).size = 2 := rfl

/-- `φ ∧ ψ₁ ∧ ⋯ ∧ ψₗ`, associated to the right. -/
def andC (φ : Fml τ) : List (Fml τ) → Fml τ
  | [] => φ
  | ψ :: l => .and φ (andC ψ l)

/-- `φ ∨ ψ₁ ∨ ⋯ ∨ ψₗ`, associated to the right. -/
def orC (φ : Fml τ) : List (Fml τ) → Fml τ
  | [] => φ
  | ψ :: l => .or φ (orC ψ l)

/-- The conjunction of a list; the empty conjunction is `top`. -/
def bigAnd : List (Fml τ) → Fml τ
  | [] => top
  | φ :: l => andC φ l

/-- The disjunction of a list; the empty disjunction is `bot`. -/
def bigOr : List (Fml τ) → Fml τ
  | [] => bot
  | φ :: l => orC φ l

section Big

variable {A : Type*} (I : τ.Interp A)

theorem holds_andC (l : List (Fml τ)) :
    ∀ (φ : Fml τ) (s : ℕ → A), (andC φ l).Holds I s ↔ ∀ ψ ∈ φ :: l, ψ.Holds I s := by
  induction l with
  | nil => intro φ s; simp [andC]
  | cons ψ l ih =>
    intro φ s
    simp only [andC, Fml.Holds, ih, List.mem_cons, forall_eq_or_imp]

theorem holds_orC (l : List (Fml τ)) :
    ∀ (φ : Fml τ) (s : ℕ → A), (orC φ l).Holds I s ↔ ∃ ψ ∈ φ :: l, ψ.Holds I s := by
  induction l with
  | nil => intro φ s; simp [orC]
  | cons ψ l ih =>
    intro φ s
    simp only [orC, Fml.Holds, ih, List.mem_cons, exists_eq_or_imp]

theorem holds_bigAnd (l : List (Fml τ)) (s : ℕ → A) :
    (bigAnd l).Holds I s ↔ ∀ ψ ∈ l, ψ.Holds I s := by
  cases l with
  | nil => simp [bigAnd]
  | cons φ l => exact holds_andC I l φ s

theorem holds_bigOr (l : List (Fml τ)) (s : ℕ → A) :
    (bigOr l).Holds I s ↔ ∃ ψ ∈ l, ψ.Holds I s := by
  cases l with
  | nil => simp [bigOr]
  | cons φ l => exact holds_orC I l φ s

end Big

theorem free_andC (l : List (Fml τ)) :
    ∀ (φ : Fml τ) (z : ℕ), (andC φ l).Free z ↔ ∃ ψ ∈ φ :: l, ψ.Free z := by
  induction l with
  | nil => intro φ z; simp [andC]
  | cons ψ l ih =>
    intro φ z
    simp only [andC, Fml.Free, ih, List.mem_cons, exists_eq_or_imp]

theorem free_orC (l : List (Fml τ)) :
    ∀ (φ : Fml τ) (z : ℕ), (orC φ l).Free z ↔ ∃ ψ ∈ φ :: l, ψ.Free z := by
  induction l with
  | nil => intro φ z; simp [orC]
  | cons ψ l ih =>
    intro φ z
    simp only [orC, Fml.Free, ih, List.mem_cons, exists_eq_or_imp]

theorem free_bigAnd {l : List (Fml τ)} {z : ℕ} (h : (bigAnd l).Free z) : ∃ ψ ∈ l, ψ.Free z := by
  cases l with
  | nil => exact absurd h (not_free_top z)
  | cons φ l => exact (free_andC l φ z).mp h

theorem free_bigOr {l : List (Fml τ)} {z : ℕ} (h : (bigOr l).Free z) : ∃ ψ ∈ l, ψ.Free z := by
  cases l with
  | nil => exact absurd h (not_free_bot z)
  | cons φ l => exact (free_orC l φ z).mp h

theorem size_andC (l : List (Fml τ)) :
    ∀ φ : Fml τ, (andC φ l).size = φ.size + (l.map Fml.size).sum + l.length := by
  induction l with
  | nil => intro φ; simp [andC]
  | cons ψ l ih =>
    intro φ
    simp only [andC, Fml.size, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem size_orC (l : List (Fml τ)) :
    ∀ φ : Fml τ, (orC φ l).size = φ.size + (l.map Fml.size).sum + l.length := by
  induction l with
  | nil => intro φ; simp [orC]
  | cons ψ l ih =>
    intro φ
    simp only [orC, Fml.size, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem size_bigAnd_cons (φ : Fml τ) (l : List (Fml τ)) :
    (bigAnd (φ :: l)).size = ((φ :: l).map Fml.size).sum + l.length := by
  simp [bigAnd, size_andC, Nat.add_assoc]

theorem size_bigOr_cons (φ : Fml τ) (l : List (Fml τ)) :
    (bigOr (φ :: l)).size = ((φ :: l).map Fml.size).sum + l.length := by
  simp [bigOr, size_orC, Nat.add_assoc]

theorem size_bigAnd_le (l : List (Fml τ)) :
    (bigAnd l).size ≤ (l.map Fml.size).sum + l.length + 2 := by
  cases l with
  | nil => simp [bigAnd]
  | cons φ l => rw [size_bigAnd_cons]; simp; omega

theorem size_bigOr_le (l : List (Fml τ)) :
    (bigOr l).size ≤ (l.map Fml.size).sum + l.length + 2 := by
  cases l with
  | nil => simp [bigOr]
  | cons φ l => rw [size_bigOr_cons]; simp; omega

/-- A block of existential quantifiers. -/
def exL : List ℕ → Fml τ → Fml τ
  | [], φ => φ
  | x :: xs, φ => .ex x (exL xs φ)

/-- A block of universal quantifiers. -/
def allL : List ℕ → Fml τ → Fml τ
  | [], φ => φ
  | x :: xs, φ => .all x (allL xs φ)

theorem size_exL (xs : List ℕ) (φ : Fml τ) : (exL xs φ).size = φ.size + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [exL, Fml.size, ih, List.length_cons]; omega

theorem size_allL (xs : List ℕ) (φ : Fml τ) : (allL xs φ).size = φ.size + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [allL, Fml.size, ih, List.length_cons]; omega

theorem free_exL (xs : List ℕ) (φ : Fml τ) (z : ℕ) : (exL xs φ).Free z ↔ φ.Free z ∧ z ∉ xs := by
  induction xs with
  | nil => simp [exL]
  | cons x xs ih => simp only [exL, Fml.Free, ih, List.mem_cons, not_or]; tauto

theorem free_allL (xs : List ℕ) (φ : Fml τ) (z : ℕ) : (allL xs φ).Free z ↔ φ.Free z ∧ z ∉ xs := by
  induction xs with
  | nil => simp [allL]
  | cons x xs ih => simp only [allL, Fml.Free, ih, List.mem_cons, not_or]; tauto

section Blocks

variable {A : Type*} (I : τ.Interp A)

theorem holds_exL (xs : List ℕ) (φ : Fml τ) :
    ∀ s : ℕ → A, (exL xs φ).Holds I s ↔ ∃ g : ℕ → A, (∀ w, w ∉ xs → g w = s w) ∧ φ.Holds I g := by
  induction xs with
  | nil =>
    intro s
    simp only [exL, List.not_mem_nil, not_false_eq_true, forall_const]
    constructor
    · intro h; exact ⟨s, fun _ => rfl, h⟩
    · rintro ⟨g, hg, h⟩
      have : g = s := funext hg
      exact this ▸ h
  | cons x xs ih =>
    intro s
    simp only [exL, Fml.Holds, ih]
    constructor
    · rintro ⟨a, g, hg, h⟩
      refine ⟨g, fun w hw => ?_, h⟩
      simp only [List.mem_cons, not_or] at hw
      rw [hg w hw.2, Function.update_of_ne hw.1]
    · rintro ⟨g, hg, h⟩
      refine ⟨g x, g, fun w hw => ?_, h⟩
      by_cases hwx : w = x
      · subst hwx; simp
      · rw [Function.update_of_ne hwx]
        exact hg w (by simp [hwx, hw])

theorem holds_allL (xs : List ℕ) (φ : Fml τ) :
    ∀ s : ℕ → A, (allL xs φ).Holds I s ↔ ∀ g : ℕ → A, (∀ w, w ∉ xs → g w = s w) → φ.Holds I g := by
  induction xs with
  | nil =>
    intro s
    simp only [allL, List.not_mem_nil, not_false_eq_true, forall_const]
    constructor
    · intro h g hg
      have : g = s := funext hg
      exact this ▸ h
    · intro h; exact h s fun _ => rfl
  | cons x xs ih =>
    intro s
    simp only [allL, Fml.Holds, ih]
    constructor
    · intro h g hg
      refine h (g x) g fun w hw => ?_
      by_cases hwx : w = x
      · subst hwx; simp
      · rw [Function.update_of_ne hwx]
        exact hg w (by simp [hwx, hw])
    · intro h a g hg
      refine h g fun w hw => ?_
      simp only [List.mem_cons, not_or] at hw
      rw [hg w hw.2, Function.update_of_ne hw.1]

end Blocks

/-! ## The counting formula `∃^{≥d}` -/

/-- `ψ ∧ y ≠ u₁ ∧ ⋯`: the conjunction of `ψ` with `y ≠ u` for every `u` in the list. -/
def neqAll (y : ℕ) : List ℕ → Fml τ → Fml τ
  | [], ψ => ψ
  | u :: us, ψ => .and (neqAll y us ψ) (.neq y u)

theorem size_neqAll (y : ℕ) (us : List ℕ) (ψ : Fml τ) :
    (neqAll y us ψ).size = ψ.size + 2 * us.length := by
  induction us with
  | nil => simp [neqAll]
  | cons u us ih => simp only [neqAll, Fml.size, ih, List.length_cons]; omega

theorem free_neqAll (y : ℕ) (us : List ℕ) (ψ : Fml τ) (z : ℕ) :
    (neqAll y us ψ).Free z ↔ ψ.Free z ∨ (us ≠ [] ∧ z = y) ∨ z ∈ us := by
  induction us with
  | nil => simp [neqAll]
  | cons u us ih =>
    simp only [neqAll, Fml.Free, ih, ne_eq, List.mem_cons, reduceCtorEq, not_false_eq_true,
      true_and]
    constructor
    · rintro ((h | ⟨_, h⟩ | h) | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inl h.symm))
    · rintro (h | h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
      · exact Or.inl (Or.inr (Or.inr h))

theorem holds_neqAll {A : Type*} (I : τ.Interp A) (y : ℕ) (us : List ℕ) (ψ : Fml τ)
    (s : ℕ → A) : (neqAll y us ψ).Holds I s ↔ ψ.Holds I s ∧ ∀ u ∈ us, s y ≠ s u := by
  induction us with
  | nil => simp [neqAll]
  | cons u us ih =>
    simp only [neqAll, Fml.Holds, ih, List.mem_cons, forall_eq_or_imp]
    tauto

/-- **The counting formula** `∃^{≥d}_y ψ(y) = ∀u₁ ⋯ ∀u_{d−1} ∃y (ψ(y) ∧ ⋀ y ≠ u_ℓ)` of the
manuscript, with `us = [u₁, …, u_{d−1}]`, so `d = us.length + 1`. -/
def atLeast (y : ℕ) (us : List ℕ) (ψ : Fml τ) : Fml τ :=
  allL us (.ex y (neqAll y us ψ))

/-- The counting formula adds `3d − 2` symbols to one copy of `ψ`. -/
theorem size_atLeast (y : ℕ) (us : List ℕ) (ψ : Fml τ) :
    (atLeast y us ψ).size = ψ.size + 3 * us.length + 1 := by
  simp only [atLeast, size_allL, Fml.size, size_neqAll]
  omega

theorem free_atLeast {y : ℕ} {us : List ℕ} {ψ : Fml τ} {z : ℕ} (h : (atLeast y us ψ).Free z) :
    ψ.Free z ∧ z ≠ y ∧ z ∉ us := by
  simp only [atLeast, free_allL, Fml.Free, free_neqAll] at h
  obtain ⟨⟨hzy, h | h | h⟩, hz⟩ := h
  · exact ⟨h, hzy, hz⟩
  · exact absurd h.2 hzy
  · exact absurd h hz

open Classical in
/-- **Semantics of the counting formula.** If the `u`s are distinct variables, different from `y`
and not free in `ψ`, then `∃^{≥d}_y ψ` holds exactly when at least `d = us.length + 1` elements
satisfy `ψ`. -/
theorem holds_atLeast {A : Type*} [Fintype A] (I : τ.Interp A) {y : ℕ} {us : List ℕ}
    {ψ : Fml τ} (hnd : us.Nodup) (hy : y ∉ us) (hψ : ∀ u ∈ us, ¬ ψ.Free u) (s : ℕ → A) :
    (atLeast y us ψ).Holds I s ↔
      us.length + 1 ≤ (Finset.univ.filter fun a => ψ.Holds I (Function.update s y a)).card := by
  set S := Finset.univ.filter fun a => ψ.Holds I (Function.update s y a) with hS
  -- truth of `ψ` at `y ↦ a` does not depend on the values of the `u`s
  have key : ∀ g : ℕ → A, (∀ w, w ∉ us → g w = s w) → ∀ a,
      (ψ.Holds I (Function.update g y a) ↔ a ∈ S) := by
    intro g hg a
    rw [hS, Finset.mem_filter, and_iff_right (Finset.mem_univ a)]
    refine holds_congr I ψ fun z hz => ?_
    by_cases hzy : z = y
    · subst hzy; simp
    · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
      exact hg z fun hzu => hψ z hzu hz
  simp only [atLeast, holds_allL, Fml.Holds, holds_neqAll]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    -- choose values of the `u`s covering `S`
    have hcard : Fintype.card {a // a ∈ S} ≤ Fintype.card {w // w ∈ us.toFinset} := by
      rw [Fintype.card_coe, Fintype.card_coe, List.toFinset_card_of_nodup hnd]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    let g : ℕ → A := fun w =>
      if h : ∃ a : {a // a ∈ S}, (e a : ℕ) = w then (Classical.choose h : {a // a ∈ S}) else s w
    have hg : ∀ w, w ∉ us → g w = s w := by
      intro w hw
      have : ¬ ∃ a : {a // a ∈ S}, (e a : ℕ) = w := by
        rintro ⟨a, ha⟩
        have := (e a).2
        rw [ha, List.mem_toFinset] at this
        exact hw this
      simp only [g, this, dite_false]
    obtain ⟨a, ha, hne⟩ := h g hg
    rw [Function.update_self] at hne
    have haS : a ∈ S := (key g hg a).mp ha
    have hex : ∃ b : {a // a ∈ S}, (e b : ℕ) = (e ⟨a, haS⟩ : ℕ) := ⟨_, rfl⟩
    have hspec := Classical.choose_spec hex
    have hb : Classical.choose hex = ⟨a, haS⟩ := e.injective (Subtype.ext hspec)
    have hu : ((e ⟨a, haS⟩ : {w // w ∈ us.toFinset}) : ℕ) ∈ us :=
      List.mem_toFinset.mp (e ⟨a, haS⟩).2
    apply hne _ hu
    have hyu : ((e ⟨a, haS⟩ : {w // w ∈ us.toFinset}) : ℕ) ≠ y := fun h' => hy (h' ▸ hu)
    rw [Function.update_of_ne hyu]
    simp only [g, hex, dite_true]
    rw [hb]
  · intro h g hg
    -- the values of the `u`s cover fewer than `|S|` elements
    have hlt : ((us.map g).toFinset).card < S.card := by
      calc ((us.map g).toFinset).card ≤ (us.map g).length := List.toFinset_card_le _
        _ = us.length := List.length_map _
        _ < S.card := by omega
    obtain ⟨a, haS, hau⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨a, (key g hg a).mpr haS, fun u hu => ?_⟩
    have hyu : u ≠ y := fun h' => hy (h' ▸ hu)
    rw [Function.update_self, Function.update_of_ne hyu]
    intro hau'
    apply hau
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨u, hu, hau'.symm⟩

/-! ## Distinct names -/

/-- `h` names `a₁, …, a_h` are pairwise distinct: `∃^{≥h}_y (y = a₁ ∨ ⋯ ∨ y = a_h)`, with
`us = [u₁, …, u_{h−1}]` auxiliary variables. -/
def distinct (y : ℕ) (us : List ℕ) (as : List ℕ) : Fml τ :=
  atLeast y us (bigOr (as.map fun a => .eq y a))

theorem size_distinct (y : ℕ) (us : List ℕ) (a : ℕ) (as : List ℕ) :
    (distinct y us (a :: as) : Fml τ).size = 2 * as.length + 3 * us.length + 2 := by
  simp only [distinct, size_atLeast, List.map_cons]
  rw [size_bigOr_cons]
  simp only [List.map_cons, List.map_map, List.sum_cons, List.length_map]
  have : (List.map (Fml.size ∘ fun a => (Fml.eq y a : Fml τ)) as).sum = as.length := by
    have : (Fml.size ∘ fun a => (Fml.eq y a : Fml τ)) = fun _ => 1 := rfl
    rw [this]
    simp
  simp only [Fml.size] at this ⊢
  omega

theorem free_distinct {y : ℕ} {us as : List ℕ} {z : ℕ} (h : (distinct y us as : Fml τ).Free z) :
    z ∈ as ∧ z ≠ y ∧ z ∉ us := by
  obtain ⟨h1, h2, h3⟩ := free_atLeast h
  obtain ⟨ψ, hψ, hz⟩ := free_bigOr h1
  rw [List.mem_map] at hψ
  obtain ⟨a, ha, rfl⟩ := hψ
  simp only [Fml.Free] at hz
  rcases hz with hz | hz
  · exact absurd hz.symm h2
  · exact ⟨hz ▸ ha, h2, h3⟩

open Classical in
/-- **Distinct names.** With `us.length + 1 = as.length`, `distinct y us as` holds exactly when
the values of the names in `as` are pairwise distinct. -/
theorem holds_distinct {A : Type*} [Fintype A] (I : τ.Interp A) {y : ℕ} {us as : List ℕ}
    (hnd : us.Nodup) (hy : y ∉ us) (has : ∀ u ∈ us, u ∉ as) (hlen : us.length + 1 = as.length)
    (hya : y ∉ as) (s : ℕ → A) :
    (distinct y us as : Fml τ).Holds I s ↔ (as.map s).Nodup := by
  have hψ : ∀ u ∈ us, ¬ (bigOr (as.map fun a => (Fml.eq y a : Fml τ))).Free u := by
    intro u hu hfree
    obtain ⟨ψ, hψ, hz⟩ := free_bigOr hfree
    rw [List.mem_map] at hψ
    obtain ⟨a, ha, rfl⟩ := hψ
    simp only [Fml.Free] at hz
    rcases hz with hz | hz
    · exact hy (hz ▸ hu)
    · exact has u hu (hz ▸ ha)
  rw [distinct, holds_atLeast I hnd hy hψ]
  have hset : (Finset.univ.filter fun c =>
      (bigOr (as.map fun a => (Fml.eq y a : Fml τ))).Holds I (Function.update s y c)) =
      (as.map s).toFinset := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_bigOr, List.mem_map,
      List.mem_toFinset]
    constructor
    · rintro ⟨ψ, ⟨a, ha, rfl⟩, hψ⟩
      simp only [Fml.Holds, Function.update_self] at hψ
      have hay : a ≠ y := fun h => hya (h ▸ ha)
      rw [Function.update_of_ne hay] at hψ
      exact ⟨a, ha, hψ.symm⟩
    · rintro ⟨a, ha, rfl⟩
      have hay : a ≠ y := fun h => hya (h ▸ ha)
      refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
      simp only [Fml.Holds, Function.update_self, Function.update_of_ne hay]
  rw [hset, hlen]
  constructor
  · intro h
    have h2 : (as.map s).toFinset.card = (as.map s).length := by
      have := List.toFinset_card_le (as.map s)
      rw [List.length_map] at this ⊢
      omega
    have h3 : ((as.map s : List A) : Multiset A).Nodup :=
      Multiset.toFinset_card_eq_card_iff_nodup.mp (by rw [Multiset.coe_card]; exact h2)
    exact Multiset.coe_nodup.mp h3
  · intro h
    rw [List.toFinset_card_of_nodup h, List.length_map]

end DescUnary

end OpenProblems
