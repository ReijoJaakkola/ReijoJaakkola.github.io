import OpenProblems.FO.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Lattice.Nat

/-!
# 014: syntactic tools for description complexity

This file collects the syntactic facts about first-order formulas in negation normal form
(`OpenProblems.FO.Fml`) that the two manuscripts of problem 014 use, *Graph description complexity*
and *Description complexity beyond graphs* (Theorem `new:polycomp`).

* Derived connectives: the closed formulas `top` and `bot`, conjunctions and disjunctions of lists
  and of finite families (`andL`, `orL`, `andF`, `orF`), and blocks of quantifiers over consecutive
  variables (`exs`, `alls`), with their sizes, free variables and semantics.
* The dual `neg φ` of a formula: it pushes a negation through `φ` (De Morgan), has the size of `φ`,
  and holds exactly when `φ` does not. It writes a biconditional in negation normal form.
* Systematic renaming of variables (`rename`). If the renaming is injective on the variables of
  `φ`, the renamed formula has the same size and the same models (`models_rename`). The variables
  of a sentence of size `L` are all quantified, so they are fewer than `L`
  (`card_vars_lt_of_sentence`); renaming them to `0, 1, …` gives an equivalent formula of the same
  size all of whose variables are below `L` (`exists_small_rename`). This is the "systematic
  renaming" of the lower-bound proofs of both manuscripts.
* Isomorphism: identity, inverse and composition (`isoRefl`, `isoSymm`, `isoTrans`), the setoid of
  isomorphism on the structures over a fixed domain, and the pullback of a structure along a
  bijection (`pull`). A structure isomorphic to `(A, J)` *is* the pullback of `J` along the
  isomorphism (`eq_pull_of_iso`).
* Description complexity. `descAll I` is the least size of a sentence that defines `I` up to
  isomorphism among all structures with a non-empty domain; `descCard n I` is the least size of a
  sentence defining `I` among the structures on `Fin n`. Both are `sInf`s, hence `0` when no
  defining sentence exists; every statement below about them is accompanied by the existence of
  a defining sentence, proved in `OpenProblems.DescGraph.Upper`.
-/

universe u v w

namespace OpenProblems

open Dissertation FO

namespace DescGraph

variable {τ : Vocab}

/-! ### Derived connectives -/

/-- `⊤`, as the closed formula `∀x₀ x₀ = x₀` (size 2). -/
def top : Fml τ := .all 0 (.eq 0 0)

/-- `⊥`, as the closed formula `∃x₀ x₀ ≠ x₀` (size 2). -/
def bot : Fml τ := .ex 0 (.neq 0 0)

section Semantics

variable {A : Type u} {I : τ.Interp A}

@[simp] theorem holds_top {s : ℕ → A} : (top : Fml τ).Holds I s := by
  simp [top, Fml.Holds]

@[simp] theorem not_holds_bot {s : ℕ → A} : ¬ (bot : Fml τ).Holds I s := by
  simp [bot, Fml.Holds]

end Semantics

@[simp] theorem size_top : (top : Fml τ).size = 2 := rfl

@[simp] theorem size_bot : (bot : Fml τ).size = 2 := rfl

@[simp] theorem not_free_top (z : ℕ) : ¬ (top : Fml τ).Free z := by
  simp only [top, Fml.Free]; omega

@[simp] theorem not_free_bot (z : ℕ) : ¬ (bot : Fml τ).Free z := by
  simp only [bot, Fml.Free]; omega

/-- The conjunction of a list of formulas, `⊤` for the empty list. -/
def andL : List (Fml τ) → Fml τ
  | [] => top
  | φ :: l => .and φ (andL l)

/-- The disjunction of a list of formulas, `⊥` for the empty list. -/
def orL : List (Fml τ) → Fml τ
  | [] => bot
  | φ :: l => .or φ (orL l)

section Lists

variable {A : Type u} {I : τ.Interp A} {s : ℕ → A}

theorem holds_andL : ∀ {l : List (Fml τ)}, (andL l).Holds I s ↔ ∀ φ ∈ l, φ.Holds I s
  | [] => by simp [andL]
  | φ :: l => by simp [andL, Fml.Holds, holds_andL]

theorem holds_orL : ∀ {l : List (Fml τ)}, (orL l).Holds I s ↔ ∃ φ ∈ l, φ.Holds I s
  | [] => by simp [orL]
  | φ :: l => by simp [orL, Fml.Holds, holds_orL]

end Lists

theorem size_andL : ∀ l : List (Fml τ), (andL l).size = (l.map fun φ => φ.size + 1).sum + 2
  | [] => rfl
  | φ :: l => by
      simp only [andL, Fml.size, size_andL l, List.map_cons, List.sum_cons]
      omega

theorem size_orL : ∀ l : List (Fml τ), (orL l).size = (l.map fun φ => φ.size + 1).sum + 2
  | [] => rfl
  | φ :: l => by
      simp only [orL, Fml.size, size_orL l, List.map_cons, List.sum_cons]
      omega

theorem free_andL {z : ℕ} : ∀ {l : List (Fml τ)}, (andL l).Free z → ∃ φ ∈ l, φ.Free z
  | [] => by simp [andL]
  | φ :: l => by
      simp only [andL, Fml.Free, List.mem_cons, exists_eq_or_imp]
      rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (free_andL h)

theorem free_orL {z : ℕ} : ∀ {l : List (Fml τ)}, (orL l).Free z → ∃ φ ∈ l, φ.Free z
  | [] => by simp [orL]
  | φ :: l => by
      simp only [orL, Fml.Free, List.mem_cons, exists_eq_or_imp]
      rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (free_orL h)

/-- The conjunction of the formulas `f a`, `a ∈ s`. -/
noncomputable def andF {α : Type v} (s : Finset α) (f : α → Fml τ) : Fml τ :=
  andL (s.toList.map f)

/-- The disjunction of the formulas `f a`, `a ∈ s`. -/
noncomputable def orF {α : Type v} (s : Finset α) (f : α → Fml τ) : Fml τ :=
  orL (s.toList.map f)

section Families

variable {α : Type v} {s : Finset α} {f : α → Fml τ}

theorem holds_andF {A : Type u} {I : τ.Interp A} {v : ℕ → A} :
    (andF s f).Holds I v ↔ ∀ a ∈ s, (f a).Holds I v := by
  simp [andF, holds_andL]

theorem holds_orF {A : Type u} {I : τ.Interp A} {v : ℕ → A} :
    (orF s f).Holds I v ↔ ∃ a ∈ s, (f a).Holds I v := by
  simp [orF, holds_orL]

theorem size_andF : (andF s f).size = ∑ a ∈ s, ((f a).size + 1) + 2 := by
  rw [andF, size_andL, List.map_map]
  congr 1
  exact Finset.sum_map_toList s _

theorem size_orF : (orF s f).size = ∑ a ∈ s, ((f a).size + 1) + 2 := by
  rw [orF, size_orL, List.map_map]
  congr 1
  exact Finset.sum_map_toList s _

theorem free_andF {z : ℕ} (h : (andF s f).Free z) : ∃ a ∈ s, (f a).Free z := by
  obtain ⟨φ, hφ, hz⟩ := free_andL h
  simp only [List.mem_map, Finset.mem_toList] at hφ
  obtain ⟨a, ha, rfl⟩ := hφ
  exact ⟨a, ha, hz⟩

theorem free_orF {z : ℕ} (h : (orF s f).Free z) : ∃ a ∈ s, (f a).Free z := by
  obtain ⟨φ, hφ, hz⟩ := free_orL h
  simp only [List.mem_map, Finset.mem_toList] at hφ
  obtain ⟨a, ha, rfl⟩ := hφ
  exact ⟨a, ha, hz⟩

end Families

/-! ### Blocks of quantifiers -/

/-- `∃x_b ∃x_{b+1} ⋯ ∃x_{b+k-1} φ`. -/
def exs : ℕ → ℕ → Fml τ → Fml τ
  | _, 0, φ => φ
  | b, k + 1, φ => .ex b (exs (b + 1) k φ)

/-- `∀x_b ∀x_{b+1} ⋯ ∀x_{b+k-1} φ`. -/
def alls : ℕ → ℕ → Fml τ → Fml τ
  | _, 0, φ => φ
  | b, k + 1, φ => .all b (alls (b + 1) k φ)

section Blocks

variable {A : Type u} {I : τ.Interp A}

/-- `∃x_b ⋯ ∃x_{b+k-1} φ` holds under `s` iff `φ` holds under some assignment that agrees with
`s` outside the variables `b, …, b+k-1`. -/
theorem holds_exs (φ : Fml τ) : ∀ (b k : ℕ) (s : ℕ → A), (exs b k φ).Holds I s ↔
    ∃ t : ℕ → A, (∀ z, (z < b ∨ b + k ≤ z) → t z = s z) ∧ φ.Holds I t
  | b, 0, s => by
      simp only [exs]
      constructor
      · intro h
        exact ⟨s, fun _ _ => rfl, h⟩
      · rintro ⟨t, ht, h⟩
        have : t = s := funext fun z => ht z (by omega)
        rwa [this] at h
  | b, k + 1, s => by
      simp only [exs, Fml.Holds]
      constructor
      · rintro ⟨a, h⟩
        obtain ⟨t, ht, h⟩ := (holds_exs φ (b + 1) k _).1 h
        refine ⟨t, fun z hz => ?_, h⟩
        rw [ht z (by omega), Function.update_of_ne (by omega)]
      · rintro ⟨t, ht, h⟩
        refine ⟨t b, (holds_exs φ (b + 1) k _).2 ⟨t, fun z hz => ?_, h⟩⟩
        by_cases hzb : z = b
        · subst hzb
          simp
        · rw [Function.update_of_ne hzb]
          exact ht z (by omega)

/-- `∀x_b ⋯ ∀x_{b+k-1} φ` holds under `s` iff `φ` holds under every assignment that agrees with
`s` outside the variables `b, …, b+k-1`. -/
theorem holds_alls (φ : Fml τ) : ∀ (b k : ℕ) (s : ℕ → A), (alls b k φ).Holds I s ↔
    ∀ t : ℕ → A, (∀ z, (z < b ∨ b + k ≤ z) → t z = s z) → φ.Holds I t
  | b, 0, s => by
      simp only [alls]
      constructor
      · intro h t ht
        have : t = s := funext fun z => ht z (by omega)
        rwa [this]
      · intro h
        exact h s fun _ _ => rfl
  | b, k + 1, s => by
      simp only [alls, Fml.Holds]
      constructor
      · intro h t ht
        refine (holds_alls φ (b + 1) k _).1 (h (t b)) t fun z hz => ?_
        by_cases hzb : z = b
        · subst hzb
          simp
        · rw [Function.update_of_ne hzb]
          exact ht z (by omega)
      · intro h a
        refine (holds_alls φ (b + 1) k _).2 fun t ht => h t fun z hz => ?_
        rw [ht z (by omega), Function.update_of_ne (by omega)]

end Blocks

theorem size_exs (φ : Fml τ) : ∀ b k : ℕ, (exs b k φ).size = φ.size + k
  | _, 0 => rfl
  | b, k + 1 => by simp only [exs, Fml.size, size_exs φ (b + 1) k]; omega

theorem size_alls (φ : Fml τ) : ∀ b k : ℕ, (alls b k φ).size = φ.size + k
  | _, 0 => rfl
  | b, k + 1 => by simp only [alls, Fml.size, size_alls φ (b + 1) k]; omega

theorem free_exs (φ : Fml τ) : ∀ (b k z : ℕ), (exs b k φ).Free z → (z < b ∨ b + k ≤ z) ∧ φ.Free z
  | _, 0, z, h => ⟨by omega, h⟩
  | b, k + 1, z, h => by
      simp only [exs, Fml.Free] at h
      obtain ⟨hzb, h⟩ := h
      obtain ⟨hz, h⟩ := free_exs φ (b + 1) k z h
      exact ⟨by omega, h⟩

theorem free_alls (φ : Fml τ) : ∀ (b k z : ℕ), (alls b k φ).Free z → (z < b ∨ b + k ≤ z) ∧ φ.Free z
  | _, 0, z, h => ⟨by omega, h⟩
  | b, k + 1, z, h => by
      simp only [alls, Fml.Free] at h
      obtain ⟨hzb, h⟩ := h
      obtain ⟨hz, h⟩ := free_alls φ (b + 1) k z h
      exact ⟨by omega, h⟩

/-! ### The dual of a formula -/

/-- The dual of `φ`: the negation of `φ` pushed to the literals. -/
def neg : Fml τ → Fml τ
  | .rel R xs => .nrel R xs
  | .nrel R xs => .rel R xs
  | .eq x y => .neq x y
  | .neq x y => .eq x y
  | .and φ ψ => .or (neg φ) (neg ψ)
  | .or φ ψ => .and (neg φ) (neg ψ)
  | .ex x φ => .all x (neg φ)
  | .all x φ => .ex x (neg φ)

theorem holds_neg {A : Type u} {I : τ.Interp A} :
    ∀ (φ : Fml τ) (s : ℕ → A), (neg φ).Holds I s ↔ ¬ φ.Holds I s
  | .rel R xs, s => by simp [neg, Fml.Holds]
  | .nrel R xs, s => by simp [neg, Fml.Holds]
  | .eq x y, s => by simp [neg, Fml.Holds]
  | .neq x y, s => by simp [neg, Fml.Holds]
  | .and φ ψ, s => by
      simp only [neg, Fml.Holds, holds_neg φ, holds_neg ψ]
      tauto
  | .or φ ψ, s => by
      simp only [neg, Fml.Holds, holds_neg φ, holds_neg ψ]
      tauto
  | .ex x φ, s => by simp [neg, Fml.Holds, holds_neg φ]
  | .all x φ, s => by simp [neg, Fml.Holds, holds_neg φ]

theorem size_neg : ∀ φ : Fml τ, (neg φ).size = φ.size
  | .rel _ _ => rfl
  | .nrel _ _ => rfl
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and φ ψ => by simp [neg, Fml.size, size_neg φ, size_neg ψ]
  | .or φ ψ => by simp [neg, Fml.size, size_neg φ, size_neg ψ]
  | .ex _ φ => by simp [neg, Fml.size, size_neg φ]
  | .all _ φ => by simp [neg, Fml.size, size_neg φ]

theorem free_neg (z : ℕ) : ∀ φ : Fml τ, (neg φ).Free z ↔ φ.Free z
  | .rel _ _ => Iff.rfl
  | .nrel _ _ => Iff.rfl
  | .eq _ _ => Iff.rfl
  | .neq _ _ => Iff.rfl
  | .and φ ψ => by simp only [neg, Fml.Free, free_neg z φ, free_neg z ψ]
  | .or φ ψ => by simp only [neg, Fml.Free, free_neg z φ, free_neg z ψ]
  | .ex _ φ => by simp only [neg, Fml.Free, free_neg z φ]
  | .all _ φ => by simp only [neg, Fml.Free, free_neg z φ]

/-! ### Variables, coincidence and renaming -/

/-- All variables of `φ`: those in its literals and those it quantifies. -/
def vars : Fml τ → Finset ℕ
  | .rel _ xs => Finset.univ.image xs
  | .nrel _ xs => Finset.univ.image xs
  | .eq x y => {x, y}
  | .neq x y => {x, y}
  | .and φ ψ => vars φ ∪ vars ψ
  | .or φ ψ => vars φ ∪ vars ψ
  | .ex x φ => insert x (vars φ)
  | .all x φ => insert x (vars φ)

/-- The quantified variables of `φ`. -/
def qvars : Fml τ → Finset ℕ
  | .rel _ _ => ∅
  | .nrel _ _ => ∅
  | .eq _ _ => ∅
  | .neq _ _ => ∅
  | .and φ ψ => qvars φ ∪ qvars ψ
  | .or φ ψ => qvars φ ∪ qvars ψ
  | .ex x φ => insert x (qvars φ)
  | .all x φ => insert x (qvars φ)

/-- A formula has at least one literal, so it quantifies fewer than `size` variables. -/
theorem card_qvars_lt : ∀ φ : Fml τ, (qvars φ).card < φ.size
  | .rel _ _ => by simp [qvars, Fml.size]
  | .nrel _ _ => by simp [qvars, Fml.size]
  | .eq _ _ => by simp [qvars, Fml.size]
  | .neq _ _ => by simp [qvars, Fml.size]
  | .and φ ψ => by
      have := Finset.card_union_le (qvars φ) (qvars ψ)
      have := card_qvars_lt φ
      have := card_qvars_lt ψ
      simp only [qvars, Fml.size]; omega
  | .or φ ψ => by
      have := Finset.card_union_le (qvars φ) (qvars ψ)
      have := card_qvars_lt φ
      have := card_qvars_lt ψ
      simp only [qvars, Fml.size]; omega
  | .ex x φ => by
      have := Finset.card_insert_le x (qvars φ)
      have := card_qvars_lt φ
      simp only [qvars, Fml.size]; omega
  | .all x φ => by
      have := Finset.card_insert_le x (qvars φ)
      have := card_qvars_lt φ
      simp only [qvars, Fml.size]; omega

/-- Every variable of `φ` is free in `φ` or quantified in `φ`. -/
theorem free_or_mem_qvars : ∀ (φ : Fml τ) {z : ℕ}, z ∈ vars φ → φ.Free z ∨ z ∈ qvars φ
  | .rel _ xs, z, h => by
      simp only [vars, Finset.mem_image, Finset.mem_univ, true_and] at h
      exact Or.inl h
  | .nrel _ xs, z, h => by
      simp only [vars, Finset.mem_image, Finset.mem_univ, true_and] at h
      exact Or.inl h
  | .eq x y, z, h => by
      simp only [vars, Finset.mem_insert, Finset.mem_singleton] at h
      left; simp only [Fml.Free]; omega
  | .neq x y, z, h => by
      simp only [vars, Finset.mem_insert, Finset.mem_singleton] at h
      left; simp only [Fml.Free]; omega
  | .and φ ψ, z, h => by
      simp only [vars, Finset.mem_union] at h
      simp only [Fml.Free, qvars, Finset.mem_union]
      rcases h with h | h
      · rcases free_or_mem_qvars φ h with h | h <;> tauto
      · rcases free_or_mem_qvars ψ h with h | h <;> tauto
  | .or φ ψ, z, h => by
      simp only [vars, Finset.mem_union] at h
      simp only [Fml.Free, qvars, Finset.mem_union]
      rcases h with h | h
      · rcases free_or_mem_qvars φ h with h | h <;> tauto
      · rcases free_or_mem_qvars ψ h with h | h <;> tauto
  | .ex x φ, z, h => by
      simp only [vars, Finset.mem_insert] at h
      simp only [Fml.Free, qvars, Finset.mem_insert]
      by_cases hzx : z = x
      · exact Or.inr (Or.inl hzx)
      · rcases h with h | h
        · exact absurd h hzx
        · rcases free_or_mem_qvars φ h with h | h
          · exact Or.inl ⟨hzx, h⟩
          · exact Or.inr (Or.inr h)
  | .all x φ, z, h => by
      simp only [vars, Finset.mem_insert] at h
      simp only [Fml.Free, qvars, Finset.mem_insert]
      by_cases hzx : z = x
      · exact Or.inr (Or.inl hzx)
      · rcases h with h | h
        · exact absurd h hzx
        · rcases free_or_mem_qvars φ h with h | h
          · exact Or.inl ⟨hzx, h⟩
          · exact Or.inr (Or.inr h)

/-- A sentence of size `L` has fewer than `L` variables: they are all quantified. -/
theorem card_vars_lt_of_sentence {φ : Fml τ} (hφ : φ.IsSentence) : (vars φ).card < φ.size := by
  have hsub : vars φ ⊆ qvars φ := by
    intro z hz
    rcases free_or_mem_qvars φ hz with h | h
    · exact absurd h (hφ z)
    · exact h
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (card_qvars_lt φ)

/-- Coincidence: the truth of `φ` depends only on the values of its variables. -/
theorem holds_congr {A : Type u} {I : τ.Interp A} :
    ∀ (φ : Fml τ) {s s' : ℕ → A}, (∀ z ∈ vars φ, s z = s' z) → (φ.Holds I s ↔ φ.Holds I s')
  | .rel R xs, s, s', h => by
      have : s ∘ xs = s' ∘ xs := funext fun i => h _ (by simp [vars])
      simp only [Fml.Holds, this]
  | .nrel R xs, s, s', h => by
      have : s ∘ xs = s' ∘ xs := funext fun i => h _ (by simp [vars])
      simp only [Fml.Holds, this]
  | .eq x y, s, s', h => by
      simp only [Fml.Holds, h x (by simp [vars]), h y (by simp [vars])]
  | .neq x y, s, s', h => by
      simp only [Fml.Holds, h x (by simp [vars]), h y (by simp [vars])]
  | .and φ ψ, s, s', h => by
      simp only [Fml.Holds]
      rw [holds_congr φ fun z hz => h z (by simp [vars, hz]),
        holds_congr ψ fun z hz => h z (by simp [vars, hz])]
  | .or φ ψ, s, s', h => by
      simp only [Fml.Holds]
      rw [holds_congr φ fun z hz => h z (by simp [vars, hz]),
        holds_congr ψ fun z hz => h z (by simp [vars, hz])]
  | .ex x φ, s, s', h => by
      simp only [Fml.Holds]
      refine exists_congr fun a => holds_congr φ fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
        exact h z (by simp [vars, hz])
  | .all x φ, s, s', h => by
      simp only [Fml.Holds]
      refine forall_congr' fun a => holds_congr φ fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
        exact h z (by simp [vars, hz])

/-- Renaming every variable occurrence, free or bound, by `ρ`. -/
def rename (ρ : ℕ → ℕ) : Fml τ → Fml τ
  | .rel R xs => .rel R (ρ ∘ xs)
  | .nrel R xs => .nrel R (ρ ∘ xs)
  | .eq x y => .eq (ρ x) (ρ y)
  | .neq x y => .neq (ρ x) (ρ y)
  | .and φ ψ => .and (rename ρ φ) (rename ρ ψ)
  | .or φ ψ => .or (rename ρ φ) (rename ρ ψ)
  | .ex x φ => .ex (ρ x) (rename ρ φ)
  | .all x φ => .all (ρ x) (rename ρ φ)

theorem size_rename (ρ : ℕ → ℕ) : ∀ φ : Fml τ, (rename ρ φ).size = φ.size
  | .rel _ _ => rfl
  | .nrel _ _ => rfl
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and φ ψ => by simp [rename, Fml.size, size_rename ρ φ, size_rename ρ ψ]
  | .or φ ψ => by simp [rename, Fml.size, size_rename ρ φ, size_rename ρ ψ]
  | .ex _ φ => by simp [rename, Fml.size, size_rename ρ φ]
  | .all _ φ => by simp [rename, Fml.size, size_rename ρ φ]

theorem vars_rename (ρ : ℕ → ℕ) : ∀ φ : Fml τ, vars (rename ρ φ) = (vars φ).image ρ
  | .rel _ xs => by simp [rename, vars, Finset.image_image]
  | .nrel _ xs => by simp [rename, vars, Finset.image_image]
  | .eq x y => by simp [rename, vars, Finset.image_insert]
  | .neq x y => by simp [rename, vars, Finset.image_insert]
  | .and φ ψ => by simp [rename, vars, vars_rename ρ φ, vars_rename ρ ψ, Finset.image_union]
  | .or φ ψ => by simp [rename, vars, vars_rename ρ φ, vars_rename ρ ψ, Finset.image_union]
  | .ex x φ => by simp [rename, vars, vars_rename ρ φ, Finset.image_insert]
  | .all x φ => by simp [rename, vars, vars_rename ρ φ, Finset.image_insert]

/-- Renaming by a map that is injective on the variables of `φ` commutes with assignments. -/
theorem holds_rename {A : Type u} {I : τ.Interp A} (ρ : ℕ → ℕ) :
    ∀ (φ : Fml τ), Set.InjOn ρ (vars φ : Set ℕ) → ∀ s : ℕ → A,
      ((rename ρ φ).Holds I s ↔ φ.Holds I (s ∘ ρ))
  | .rel R xs, _, s => Iff.rfl
  | .nrel R xs, _, s => Iff.rfl
  | .eq x y, _, s => Iff.rfl
  | .neq x y, _, s => Iff.rfl
  | .and φ ψ, hρ, s => by
      simp only [rename, Fml.Holds]
      rw [holds_rename ρ φ (hρ.mono (by simp [vars])) s,
        holds_rename ρ ψ (hρ.mono (by simp [vars])) s]
  | .or φ ψ, hρ, s => by
      simp only [rename, Fml.Holds]
      rw [holds_rename ρ φ (hρ.mono (by simp [vars])) s,
        holds_rename ρ ψ (hρ.mono (by simp [vars])) s]
  | .ex x φ, hρ, s => by
      simp only [rename, Fml.Holds]
      refine exists_congr fun a => ?_
      rw [holds_rename ρ φ (hρ.mono (by simp [vars])) _]
      refine holds_congr φ fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · have hne : ρ z ≠ ρ x := fun he =>
          hzx (hρ (by simp [vars, hz]) (by simp [vars]) he)
        simp [Function.update_of_ne hne, Function.update_of_ne hzx]
  | .all x φ, hρ, s => by
      simp only [rename, Fml.Holds]
      refine forall_congr' fun a => ?_
      rw [holds_rename ρ φ (hρ.mono (by simp [vars])) _]
      refine holds_congr φ fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · have hne : ρ z ≠ ρ x := fun he =>
          hzx (hρ (by simp [vars, hz]) (by simp [vars]) he)
        simp [Function.update_of_ne hne, Function.update_of_ne hzx]

/-- Renaming by a map that is injective on the variables of `φ` preserves the models. -/
theorem models_rename {A : Type u} {I : τ.Interp A} {ρ : ℕ → ℕ} {φ : Fml τ}
    (hρ : Set.InjOn ρ (vars φ : Set ℕ)) : Models I (rename ρ φ) ↔ Models I φ := by
  constructor
  · intro h s
    let t : ℕ → A := fun w => s (Function.invFunOn ρ (vars φ : Set ℕ) w)
    have ht := (holds_rename ρ φ hρ t).1 (h t)
    refine (holds_congr φ fun z hz => ?_).1 ht
    simp only [t, Function.comp]
    rw [hρ.leftInvOn_invFunOn hz]
  · intro h s
    exact (holds_rename ρ φ hρ s).2 (h _)

/-- **Systematic renaming.** Every formula `φ` has a renaming of the same size, with the same
models, all of whose variables are smaller than the number of variables of `φ`. -/
theorem exists_small_rename (φ : Fml τ) :
    ∃ φ' : Fml τ, φ'.size = φ.size ∧ (∀ z ∈ vars φ', z < (vars φ).card) ∧
      ∀ {A : Type u} (I : τ.Interp A), Models I φ' ↔ Models I φ := by
  classical
  let e := (vars φ).orderIsoOfFin rfl
  let ρ : ℕ → ℕ := fun z => if h : z ∈ vars φ then (e.symm ⟨z, h⟩ : ℕ) else 0
  have hρ : Set.InjOn ρ (vars φ : Set ℕ) := by
    intro z hz z' hz' he
    simp only [Finset.mem_coe] at hz hz'
    simp only [ρ, hz, hz', dite_true] at he
    have := e.symm.injective (Fin.ext he)
    simpa using this
  refine ⟨rename ρ φ, size_rename ρ φ, fun z hz => ?_, fun I => models_rename hρ⟩
  rw [vars_rename, Finset.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  simp only [ρ, hy, dite_true]
  exact (e.symm ⟨y, hy⟩).isLt

/-! ### Isomorphism -/

section Iso

variable {A : Type u} {B : Type v} {C : Type w}

/-- The identity isomorphism. -/
def isoRefl (I : τ.Interp A) : Iso I I := ⟨Equiv.refl A, fun _ _ => Iff.rfl⟩

/-- The inverse of an isomorphism. -/
def isoSymm {I : τ.Interp A} {J : τ.Interp B} (e : Iso I J) : Iso J I where
  toEquiv := e.toEquiv.symm
  map_rel R v := by
    rw [e.map_rel R (e.toEquiv.symm ∘ v)]
    have : e.toEquiv ∘ (e.toEquiv.symm ∘ v) = v := by
      funext i; simp
    rw [this]

/-- The composition of isomorphisms. -/
def isoTrans {I : τ.Interp A} {J : τ.Interp B} {K : τ.Interp C} (e : Iso I J) (f : Iso J K) :
    Iso I K where
  toEquiv := e.toEquiv.trans f.toEquiv
  map_rel R v := (e.map_rel R v).trans (f.map_rel R _)

/-- The pullback of `J` along the bijection `e`: the structure on `A` that makes `e` an
isomorphism onto `(B, J)`. -/
def pull (e : A ≃ B) (J : τ.Interp B) : τ.Interp A := fun R v => J R (e ∘ v)

/-- `e` is an isomorphism from the pullback of `J` along `e` to `J`. -/
def isoPull (e : A ≃ B) (J : τ.Interp B) : Iso (pull e J) J := ⟨e, fun _ _ => Iff.rfl⟩

/-- A structure isomorphic to `(B, J)` is the pullback of `J` along the isomorphism. -/
theorem eq_pull_of_iso {I : τ.Interp A} {J : τ.Interp B} (e : Iso I J) : I = pull e.toEquiv J := by
  funext R v
  exact propext (e.map_rel R v)

end Iso

/-- Isomorphism, as an equivalence relation on the structures over the domain `A`. -/
def isoSetoid (A : Type u) : Setoid (τ.Interp A) where
  r I J := Nonempty (Iso I J)
  iseqv := ⟨fun I => ⟨isoRefl I⟩, fun ⟨e⟩ => ⟨isoSymm e⟩, fun ⟨e⟩ ⟨f⟩ => ⟨isoTrans e f⟩⟩

/-! ### Defining sentences and description complexity -/

/-- `DefinesAmongAll` depends only on the isomorphism type of the defined structure. -/
theorem definesAmongAll_congr {φ : Fml τ} {A A' : Type} {I : τ.Interp A} {I' : τ.Interp A'}
    (e : Iso I I') : DefinesAmongAll φ I ↔ DefinesAmongAll φ I' := by
  unfold DefinesAmongAll
  refine and_congr Iff.rfl (forall_congr' fun B => forall_congr' fun _ => forall_congr' fun J => ?_)
  refine iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨f⟩; exact ⟨isoTrans f e⟩
  · rintro ⟨f⟩; exact ⟨isoTrans f (isoSymm e)⟩

/-- `DefinesAmongCard` depends only on the isomorphism type of the defined structure. -/
theorem definesAmongCard_congr {φ : Fml τ} {n : ℕ} {A A' : Type} {I : τ.Interp A}
    {I' : τ.Interp A'} (e : Iso I I') : DefinesAmongCard φ n I ↔ DefinesAmongCard φ n I' := by
  unfold DefinesAmongCard
  refine and_congr Iff.rfl (forall_congr' fun J => ?_)
  constructor
  · intro h
    rw [h]
    constructor
    · rintro ⟨f⟩; exact ⟨isoTrans f e⟩
    · rintro ⟨f⟩; exact ⟨isoTrans f (isoSymm e)⟩
  · intro h
    rw [h]
    constructor
    · rintro ⟨f⟩; exact ⟨isoTrans f (isoSymm e)⟩
    · rintro ⟨f⟩; exact ⟨isoTrans f e⟩

/-- A sentence defining a structure among all structures with a non-empty domain defines it
among the structures on `Fin n`, `n ≥ 1`. -/
theorem DefinesAmongAll.amongCard {φ : Fml τ} {A : Type} {I : τ.Interp A} {n : ℕ} (hn : 0 < n)
    (h : DefinesAmongAll φ I) : DefinesAmongCard φ n I :=
  ⟨h.1, fun J => h.2 (Fin n) ⟨⟨0, hn⟩⟩ J⟩

/-- The *description complexity* of `(A, I)`: the least size of a sentence that defines `(A, I)` up
to isomorphism among all structures with a non-empty domain (`0` if there is none). -/
noncomputable def descAll {A : Type} (I : τ.Interp A) : ℕ :=
  sInf {k | ∃ φ : Fml τ, DefinesAmongAll φ I ∧ φ.size = k}

/-- The description complexity of `(A, I)` among the structures on `Fin n`: the least size of a
sentence that defines `(A, I)` up to isomorphism among the structures on `Fin n` (`0` if there is
none). -/
noncomputable def descCard (n : ℕ) {A : Type} (I : τ.Interp A) : ℕ :=
  sInf {k | ∃ φ : Fml τ, DefinesAmongCard φ n I ∧ φ.size = k}

theorem descAll_le {φ : Fml τ} {A : Type} {I : τ.Interp A} (h : DefinesAmongAll φ I) :
    descAll I ≤ φ.size :=
  Nat.sInf_le ⟨φ, h, rfl⟩

theorem descCard_le {φ : Fml τ} {n : ℕ} {A : Type} {I : τ.Interp A} (h : DefinesAmongCard φ n I) :
    descCard n I ≤ φ.size :=
  Nat.sInf_le ⟨φ, h, rfl⟩

theorem exists_descAll {A : Type} {I : τ.Interp A} (h : ∃ φ : Fml τ, DefinesAmongAll φ I) :
    ∃ φ : Fml τ, DefinesAmongAll φ I ∧ φ.size = descAll I := by
  obtain ⟨φ, hφ⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ φ : Fml τ, DefinesAmongAll φ I ∧ φ.size = k}) ⟨_, φ, hφ, rfl⟩

theorem exists_descCard {n : ℕ} {A : Type} {I : τ.Interp A}
    (h : ∃ φ : Fml τ, DefinesAmongCard φ n I) :
    ∃ φ : Fml τ, DefinesAmongCard φ n I ∧ φ.size = descCard n I := by
  obtain ⟨φ, hφ⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ φ : Fml τ, DefinesAmongCard φ n I ∧ φ.size = k}) ⟨_, φ, hφ, rfl⟩

/-- Defining among `n`-element structures is easier than defining among all structures. -/
theorem descCard_le_descAll {n : ℕ} (hn : 0 < n) {A : Type} {I : τ.Interp A}
    (h : ∃ φ : Fml τ, DefinesAmongAll φ I) : descCard n I ≤ descAll I := by
  obtain ⟨φ, hφ, hs⟩ := exists_descAll h
  rw [← hs]
  exact descCard_le (DefinesAmongAll.amongCard hn hφ)

theorem descAll_congr {A A' : Type} {I : τ.Interp A} {I' : τ.Interp A'} (e : Iso I I') :
    descAll I = descAll I' := by
  have : {k | ∃ φ : Fml τ, DefinesAmongAll φ I ∧ φ.size = k} =
      {k | ∃ φ : Fml τ, DefinesAmongAll φ I' ∧ φ.size = k} := by
    ext k
    exact exists_congr fun φ => and_congr (definesAmongAll_congr e) Iff.rfl
  unfold descAll
  rw [this]

theorem descCard_congr {n : ℕ} {A A' : Type} {I : τ.Interp A} {I' : τ.Interp A'}
    (e : Iso I I') : descCard n I = descCard n I' := by
  have : {k | ∃ φ : Fml τ, DefinesAmongCard φ n I ∧ φ.size = k} =
      {k | ∃ φ : Fml τ, DefinesAmongCard φ n I' ∧ φ.size = k} := by
    ext k
    exact exists_congr fun φ => and_congr (definesAmongCard_congr e) Iff.rfl
  unfold descCard
  rw [this]

end DescGraph

end OpenProblems
