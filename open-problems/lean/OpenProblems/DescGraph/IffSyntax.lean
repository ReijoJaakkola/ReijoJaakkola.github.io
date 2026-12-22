import OpenProblems.DescGraph.Full

/-!
# 014: a syntax with the biconditional

*Graph description complexity* charges atoms, connectives and quantifiers at unit cost without
listing the connectives. This file and the files `OpenProblems.DescGraph.IffCount` and
`OpenProblems.DescGraph.Iff` treat the syntax `BFml τ` with the atoms `R(x̄)` and `x = y`, the
constants `⊤` and `⊥`, negation, the binary connectives `∧`, `∨`, `→` and `↔`, and the quantifiers
`∃` and `∀`; every atom, constant, connective and quantifier has size one. Writing a biconditional
in negation normal form can double the size at every nesting level, so the lower bounds for this
syntax are proved by counting its own sentences (`OpenProblems.DescGraph.IffCount`).

This file gives the semantics, the free variables, the sentences and the defining notions of
`BFml`: among all structures with a non-empty domain, among the structures on `Fin n`, and among
the simple graphs on `Fin n`.

* **Renaming** (`BFml.exists_small_rename`). Every formula has a renaming of the same size and with
  the same models all of whose variables are below the number of its variables; a sentence of size
  `L` has fewer than `L` variables (`BFml.card_vars_lt_of_sentence`).
* **Embeddings.** A formula of negation normal form (`OpenProblems.FO.Fml`) becomes a formula of
  `BFml` when `¬` is written in front of its negated atoms; this at most doubles the size
  (`BFml.ofFml`, `BFml.size_ofFml_le`). A formula of `FFml` (`OpenProblems.DescGraph.Full`) is a
  formula of `BFml` of the same size (`BFml.ofFFml`, `BFml.size_ofFFml`). Both embeddings preserve
  satisfaction and free variables.
* **Description complexity.** `bdescAll`, `bdescCard` and `bdescGraph` are the least sizes of
  `BFml`-sentences defining a structure among all structures with a non-empty domain, among the
  structures on `Fin n`, and a simple graph among the simple graphs on `Fin n`. For structures on
  `Fin n` (with `n ≥ 1` for the last two), `bdescAll ≤ fdescAll ≤ 2 descAll`,
  `bdescCard ≤ fdescCard ≤ 2 descCard` and `bdescGraph ≤ fdescGraph ≤ 2 descGraph`
  (`bdescAll_le_fdescAll`, `bdescAll_le_two_mul` and their analogues), and
  `bdescGraph n G ≤ bdescCard n G ≤ bdescAll G` (`bdescGraph_le_bdescCard`,
  `bdescCard_le_bdescAll`).
-/

universe u

namespace OpenProblems

open Dissertation FO

namespace DescGraph

variable {τ : Vocab}

/-- First-order formulas with the constants `⊤` and `⊥`, negation and the binary connectives
`∧`, `∨`, `→` and `↔`. -/
inductive BFml (τ : Vocab) : Type
  | rel (R : τ.Sym) (xs : Fin (τ.arity R) → ℕ)
  | eq (x y : ℕ)
  | top
  | bot
  | not (φ : BFml τ)
  | and (φ ψ : BFml τ)
  | or (φ ψ : BFml τ)
  | imp (φ ψ : BFml τ)
  | iff (φ ψ : BFml τ)
  | ex (x : ℕ) (φ : BFml τ)
  | all (x : ℕ) (φ : BFml τ)

namespace BFml

/-- Size: every atom, constant, connective and quantifier counts one. -/
def size : BFml τ → ℕ
  | .rel _ _ => 1
  | .eq _ _ => 1
  | .top => 1
  | .bot => 1
  | .not φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .imp φ ψ => φ.size + ψ.size + 1
  | .iff φ ψ => φ.size + ψ.size + 1
  | .ex _ φ => φ.size + 1
  | .all _ φ => φ.size + 1

theorem size_pos (φ : BFml τ) : 0 < φ.size := by
  cases φ <;> simp only [size] <;> omega

/-- `z` occurs free. -/
def Free : BFml τ → ℕ → Prop
  | .rel _ xs, z => ∃ i, xs i = z
  | .eq x y, z => x = z ∨ y = z
  | .top, _ => False
  | .bot, _ => False
  | .not φ, z => φ.Free z
  | .and φ ψ, z => φ.Free z ∨ ψ.Free z
  | .or φ ψ, z => φ.Free z ∨ ψ.Free z
  | .imp φ ψ, z => φ.Free z ∨ ψ.Free z
  | .iff φ ψ, z => φ.Free z ∨ ψ.Free z
  | .ex x φ, z => z ≠ x ∧ φ.Free z
  | .all x φ, z => z ≠ x ∧ φ.Free z

/-- No variable occurs free. -/
def IsSentence (φ : BFml τ) : Prop := ∀ z, ¬ φ.Free z

/-- Satisfaction under an assignment. -/
def Holds {A : Type u} (I : τ.Interp A) : BFml τ → (ℕ → A) → Prop
  | .rel R xs, s => I R (s ∘ xs)
  | .eq x y, s => s x = s y
  | .top, _ => True
  | .bot, _ => False
  | .not φ, s => ¬ φ.Holds I s
  | .and φ ψ, s => φ.Holds I s ∧ ψ.Holds I s
  | .or φ ψ, s => φ.Holds I s ∨ ψ.Holds I s
  | .imp φ ψ, s => φ.Holds I s → ψ.Holds I s
  | .iff φ ψ, s => (φ.Holds I s ↔ ψ.Holds I s)
  | .ex x φ, s => ∃ a, φ.Holds I (Function.update s x a)
  | .all x φ, s => ∀ a, φ.Holds I (Function.update s x a)

/-- Truth under every assignment. -/
def Models {A : Type u} (I : τ.Interp A) (φ : BFml τ) : Prop := ∀ s : ℕ → A, φ.Holds I s

/-- `φ` defines `(A, I)` up to isomorphism among all structures with a non-empty domain. -/
def DefinesAmongAll (φ : BFml τ) {A : Type} (I : τ.Interp A) : Prop :=
  φ.IsSentence ∧ ∀ (B : Type) (_ : Nonempty B) (J : τ.Interp B), Models J φ ↔ Nonempty (Iso J I)

/-- `φ` defines `(A, I)` up to isomorphism among the structures on `Fin n`. -/
def DefinesAmongCard (φ : BFml τ) (n : ℕ) {A : Type} (I : τ.Interp A) : Prop :=
  φ.IsSentence ∧ ∀ J : τ.Interp (Fin n), Models J φ ↔ Nonempty (Iso J I)

/-- `φ` defines `G` up to isomorphism among the simple graphs on `Fin n`. -/
def DefinesAmongGraphs (φ : BFml graphVoc) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  φ.IsSentence ∧ ∀ H : SimpleGraph (Fin n), Models (gInterp H) φ ↔ Nonempty (H ≃g G)

/-- `φ` defines `I` among the structures on `Fin n` that satisfy `P` (the comparison class). -/
def DefinesIn {n : ℕ} (P : τ.Interp (Fin n) → Prop) (φ : BFml τ) (I : τ.Interp (Fin n)) : Prop :=
  ∀ J, P J → (Models J φ ↔ Nonempty (Iso J I))

/-! ### Variables, coincidence and renaming -/

/-- All variables of `φ`: those in its atoms and those it quantifies. -/
def vars : BFml τ → Finset ℕ
  | .rel _ xs => Finset.univ.image xs
  | .eq x y => {x, y}
  | .top => ∅
  | .bot => ∅
  | .not φ => vars φ
  | .and φ ψ => vars φ ∪ vars ψ
  | .or φ ψ => vars φ ∪ vars ψ
  | .imp φ ψ => vars φ ∪ vars ψ
  | .iff φ ψ => vars φ ∪ vars ψ
  | .ex x φ => insert x (vars φ)
  | .all x φ => insert x (vars φ)

/-- The quantified variables of `φ`. -/
def qvars : BFml τ → Finset ℕ
  | .rel _ _ => ∅
  | .eq _ _ => ∅
  | .top => ∅
  | .bot => ∅
  | .not φ => qvars φ
  | .and φ ψ => qvars φ ∪ qvars ψ
  | .or φ ψ => qvars φ ∪ qvars ψ
  | .imp φ ψ => qvars φ ∪ qvars ψ
  | .iff φ ψ => qvars φ ∪ qvars ψ
  | .ex x φ => insert x (qvars φ)
  | .all x φ => insert x (qvars φ)

/-- A formula quantifies fewer than `size` variables. -/
theorem card_qvars_lt (φ : BFml τ) : (qvars φ).card < φ.size := by
  induction φ with
  | rel _ _ => simp [qvars, size]
  | eq _ _ => simp [qvars, size]
  | top => simp [qvars, size]
  | bot => simp [qvars, size]
  | not φ ih => simp only [qvars, size]; omega
  | and φ ψ ih1 ih2 =>
    have := Finset.card_union_le (qvars φ) (qvars ψ)
    simp only [qvars, size]; omega
  | or φ ψ ih1 ih2 =>
    have := Finset.card_union_le (qvars φ) (qvars ψ)
    simp only [qvars, size]; omega
  | imp φ ψ ih1 ih2 =>
    have := Finset.card_union_le (qvars φ) (qvars ψ)
    simp only [qvars, size]; omega
  | iff φ ψ ih1 ih2 =>
    have := Finset.card_union_le (qvars φ) (qvars ψ)
    simp only [qvars, size]; omega
  | ex x φ ih =>
    have := Finset.card_insert_le x (qvars φ)
    simp only [qvars, size]; omega
  | all x φ ih =>
    have := Finset.card_insert_le x (qvars φ)
    simp only [qvars, size]; omega

/-- Every variable of `φ` is free in `φ` or quantified in `φ`. -/
theorem free_or_mem_qvars (φ : BFml τ) : ∀ {z : ℕ}, z ∈ vars φ → φ.Free z ∨ z ∈ qvars φ := by
  induction φ with
  | rel _ xs =>
    intro z h
    simp only [vars, Finset.mem_image, Finset.mem_univ, true_and] at h
    exact Or.inl h
  | eq x y =>
    intro z h
    simp only [vars, Finset.mem_insert, Finset.mem_singleton] at h
    left; simp only [Free]; omega
  | top => intro z h; simp [vars] at h
  | bot => intro z h; simp [vars] at h
  | not φ ih =>
    intro z h
    simp only [vars] at h
    simp only [Free, qvars]
    exact ih h
  | and φ ψ ih1 ih2 =>
    intro z h
    simp only [vars, Finset.mem_union] at h
    simp only [Free, qvars, Finset.mem_union]
    rcases h with h | h
    · rcases ih1 h with h | h <;> tauto
    · rcases ih2 h with h | h <;> tauto
  | or φ ψ ih1 ih2 =>
    intro z h
    simp only [vars, Finset.mem_union] at h
    simp only [Free, qvars, Finset.mem_union]
    rcases h with h | h
    · rcases ih1 h with h | h <;> tauto
    · rcases ih2 h with h | h <;> tauto
  | imp φ ψ ih1 ih2 =>
    intro z h
    simp only [vars, Finset.mem_union] at h
    simp only [Free, qvars, Finset.mem_union]
    rcases h with h | h
    · rcases ih1 h with h | h <;> tauto
    · rcases ih2 h with h | h <;> tauto
  | iff φ ψ ih1 ih2 =>
    intro z h
    simp only [vars, Finset.mem_union] at h
    simp only [Free, qvars, Finset.mem_union]
    rcases h with h | h
    · rcases ih1 h with h | h <;> tauto
    · rcases ih2 h with h | h <;> tauto
  | ex x φ ih =>
    intro z h
    simp only [vars, Finset.mem_insert] at h
    simp only [Free, qvars, Finset.mem_insert]
    by_cases hzx : z = x
    · exact Or.inr (Or.inl hzx)
    · rcases h with h | h
      · exact absurd h hzx
      · rcases ih h with h | h
        · exact Or.inl ⟨hzx, h⟩
        · exact Or.inr (Or.inr h)
  | all x φ ih =>
    intro z h
    simp only [vars, Finset.mem_insert] at h
    simp only [Free, qvars, Finset.mem_insert]
    by_cases hzx : z = x
    · exact Or.inr (Or.inl hzx)
    · rcases h with h | h
      · exact absurd h hzx
      · rcases ih h with h | h
        · exact Or.inl ⟨hzx, h⟩
        · exact Or.inr (Or.inr h)

/-- A sentence of size `L` has fewer than `L` variables: they are all quantified. -/
theorem card_vars_lt_of_sentence {φ : BFml τ} (hφ : φ.IsSentence) : (vars φ).card < φ.size := by
  have hsub : vars φ ⊆ qvars φ := by
    intro z hz
    rcases free_or_mem_qvars φ hz with h | h
    · exact absurd h (hφ z)
    · exact h
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (card_qvars_lt φ)

/-- Coincidence: the truth of `φ` depends only on the values of its variables. -/
theorem holds_congr {A : Type u} {I : τ.Interp A} (φ : BFml τ) :
    ∀ {s s' : ℕ → A}, (∀ z ∈ vars φ, s z = s' z) → (φ.Holds I s ↔ φ.Holds I s') := by
  induction φ with
  | rel R xs =>
    intro s s' h
    have : s ∘ xs = s' ∘ xs := funext fun i => h _ (by simp [vars])
    simp only [Holds, this]
  | eq x y =>
    intro s s' h
    simp only [Holds, h x (by simp [vars]), h y (by simp [vars])]
  | top => intro s s' _; exact Iff.rfl
  | bot => intro s s' _; exact Iff.rfl
  | not φ ih =>
    intro s s' h
    simp only [Holds]
    rw [ih fun z hz => h z (by simp [vars, hz])]
  | and φ ψ ih1 ih2 =>
    intro s s' h
    simp only [Holds]
    rw [ih1 fun z hz => h z (by simp [vars, hz]), ih2 fun z hz => h z (by simp [vars, hz])]
  | or φ ψ ih1 ih2 =>
    intro s s' h
    simp only [Holds]
    rw [ih1 fun z hz => h z (by simp [vars, hz]), ih2 fun z hz => h z (by simp [vars, hz])]
  | imp φ ψ ih1 ih2 =>
    intro s s' h
    simp only [Holds]
    rw [ih1 fun z hz => h z (by simp [vars, hz]), ih2 fun z hz => h z (by simp [vars, hz])]
  | iff φ ψ ih1 ih2 =>
    intro s s' h
    simp only [Holds]
    rw [ih1 fun z hz => h z (by simp [vars, hz]), ih2 fun z hz => h z (by simp [vars, hz])]
  | ex x φ ih =>
    intro s s' h
    simp only [Holds]
    refine exists_congr fun a => ih fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
      exact h z (by simp [vars, hz])
  | all x φ ih =>
    intro s s' h
    simp only [Holds]
    refine forall_congr' fun a => ih fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
      exact h z (by simp [vars, hz])

/-- Renaming every variable occurrence, free or bound, by `ρ`. -/
def rename (ρ : ℕ → ℕ) : BFml τ → BFml τ
  | .rel R xs => .rel R (ρ ∘ xs)
  | .eq x y => .eq (ρ x) (ρ y)
  | .top => .top
  | .bot => .bot
  | .not φ => .not (rename ρ φ)
  | .and φ ψ => .and (rename ρ φ) (rename ρ ψ)
  | .or φ ψ => .or (rename ρ φ) (rename ρ ψ)
  | .imp φ ψ => .imp (rename ρ φ) (rename ρ ψ)
  | .iff φ ψ => .iff (rename ρ φ) (rename ρ ψ)
  | .ex x φ => .ex (ρ x) (rename ρ φ)
  | .all x φ => .all (ρ x) (rename ρ φ)

theorem size_rename (ρ : ℕ → ℕ) (φ : BFml τ) : (rename ρ φ).size = φ.size := by
  induction φ with
  | rel _ _ => rfl
  | eq _ _ => rfl
  | top => rfl
  | bot => rfl
  | not φ ih => simp only [rename, size, ih]
  | and φ ψ ih1 ih2 => simp only [rename, size, ih1, ih2]
  | or φ ψ ih1 ih2 => simp only [rename, size, ih1, ih2]
  | imp φ ψ ih1 ih2 => simp only [rename, size, ih1, ih2]
  | iff φ ψ ih1 ih2 => simp only [rename, size, ih1, ih2]
  | ex _ φ ih => simp only [rename, size, ih]
  | all _ φ ih => simp only [rename, size, ih]

theorem vars_rename (ρ : ℕ → ℕ) (φ : BFml τ) : vars (rename ρ φ) = (vars φ).image ρ := by
  induction φ with
  | rel _ xs => simp [rename, vars, Finset.image_image]
  | eq x y => simp [rename, vars, Finset.image_insert]
  | top => simp [rename, vars]
  | bot => simp [rename, vars]
  | not φ ih => simp only [rename, vars, ih]
  | and φ ψ ih1 ih2 => simp [rename, vars, ih1, ih2, Finset.image_union]
  | or φ ψ ih1 ih2 => simp [rename, vars, ih1, ih2, Finset.image_union]
  | imp φ ψ ih1 ih2 => simp [rename, vars, ih1, ih2, Finset.image_union]
  | iff φ ψ ih1 ih2 => simp [rename, vars, ih1, ih2, Finset.image_union]
  | ex x φ ih => simp [rename, vars, ih, Finset.image_insert]
  | all x φ ih => simp [rename, vars, ih, Finset.image_insert]

/-- Renaming by a map that is injective on the variables of `φ` commutes with assignments. -/
theorem holds_rename {A : Type u} {I : τ.Interp A} (ρ : ℕ → ℕ) (φ : BFml τ) :
    Set.InjOn ρ (vars φ : Set ℕ) → ∀ s : ℕ → A,
      ((rename ρ φ).Holds I s ↔ φ.Holds I (s ∘ ρ)) := by
  induction φ with
  | rel R xs => intro _ s; exact Iff.rfl
  | eq x y => intro _ s; exact Iff.rfl
  | top => intro _ s; exact Iff.rfl
  | bot => intro _ s; exact Iff.rfl
  | not φ ih =>
    intro hρ s
    simp only [rename, Holds]
    rw [ih (by simpa only [vars] using hρ) s]
  | and φ ψ ih1 ih2 =>
    intro hρ s
    simp only [rename, Holds]
    rw [ih1 (hρ.mono (by simp [vars])) s, ih2 (hρ.mono (by simp [vars])) s]
  | or φ ψ ih1 ih2 =>
    intro hρ s
    simp only [rename, Holds]
    rw [ih1 (hρ.mono (by simp [vars])) s, ih2 (hρ.mono (by simp [vars])) s]
  | imp φ ψ ih1 ih2 =>
    intro hρ s
    simp only [rename, Holds]
    rw [ih1 (hρ.mono (by simp [vars])) s, ih2 (hρ.mono (by simp [vars])) s]
  | iff φ ψ ih1 ih2 =>
    intro hρ s
    simp only [rename, Holds]
    rw [ih1 (hρ.mono (by simp [vars])) s, ih2 (hρ.mono (by simp [vars])) s]
  | ex x φ ih =>
    intro hρ s
    simp only [rename, Holds]
    refine exists_congr fun a => ?_
    rw [ih (hρ.mono (by simp [vars])) _]
    refine holds_congr φ fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · have hne : ρ z ≠ ρ x := fun he =>
        hzx (hρ (by simp [vars, hz]) (by simp [vars]) he)
      simp [Function.update_of_ne hne, Function.update_of_ne hzx]
  | all x φ ih =>
    intro hρ s
    simp only [rename, Holds]
    refine forall_congr' fun a => ?_
    rw [ih (hρ.mono (by simp [vars])) _]
    refine holds_congr φ fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · have hne : ρ z ≠ ρ x := fun he =>
        hzx (hρ (by simp [vars, hz]) (by simp [vars]) he)
      simp [Function.update_of_ne hne, Function.update_of_ne hzx]

/-- Renaming by a map that is injective on the variables of `φ` preserves the models. -/
theorem models_rename {A : Type u} {I : τ.Interp A} {ρ : ℕ → ℕ} {φ : BFml τ}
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
theorem exists_small_rename (φ : BFml τ) :
    ∃ φ' : BFml τ, φ'.size = φ.size ∧ (∀ z ∈ vars φ', z < (vars φ).card) ∧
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

/-! ### Formulas of negation normal form and of `FFml` inside `BFml` -/

/-- A formula of negation normal form as a formula of `BFml`: a negated atom becomes `¬` in front
of the atom. -/
def ofFml : Fml τ → BFml τ
  | .rel R xs => .rel R xs
  | .nrel R xs => .not (.rel R xs)
  | .eq x y => .eq x y
  | .neq x y => .not (.eq x y)
  | .and φ ψ => .and (ofFml φ) (ofFml ψ)
  | .or φ ψ => .or (ofFml φ) (ofFml ψ)
  | .ex x φ => .ex x (ofFml φ)
  | .all x φ => .all x (ofFml φ)

theorem holds_ofFml {A : Type u} (I : τ.Interp A) (φ : Fml τ) :
    ∀ s : ℕ → A, (ofFml φ).Holds I s ↔ φ.Holds I s := by
  induction φ with
  | rel R xs => intro s; rfl
  | nrel R xs => intro s; rfl
  | eq x y => intro s; rfl
  | neq x y => intro s; rfl
  | and φ ψ ih1 ih2 => intro s; simp only [ofFml, Holds, Fml.Holds, ih1, ih2]
  | or φ ψ ih1 ih2 => intro s; simp only [ofFml, Holds, Fml.Holds, ih1, ih2]
  | ex x φ ih => intro s; simp only [ofFml, Holds, Fml.Holds, ih]
  | all x φ ih => intro s; simp only [ofFml, Holds, Fml.Holds, ih]

theorem free_ofFml (φ : Fml τ) (z : ℕ) : (ofFml φ).Free z ↔ φ.Free z := by
  induction φ with
  | rel R xs => rfl
  | nrel R xs => rfl
  | eq x y => rfl
  | neq x y => rfl
  | and φ ψ ih1 ih2 => simp only [ofFml, Free, Fml.Free, ih1, ih2]
  | or φ ψ ih1 ih2 => simp only [ofFml, Free, Fml.Free, ih1, ih2]
  | ex x φ ih => simp only [ofFml, Free, Fml.Free, ih]
  | all x φ ih => simp only [ofFml, Free, Fml.Free, ih]

/-- Writing `¬` in front of the negated atoms at most doubles the size. -/
theorem size_ofFml_le (φ : Fml τ) : (ofFml φ).size ≤ 2 * φ.size := by
  induction φ with
  | rel R xs => simp [ofFml, size, Fml.size]
  | nrel R xs => simp [ofFml, size, Fml.size]
  | eq x y => simp [ofFml, size, Fml.size]
  | neq x y => simp [ofFml, size, Fml.size]
  | and φ ψ ih1 ih2 => simp only [ofFml, size, Fml.size]; omega
  | or φ ψ ih1 ih2 => simp only [ofFml, size, Fml.size]; omega
  | ex x φ ih => simp only [ofFml, size, Fml.size]; omega
  | all x φ ih => simp only [ofFml, size, Fml.size]; omega

/-- A formula of `FFml` as a formula of `BFml`. -/
def ofFFml : FFml τ → BFml τ
  | .rel R xs => .rel R xs
  | .eq x y => .eq x y
  | .not φ => .not (ofFFml φ)
  | .and φ ψ => .and (ofFFml φ) (ofFFml ψ)
  | .or φ ψ => .or (ofFFml φ) (ofFFml ψ)
  | .imp φ ψ => .imp (ofFFml φ) (ofFFml ψ)
  | .ex x φ => .ex x (ofFFml φ)
  | .all x φ => .all x (ofFFml φ)

theorem holds_ofFFml {A : Type u} (I : τ.Interp A) (φ : FFml τ) :
    ∀ s : ℕ → A, (ofFFml φ).Holds I s ↔ φ.Holds I s := by
  induction φ with
  | rel R xs => intro s; rfl
  | eq x y => intro s; rfl
  | not φ ih => intro s; simp only [ofFFml, Holds, FFml.Holds, ih]
  | and φ ψ ih1 ih2 => intro s; simp only [ofFFml, Holds, FFml.Holds, ih1, ih2]
  | or φ ψ ih1 ih2 => intro s; simp only [ofFFml, Holds, FFml.Holds, ih1, ih2]
  | imp φ ψ ih1 ih2 => intro s; simp only [ofFFml, Holds, FFml.Holds, ih1, ih2]
  | ex x φ ih => intro s; simp only [ofFFml, Holds, FFml.Holds, ih]
  | all x φ ih => intro s; simp only [ofFFml, Holds, FFml.Holds, ih]

theorem free_ofFFml (φ : FFml τ) (z : ℕ) : (ofFFml φ).Free z ↔ φ.Free z := by
  induction φ with
  | rel R xs => rfl
  | eq x y => rfl
  | not φ ih => simp only [ofFFml, Free, FFml.Free, ih]
  | and φ ψ ih1 ih2 => simp only [ofFFml, Free, FFml.Free, ih1, ih2]
  | or φ ψ ih1 ih2 => simp only [ofFFml, Free, FFml.Free, ih1, ih2]
  | imp φ ψ ih1 ih2 => simp only [ofFFml, Free, FFml.Free, ih1, ih2]
  | ex x φ ih => simp only [ofFFml, Free, FFml.Free, ih]
  | all x φ ih => simp only [ofFFml, Free, FFml.Free, ih]

/-- A formula of `FFml` keeps its size in `BFml`. -/
theorem size_ofFFml (φ : FFml τ) : (ofFFml φ).size = φ.size := by
  induction φ with
  | rel R xs => rfl
  | eq x y => rfl
  | not φ ih => simp only [ofFFml, size, FFml.size, ih]
  | and φ ψ ih1 ih2 => simp only [ofFFml, size, FFml.size, ih1, ih2]
  | or φ ψ ih1 ih2 => simp only [ofFFml, size, FFml.size, ih1, ih2]
  | imp φ ψ ih1 ih2 => simp only [ofFFml, size, FFml.size, ih1, ih2]
  | ex x φ ih => simp only [ofFFml, size, FFml.size, ih]
  | all x φ ih => simp only [ofFFml, size, FFml.size, ih]

theorem models_ofFml {A : Type u} (I : τ.Interp A) (φ : Fml τ) :
    Models I (ofFml φ) ↔ FO.Models I φ :=
  forall_congr' fun s => holds_ofFml I φ s

theorem models_ofFFml {A : Type u} (I : τ.Interp A) (φ : FFml τ) :
    Models I (ofFFml φ) ↔ FFml.Models I φ :=
  forall_congr' fun s => holds_ofFFml I φ s

theorem isSentence_ofFml {φ : Fml τ} (h : φ.IsSentence) : (ofFml φ).IsSentence :=
  fun z hz => h z ((free_ofFml φ z).1 hz)

theorem isSentence_ofFFml {φ : FFml τ} (h : φ.IsSentence) : (ofFFml φ).IsSentence :=
  fun z hz => h z ((free_ofFFml φ z).1 hz)

theorem definesAmongAll_ofFml {φ : Fml τ} {A : Type} {I : τ.Interp A}
    (h : FO.DefinesAmongAll φ I) : (ofFml φ).DefinesAmongAll I :=
  ⟨isSentence_ofFml h.1, fun B hB J => (models_ofFml J φ).trans (h.2 B hB J)⟩

theorem definesAmongCard_ofFml {φ : Fml τ} {n : ℕ} {A : Type} {I : τ.Interp A}
    (h : FO.DefinesAmongCard φ n I) : (ofFml φ).DefinesAmongCard n I :=
  ⟨isSentence_ofFml h.1, fun J => (models_ofFml J φ).trans (h.2 J)⟩

theorem definesAmongGraphs_ofFml {φ : Fml graphVoc} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : DescGraph.DefinesAmongGraphs φ n G) : (ofFml φ).DefinesAmongGraphs n G :=
  ⟨isSentence_ofFml h.1, fun H => (models_ofFml (gInterp H) φ).trans (h.2 H)⟩

theorem definesAmongAll_ofFFml {φ : FFml τ} {A : Type} {I : τ.Interp A}
    (h : φ.DefinesAmongAll I) : (ofFFml φ).DefinesAmongAll I :=
  ⟨isSentence_ofFFml h.1, fun B hB J => (models_ofFFml J φ).trans (h.2 B hB J)⟩

theorem definesAmongCard_ofFFml {φ : FFml τ} {n : ℕ} {A : Type} {I : τ.Interp A}
    (h : φ.DefinesAmongCard n I) : (ofFFml φ).DefinesAmongCard n I :=
  ⟨isSentence_ofFFml h.1, fun J => (models_ofFFml J φ).trans (h.2 J)⟩

theorem definesAmongGraphs_ofFFml {φ : FFml graphVoc} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : φ.DefinesAmongGraphs n G) : (ofFFml φ).DefinesAmongGraphs n G :=
  ⟨isSentence_ofFFml h.1, fun H => (models_ofFFml (gInterp H) φ).trans (h.2 H)⟩

theorem DefinesAmongAll.amongCard {φ : BFml τ} {A : Type} {I : τ.Interp A} {n : ℕ} (hn : 0 < n)
    (h : φ.DefinesAmongAll I) : φ.DefinesAmongCard n I :=
  ⟨h.1, fun J => h.2 (Fin n) ⟨⟨0, hn⟩⟩ J⟩

theorem DefinesAmongCard.amongGraphs {φ : BFml graphVoc} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : φ.DefinesAmongCard n (gInterp G)) : φ.DefinesAmongGraphs n G :=
  ⟨h.1, fun H => (h.2 (gInterp H)).trans (nonempty_iso_gInterp_iff H G)⟩

end BFml

/-! ### Description complexity with the biconditional -/

/-- The least size of a `BFml`-sentence defining `(A, I)` among all structures with a non-empty
domain (`0` if there is none). -/
noncomputable def bdescAll {A : Type} (I : τ.Interp A) : ℕ :=
  sInf {k | ∃ φ : BFml τ, φ.DefinesAmongAll I ∧ φ.size = k}

/-- The least size of a `BFml`-sentence defining `(A, I)` among the structures on `Fin n`. -/
noncomputable def bdescCard (n : ℕ) {A : Type} (I : τ.Interp A) : ℕ :=
  sInf {k | ∃ φ : BFml τ, φ.DefinesAmongCard n I ∧ φ.size = k}

/-- The least size of a `BFml`-sentence defining `G` among the simple graphs on `Fin n`. -/
noncomputable def bdescGraph (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ φ : BFml graphVoc, φ.DefinesAmongGraphs n G ∧ φ.size = k}

theorem bdescAll_le {φ : BFml τ} {A : Type} {I : τ.Interp A} (h : φ.DefinesAmongAll I) :
    bdescAll I ≤ φ.size :=
  Nat.sInf_le ⟨φ, h, rfl⟩

theorem bdescCard_le {φ : BFml τ} {n : ℕ} {A : Type} {I : τ.Interp A}
    (h : φ.DefinesAmongCard n I) : bdescCard n I ≤ φ.size :=
  Nat.sInf_le ⟨φ, h, rfl⟩

theorem bdescGraph_le {φ : BFml graphVoc} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : φ.DefinesAmongGraphs n G) : bdescGraph n G ≤ φ.size :=
  Nat.sInf_le ⟨φ, h, rfl⟩

theorem exists_bdescAll {A : Type} {I : τ.Interp A} (h : ∃ φ : BFml τ, φ.DefinesAmongAll I) :
    ∃ φ : BFml τ, φ.DefinesAmongAll I ∧ φ.size = bdescAll I := by
  obtain ⟨φ, hφ⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ φ : BFml τ, φ.DefinesAmongAll I ∧ φ.size = k}) ⟨_, φ, hφ, rfl⟩

theorem exists_bdescCard {n : ℕ} {A : Type} {I : τ.Interp A}
    (h : ∃ φ : BFml τ, φ.DefinesAmongCard n I) :
    ∃ φ : BFml τ, φ.DefinesAmongCard n I ∧ φ.size = bdescCard n I := by
  obtain ⟨φ, hφ⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ φ : BFml τ, φ.DefinesAmongCard n I ∧ φ.size = k})
    ⟨_, φ, hφ, rfl⟩

theorem exists_bdescGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∃ φ : BFml graphVoc, φ.DefinesAmongGraphs n G) :
    ∃ φ : BFml graphVoc, φ.DefinesAmongGraphs n G ∧ φ.size = bdescGraph n G := by
  obtain ⟨φ, hφ⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ φ : BFml graphVoc, φ.DefinesAmongGraphs n G ∧ φ.size = k})
    ⟨_, φ, hφ, rfl⟩

/-- Every structure on `Fin n` has a defining `BFml`-sentence among all structures. -/
theorem exists_bdefinesAmongAll [Fintype τ.Sym] {n : ℕ} (I : τ.Interp (Fin n)) :
    ∃ φ : BFml τ, φ.DefinesAmongAll I :=
  ⟨_, BFml.definesAmongAll_ofFml (descSentence_defines I)⟩

theorem exists_bdefinesAmongCard [Fintype τ.Sym] {n : ℕ} (hn : 0 < n) (I : τ.Interp (Fin n)) :
    ∃ φ : BFml τ, φ.DefinesAmongCard n I :=
  ⟨_, (BFml.definesAmongAll_ofFml (descSentence_defines I)).amongCard hn⟩

theorem exists_bdefinesAmongGraphs {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    ∃ φ : BFml graphVoc, φ.DefinesAmongGraphs n G :=
  ⟨_, ((BFml.definesAmongAll_ofFml (descSentence_defines (gInterp G))).amongCard hn).amongGraphs⟩

/-- `bdescCard n I ≤ bdescAll I` for `n ≥ 1`. -/
theorem bdescCard_le_bdescAll [Fintype τ.Sym] {n : ℕ} (hn : 0 < n) (I : τ.Interp (Fin n)) :
    bdescCard n I ≤ bdescAll I := by
  obtain ⟨φ, hφ, hs⟩ := exists_bdescAll (exists_bdefinesAmongAll I)
  rw [← hs]
  exact bdescCard_le (hφ.amongCard hn)

/-- `bdescGraph n G ≤ bdescCard n (gInterp G)` for `n ≥ 1`. -/
theorem bdescGraph_le_bdescCard {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    bdescGraph n G ≤ bdescCard n (gInterp G) := by
  obtain ⟨φ, hφ, hs⟩ := exists_bdescCard (exists_bdefinesAmongCard hn (gInterp G))
  rw [← hs]
  exact bdescGraph_le hφ.amongGraphs

/-- **Comparison with `FFml`.** `bdescAll I ≤ fdescAll I`: every `FFml`-sentence is a
`BFml`-sentence of the same size. -/
theorem bdescAll_le_fdescAll [Fintype τ.Sym] {n : ℕ} (I : τ.Interp (Fin n)) :
    bdescAll I ≤ fdescAll I := by
  obtain ⟨φ, hφ, -⟩ := exists_descAll ⟨_, descSentence_defines I⟩
  obtain ⟨ψ, hψ, hψs⟩ := Nat.sInf_mem (s := {k | ∃ φ : FFml τ, φ.DefinesAmongAll I ∧ φ.size = k})
    ⟨_, FFml.embed φ, FFml.definesAmongAll_embed hφ, rfl⟩
  calc bdescAll I ≤ (BFml.ofFFml ψ).size := bdescAll_le (BFml.definesAmongAll_ofFFml hψ)
    _ = ψ.size := BFml.size_ofFFml ψ
    _ = fdescAll I := hψs

/-- `bdescCard n I ≤ fdescCard n I` for `n ≥ 1`. -/
theorem bdescCard_le_fdescCard [Fintype τ.Sym] {n : ℕ} (hn : 0 < n) (I : τ.Interp (Fin n)) :
    bdescCard n I ≤ fdescCard n I := by
  obtain ⟨φ, hφ, -⟩ := exists_descCard (exists_definesAmongCard hn I)
  obtain ⟨ψ, hψ, hψs⟩ := Nat.sInf_mem
    (s := {k | ∃ φ : FFml τ, φ.DefinesAmongCard n I ∧ φ.size = k})
    ⟨_, FFml.embed φ, FFml.definesAmongCard_embed hφ, rfl⟩
  calc bdescCard n I ≤ (BFml.ofFFml ψ).size := bdescCard_le (BFml.definesAmongCard_ofFFml hψ)
    _ = ψ.size := BFml.size_ofFFml ψ
    _ = fdescCard n I := hψs

/-- `bdescGraph n G ≤ fdescGraph n G` for `n ≥ 1`. -/
theorem bdescGraph_le_fdescGraph {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    bdescGraph n G ≤ fdescGraph n G := by
  obtain ⟨φ, hφ, -⟩ := exists_definesAmongGraphs hn G
  obtain ⟨ψ, hψ, hψs⟩ := Nat.sInf_mem
    (s := {k | ∃ φ : FFml graphVoc, φ.DefinesAmongGraphs n G ∧ φ.size = k})
    ⟨_, FFml.embed φ, FFml.definesAmongGraphs_embed hφ, rfl⟩
  calc bdescGraph n G ≤ (BFml.ofFFml ψ).size := bdescGraph_le (BFml.definesAmongGraphs_ofFFml hψ)
    _ = ψ.size := BFml.size_ofFFml ψ
    _ = fdescGraph n G := hψs

/-- `bdescAll I ≤ 2 descAll I`. -/
theorem bdescAll_le_two_mul [Fintype τ.Sym] {n : ℕ} (I : τ.Interp (Fin n)) :
    bdescAll I ≤ 2 * descAll I :=
  (bdescAll_le_fdescAll I).trans (fdescAll_sandwich I).2

/-- `bdescCard n I ≤ 2 descCard n I` for `n ≥ 1`. -/
theorem bdescCard_le_two_mul [Fintype τ.Sym] {n : ℕ} (hn : 0 < n) (I : τ.Interp (Fin n)) :
    bdescCard n I ≤ 2 * descCard n I :=
  (bdescCard_le_fdescCard hn I).trans (fdescCard_sandwich hn I).2

/-- `bdescGraph n G ≤ 2 descGraph n G` for `n ≥ 1`. -/
theorem bdescGraph_le_two_mul {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    bdescGraph n G ≤ 2 * descGraph n G :=
  (bdescGraph_le_fdescGraph hn G).trans (fdescGraph_sandwich hn G).2

theorem bdescCard_congr {n : ℕ} {A A' : Type} {I : τ.Interp A} {I' : τ.Interp A'}
    (e : Iso I I') : bdescCard n I = bdescCard n I' := by
  have : {k | ∃ φ : BFml τ, φ.DefinesAmongCard n I ∧ φ.size = k} =
      {k | ∃ φ : BFml τ, φ.DefinesAmongCard n I' ∧ φ.size = k} := by
    ext k
    refine exists_congr fun φ => and_congr ?_ Iff.rfl
    refine and_congr Iff.rfl (forall_congr' fun J => iff_congr Iff.rfl ?_)
    constructor
    · rintro ⟨f⟩; exact ⟨isoTrans f e⟩
    · rintro ⟨f⟩; exact ⟨isoTrans f (isoSymm e)⟩
  unfold bdescCard
  rw [this]

theorem bdescAll_congr {A A' : Type} {I : τ.Interp A} {I' : τ.Interp A'} (e : Iso I I') :
    bdescAll I = bdescAll I' := by
  have : {k | ∃ φ : BFml τ, φ.DefinesAmongAll I ∧ φ.size = k} =
      {k | ∃ φ : BFml τ, φ.DefinesAmongAll I' ∧ φ.size = k} := by
    ext k
    refine exists_congr fun φ => and_congr ?_ Iff.rfl
    refine and_congr Iff.rfl (forall_congr' fun B => forall_congr' fun _ =>
      forall_congr' fun J => iff_congr Iff.rfl ?_)
    constructor
    · rintro ⟨f⟩; exact ⟨isoTrans f e⟩
    · rintro ⟨f⟩; exact ⟨isoTrans f (isoSymm e)⟩
  unfold bdescAll
  rw [this]

theorem bdescGraph_congr {n : ℕ} {G G' : SimpleGraph (Fin n)} (e : G ≃g G') :
    bdescGraph n G = bdescGraph n G' := by
  have : {k | ∃ φ : BFml graphVoc, φ.DefinesAmongGraphs n G ∧ φ.size = k} =
      {k | ∃ φ : BFml graphVoc, φ.DefinesAmongGraphs n G' ∧ φ.size = k} := by
    ext k
    refine exists_congr fun φ => and_congr ?_ Iff.rfl
    refine and_congr Iff.rfl (forall_congr' fun H => iff_congr Iff.rfl ?_)
    constructor
    · rintro ⟨f⟩; exact ⟨f.trans e⟩
    · rintro ⟨f⟩; exact ⟨f.trans e.symm⟩
  unfold bdescGraph
  rw [this]

end DescGraph

end OpenProblems
