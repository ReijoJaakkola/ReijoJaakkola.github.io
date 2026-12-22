import Dissertation.Logic.Vocab
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic

/-!
# First-order logic in negation normal form, for description complexity

Problems 014 (*Graph description complexity*, *Description complexity beyond graphs*) and 015
(*Description complexity of weighted unary structures*) measure first-order sentences in negation
normal form. The size of a formula counts its literals, conjunctions, disjunctions and quantifiers,
each with unit cost. Variables are natural numbers and are not charged by their bit length.
Equality is available.

A sentence `φ` *defines* a structure `𝔐` up to isomorphism:
* among all structures (`DefinesAmongAll`): a structure with a non-empty domain satisfies `φ`
  exactly when it is isomorphic to `𝔐`;
* among the structures with `n` elements (`DefinesAmongCard`): a structure on `Fin n` satisfies `φ`
  exactly when it is isomorphic to `𝔐`.
-/

universe u v

namespace OpenProblems

open Dissertation

namespace FO

/-- First-order formulas in negation normal form, with equality, over the relational vocabulary
`τ`. Variables are natural numbers. -/
inductive Fml (τ : Vocab) : Type
  /-- The atom `R(x₁, …, xₖ)`. -/
  | rel (R : τ.Sym) (xs : Fin (τ.arity R) → ℕ)
  /-- The negated atom `¬R(x₁, …, xₖ)`. -/
  | nrel (R : τ.Sym) (xs : Fin (τ.arity R) → ℕ)
  /-- `x = y`. -/
  | eq (x y : ℕ)
  /-- `x ≠ y`. -/
  | neq (x y : ℕ)
  /-- Conjunction. -/
  | and (φ ψ : Fml τ)
  /-- Disjunction. -/
  | or (φ ψ : Fml τ)
  /-- `∃x φ`. -/
  | ex (x : ℕ) (φ : Fml τ)
  /-- `∀x φ`. -/
  | all (x : ℕ) (φ : Fml τ)

variable {τ : Vocab}

namespace Fml

/-- The size: literals, conjunctions, disjunctions and quantifiers, each with unit cost. -/
def size : Fml τ → ℕ
  | rel _ _ => 1
  | nrel _ _ => 1
  | eq _ _ => 1
  | neq _ _ => 1
  | and φ ψ => φ.size + ψ.size + 1
  | or φ ψ => φ.size + ψ.size + 1
  | ex _ φ => φ.size + 1
  | all _ φ => φ.size + 1

/-- The variable `z` occurs free. -/
def Free : Fml τ → ℕ → Prop
  | rel _ xs, z => ∃ i, xs i = z
  | nrel _ xs, z => ∃ i, xs i = z
  | eq x y, z => x = z ∨ y = z
  | neq x y, z => x = z ∨ y = z
  | and φ ψ, z => φ.Free z ∨ ψ.Free z
  | or φ ψ, z => φ.Free z ∨ ψ.Free z
  | ex x φ, z => z ≠ x ∧ φ.Free z
  | all x φ, z => z ≠ x ∧ φ.Free z

/-- A sentence: no variable occurs free. -/
def IsSentence (φ : Fml τ) : Prop := ∀ z, ¬ φ.Free z

/-- Satisfaction under the assignment `s`. -/
def Holds {A : Type u} (I : τ.Interp A) : Fml τ → (ℕ → A) → Prop
  | rel R xs, s => I R (s ∘ xs)
  | nrel R xs, s => ¬ I R (s ∘ xs)
  | eq x y, s => s x = s y
  | neq x y, s => s x ≠ s y
  | and φ ψ, s => φ.Holds I s ∧ ψ.Holds I s
  | or φ ψ, s => φ.Holds I s ∨ ψ.Holds I s
  | ex x φ, s => ∃ a, φ.Holds I (Function.update s x a)
  | all x φ, s => ∀ a, φ.Holds I (Function.update s x a)

end Fml

/-- The structure `(A, I)` is a model of `φ`: `φ` holds under every assignment. For a sentence and a
non-empty domain this is the same as holding under some assignment. -/
def Models {A : Type u} (I : τ.Interp A) (φ : Fml τ) : Prop := ∀ s : ℕ → A, φ.Holds I s

/-- An isomorphism between the structures `(A, I)` and `(B, J)`. -/
structure Iso {A : Type u} {B : Type v} (I : τ.Interp A) (J : τ.Interp B) where
  /-- The bijection of domains. -/
  toEquiv : A ≃ B
  /-- It preserves and reflects every relation. -/
  map_rel : ∀ R v, I R v ↔ J R (toEquiv ∘ v)

/-- The sentence `φ` defines `(A, I)` up to isomorphism among all structures with a non-empty
domain. -/
def DefinesAmongAll (φ : Fml τ) {A : Type} (I : τ.Interp A) : Prop :=
  φ.IsSentence ∧ ∀ (B : Type) (_ : Nonempty B) (J : τ.Interp B), Models J φ ↔ Nonempty (Iso J I)

/-- The sentence `φ` defines `(A, I)` up to isomorphism among the structures with `n` elements,
represented on `Fin n`. -/
def DefinesAmongCard (φ : Fml τ) (n : ℕ) {A : Type} (I : τ.Interp A) : Prop :=
  φ.IsSentence ∧ ∀ J : τ.Interp (Fin n), Models J φ ↔ Nonempty (Iso J I)

end FO

end OpenProblems
