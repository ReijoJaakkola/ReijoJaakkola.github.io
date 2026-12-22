import Mathlib.Data.List.Basic
import Mathlib.Basic.Finite.Defs
import Dissertation.Logic.Vocab

/-!
# General relation algebra: terms and their semantics

General relation algebra (GRA) presents first-order logic by operations on relations (R. Jaakkola
and A. Kuusisto, *Complexity Classifications via Algebraic Logic*, CSL 2023, Section 3;
R. Jaakkola, *Ordered Fragments of First-Order Logic*, MFCS 2021). Three fragments occur in the
open-problems collection:

* 001 (`Ordered-Algebraic-Fragment`): `GRA(s, E, ¬, C, ∩, ∃)`;
* 002 (`GRA-Without-Cyclic-Permutation`): `GRA(e, s, I, ¬, J, ∃)`, and, for its upper bound, the
  ordered algebra `GRA(s, I, ¬, C, ∩, ∃)`.

A term `T` of arity `k` denotes, in a structure with domain `A`, an *arity-definite relation*: a
set of `k`-tuples. Here a `k`-tuple is a list of length `k`, in the order of its coordinates, so the
*last* coordinate is the last entry of the list. `Holds I T l` says that the tuple `l` belongs to the
relation denoted by `T`; `holds_length` shows that `l` then has length `T.arity`. In particular the
nullary relations are `∅` and `{[]}`, false and true.

The operations, with the conventions of the manuscripts for degenerate arities (001, opening
section; 002, Section "The fragment"):
* `e` (`diag`): the binary diagonal.
* `s` (`swap`): swaps the last two coordinates; the identity below arity two.
* `E` (`eq`): keeps the tuples whose last two coordinates are equal, without changing the arity;
  the identity below arity two.
* `I` (`subst`): identifies the last two coordinates and deletes the last one; the identity below
  arity two.
* `¬` (`neg`): complement relative to the full relation of the same arity.
* `J` (`join`): Cartesian product; its arity is the sum of the arities.
* `∃` (`proj`): deletes the last coordinate; the identity on nullary relations.
* `C` (`cyl`), as in 001: `C(T, U)` restricts the last coordinate of `T` to the unary `U`. At
  positive arity the unary argument may come in either order. Every other combination of arities
  gives the false nullary relation.
* `∩` (`inter`): intersection of relations of the same arity. Unequal arities give the false
  nullary relation (001).
* `test`: `test T P` is `T` if the nullary `P` is true, and empty otherwise. This is the operator
  `C` of the ordered algebra of 002 applied to a nullary test.

Satisfiability of a term means that it denotes a non-empty relation in some structure with a
non-empty domain (001, opening section).
-/

universe u

namespace OpenProblems

open Dissertation

namespace GRA

/-- Terms of general relation algebra over the vocabulary `τ`. -/
inductive Term (τ : Vocab) : Type
  /-- A relation symbol, of arity `τ.arity R`. -/
  | atom (R : τ.Sym)
  /-- The equality constant `e`, the binary diagonal. -/
  | diag
  /-- The swap `s`. -/
  | swap (T : Term τ)
  /-- The equality operator `E`. -/
  | eq (T : Term τ)
  /-- The substitution `I`. -/
  | subst (T : Term τ)
  /-- Complementation `¬`. -/
  | neg (T : Term τ)
  /-- The join `J`, the Cartesian product. -/
  | join (S T : Term τ)
  /-- The projection `∃`. -/
  | proj (T : Term τ)
  /-- The one-dimensional intersection `C` of 001. -/
  | cyl (T U : Term τ)
  /-- Intersection `∩`. -/
  | inter (S T : Term τ)
  /-- Conjunction with a nullary test. -/
  | test (T P : Term τ)

/-- The operators of general relation algebra that occur in the collection. -/
inductive Op : Type
  | e | s | E | I | neg | J | ex | C | inter | test
  deriving DecidableEq

variable {τ : Vocab}

namespace Term

/-- The arity of a term. -/
def arity : Term τ → ℕ
  | atom R => τ.arity R
  | diag => 2
  | swap T => T.arity
  | eq T => T.arity
  | subst T => if 2 ≤ T.arity then T.arity - 1 else T.arity
  | neg T => T.arity
  | join S T => S.arity + T.arity
  | proj T => T.arity - 1
  | cyl T U =>
      if 1 ≤ T.arity ∧ U.arity = 1 then T.arity
      else if T.arity = 1 ∧ 1 ≤ U.arity then U.arity else 0
  | inter S T => if S.arity = T.arity then S.arity else 0
  | test T _ => T.arity

/-- The number of nodes of a term. Arities are not counted. -/
def size : Term τ → ℕ
  | atom _ => 1
  | diag => 1
  | swap T => T.size + 1
  | eq T => T.size + 1
  | subst T => T.size + 1
  | neg T => T.size + 1
  | join S T => S.size + T.size + 1
  | proj T => T.size + 1
  | cyl T U => T.size + U.size + 1
  | inter S T => S.size + T.size + 1
  | test T P => T.size + P.size + 1

/-- `T.Uses ops`: every operator occurring in `T` is in `ops`. -/
def Uses (ops : Op → Prop) : Term τ → Prop
  | atom _ => True
  | diag => ops .e
  | swap T => ops .s ∧ T.Uses ops
  | eq T => ops .E ∧ T.Uses ops
  | subst T => ops .I ∧ T.Uses ops
  | neg T => ops .neg ∧ T.Uses ops
  | join S T => ops .J ∧ S.Uses ops ∧ T.Uses ops
  | proj T => ops .ex ∧ T.Uses ops
  | cyl T U => ops .C ∧ T.Uses ops ∧ U.Uses ops
  | inter S T => ops .inter ∧ S.Uses ops ∧ T.Uses ops
  | test T P => ops .test ∧ T.Uses ops ∧ P.Uses ops

/-- The universal projection `∀ = ¬∃¬`. -/
def all (T : Term τ) : Term τ := neg (proj (neg T))

/-- The interpretation of terms. `Holds I T l`: the tuple `l` belongs to the relation that `T`
denotes in the structure `(A, I)`. -/
def Holds {A : Type u} (I : τ.Interp A) : Term τ → List A → Prop
  | atom R, l => ∃ h : l.length = τ.arity R, I R (fun i => l.get (i.cast h.symm))
  | diag, l => ∃ a, l = [a, a]
  | swap T, l =>
      if 2 ≤ T.arity then ∃ l' a b, l = l' ++ [a, b] ∧ Holds I T (l' ++ [b, a])
      else Holds I T l
  | eq T, l => Holds I T l ∧ (2 ≤ T.arity → ∃ l' a, l = l' ++ [a, a])
  | subst T, l =>
      if 2 ≤ T.arity then ∃ l' a, l = l' ++ [a] ∧ Holds I T (l' ++ [a, a])
      else Holds I T l
  | neg T, l => l.length = T.arity ∧ ¬ Holds I T l
  | join S T, l => ∃ l₁ l₂, l = l₁ ++ l₂ ∧ Holds I S l₁ ∧ Holds I T l₂
  | proj T, l => if 1 ≤ T.arity then ∃ a, Holds I T (l ++ [a]) else Holds I T l
  | cyl T U, l =>
      if 1 ≤ T.arity ∧ U.arity = 1 then Holds I T l ∧ ∃ l' a, l = l' ++ [a] ∧ Holds I U [a]
      else if T.arity = 1 ∧ 1 ≤ U.arity then
        Holds I U l ∧ ∃ l' a, l = l' ++ [a] ∧ Holds I T [a]
      else False
  | inter S T, l => S.arity = T.arity ∧ Holds I S l ∧ Holds I T l
  | test T P, l => Holds I T l ∧ P.arity = 0 ∧ Holds I P []

/-- Every tuple in the relation denoted by `T` has length `T.arity`. -/
theorem holds_length {A : Type u} {I : τ.Interp A} (T : Term τ) :
    ∀ {l : List A}, Holds I T l → l.length = T.arity := by
  induction T with
  | atom R => intro l h; exact h.1
  | diag => intro l h; obtain ⟨a, rfl⟩ := h; rfl
  | swap T ih =>
      intro l h
      simp only [Holds] at h
      simp only [arity]
      by_cases h2 : 2 ≤ T.arity
      · rw [ite_eq_left h2] at h
        obtain ⟨l', a, b, rfl, hT⟩ := h
        have := ih hT
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
      · rw [ite_eq_right h2] at h
        exact ih h
  | eq T ih => intro l h; exact ih h.1
  | subst T ih =>
      intro l h
      simp only [Holds] at h
      simp only [arity]
      by_cases h2 : 2 ≤ T.arity
      · rw [ite_eq_left h2] at h
        rw [ite_eq_left h2]
        obtain ⟨l', a, rfl, hT⟩ := h
        have := ih hT
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
      · rw [ite_eq_right h2] at h
        rw [ite_eq_right h2]
        exact ih h
  | neg T ih => intro l h; exact h.1
  | join S T ihS ihT =>
      intro l h
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := h
      simp only [List.length_append, ihS h₁, ihT h₂, arity]
  | proj T ih =>
      intro l h
      simp only [Holds] at h
      simp only [arity]
      by_cases h1 : 1 ≤ T.arity
      · rw [ite_eq_left h1] at h
        obtain ⟨a, ha⟩ := h
        have := ih ha
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      · rw [ite_eq_right h1] at h
        have := ih h
        omega
  | cyl T U ihT ihU =>
      intro l h
      simp only [Holds] at h
      simp only [arity]
      by_cases h1 : 1 ≤ T.arity ∧ U.arity = 1
      · rw [ite_eq_left h1] at h
        rw [ite_eq_left h1]
        exact ihT h.1
      · rw [ite_eq_right h1] at h
        rw [ite_eq_right h1]
        by_cases h2 : T.arity = 1 ∧ 1 ≤ U.arity
        · rw [ite_eq_left h2] at h
          rw [ite_eq_left h2]
          exact ihU h.1
        · rw [ite_eq_right h2] at h
          exact h.elim
  | inter S T ihS ihT =>
      intro l h
      simp only [arity]
      rw [ite_eq_left h.1]
      exact ihS h.2.1
  | test T P ihT ihP => intro l h; exact ihT h.1

end Term

open Term

/-- `T` is satisfiable: it denotes a non-empty relation in some structure with a non-empty
domain. -/
def Sat (T : Term τ) : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (I : τ.Interp A) (l : List A), Holds I T l

/-- `T` is finitely satisfiable: as `Sat`, in a structure with a finite domain. -/
def FinSat (T : Term τ) : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (_ : Finite A) (I : τ.Interp A) (l : List A), Holds I T l

/-- `T` has a model with at most `n` elements: it denotes a non-empty relation in some structure
on `Fin m` with `0 < m ≤ n`. -/
def HasModelOfSize (T : Term τ) (n : ℕ) : Prop :=
  ∃ m, 0 < m ∧ m ≤ n ∧ ∃ (I : τ.Interp (Fin m)) (l : List (Fin m)), Holds I T l

end GRA

end OpenProblems
