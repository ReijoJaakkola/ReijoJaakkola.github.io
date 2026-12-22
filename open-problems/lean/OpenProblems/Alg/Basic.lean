import OpenProblems.GRA.Lemmas
import Mathlib.Logic.Function.Iterate

/-!
# The ordered algebraic fragment `GRA(s, E, ¬, C, ∩, ∃)` and its abbreviations

The fragment of problem 001 (*Satisfiability of the ordered algebraic fragment*) is
`GRA(s, E, ¬, C, ∩, ∃)`: swap, equality, complement, one-dimensional intersection, intersection
and projection. The operator conventions of `OpenProblems.GRA.Basic` are those of this manuscript.

The abbreviations of the manuscript's opening section:
* `∀ = ¬∃¬` (`Term.all`), and `∀ᵏ` for `k` universal projections (`allN`);
* `T ∪ P = ¬(¬T ∩ ¬P)` for terms of the same arity (`union`);
* the full and empty `k`-ary relations `⊤ₖ` and `⊥ₖ`, definable from a fresh `k`-ary symbol
  (`top`, `bot`, from any term of arity `k`);
* the equation `T = S` for terms of a common arity `k`, the nullary term
  `∀ᵏ((T ∩ S) ∪ (¬T ∩ ¬S))` (`eqn`). Equations are conjoined at arity zero with `∩`.
-/

namespace OpenProblems

open Dissertation

namespace Alg

open GRA GRA.Term

variable {τ : Vocab}

/-- The operators of `GRA(s, E, ¬, C, ∩, ∃)`. -/
def algOps (o : Op) : Prop :=
  o = .s ∨ o = .E ∨ o = .neg ∨ o = .C ∨ o = .inter ∨ o = .ex

/-- `T ∪ P = ¬(¬T ∩ ¬P)`. -/
def union (T P : Term τ) : Term τ := neg (inter (neg T) (neg P))

/-- `∀ⁿ T`: `n` universal projections. -/
def allN (n : ℕ) (T : Term τ) : Term τ := Term.all^[n] T

/-- The full relation of the arity of `X`: `X ∪ ¬X`. -/
def top (X : Term τ) : Term τ := union X (neg X)

/-- The empty relation of the arity of `X`: `X ∩ ¬X`. -/
def bot (X : Term τ) : Term τ := inter X (neg X)

/-- The equation `T = S`: `∀ᵏ((T ∩ S) ∪ (¬T ∩ ¬S))` with `k` the arity of `T`. -/
def eqn (T S : Term τ) : Term τ :=
  allN T.arity (union (inter T S) (inter (neg T) (neg S)))

theorem uses_union {ops : Op → Prop} (hneg : ops .neg) (hinter : ops .inter) {T P : Term τ}
    (hT : T.Uses ops) (hP : P.Uses ops) : (union T P).Uses ops :=
  ⟨hneg, hinter, ⟨hneg, hT⟩, ⟨hneg, hP⟩⟩

theorem uses_allN {ops : Op → Prop} (hneg : ops .neg) (hex : ops .ex) {T : Term τ}
    (hT : T.Uses ops) (n : ℕ) : (allN n T).Uses ops := by
  induction n with
  | zero => exact hT
  | succ n ih =>
    show (Term.all^[n + 1] T).Uses ops
    rw [Function.iterate_succ_apply']
    exact ⟨hneg, hex, hneg, ih⟩

theorem uses_eqn {ops : Op → Prop} (hneg : ops .neg) (hinter : ops .inter) (hex : ops .ex)
    {T S : Term τ} (hT : T.Uses ops) (hS : S.Uses ops) : (eqn T S).Uses ops :=
  uses_allN hneg hex (uses_union hneg hinter (T := inter T S) (P := inter (neg T) (neg S))
    ⟨hinter, hT, hS⟩ ⟨hinter, ⟨hneg, hT⟩, ⟨hneg, hS⟩⟩) _

section Semantics

variable {A : Type} {I : τ.Interp A}

theorem arity_inter_le (X Y : Term τ) : (inter X Y).arity ≤ X.arity := by
  show (if X.arity = Y.arity then X.arity else 0) ≤ X.arity
  split_ifs <;> omega

theorem arity_union_le (X Y : Term τ) : (union X Y).arity ≤ X.arity :=
  arity_inter_le (neg X) (neg Y)

theorem arity_union {T P : Term τ} (h : T.arity = P.arity) : (union T P).arity = T.arity := by
  simp [union, arity, h]

theorem holds_union {T P : Term τ} (h : T.arity = P.arity) {l : List A}
    (hl : l.length = T.arity) : Holds I (union T P) l ↔ Holds I T l ∨ Holds I P l := by
  have hl' : l.length = (inter (neg T) (neg P)).arity := by simp [arity, h, hl]
  show (l.length = (inter (neg T) (neg P)).arity ∧ ¬ (T.arity = P.arity ∧
    (l.length = T.arity ∧ ¬ Holds I T l) ∧ (l.length = P.arity ∧ ¬ Holds I P l))) ↔ _
  constructor
  · rintro ⟨-, hn⟩
    by_contra hc
    push_neg at hc
    exact hn ⟨h, ⟨hl, hc.1⟩, ⟨hl.trans h, hc.2⟩⟩
  · intro hor
    refine ⟨hl', ?_⟩
    rintro ⟨-, ⟨-, h1⟩, ⟨-, h2⟩⟩
    rcases hor with h' | h'
    · exact h1 h'
    · exact h2 h'

theorem arity_allN (n : ℕ) (T : Term τ) : (allN n T).arity = T.arity - n := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    show (Term.all^[n + 1] T).arity = _
    rw [Function.iterate_succ_apply', arity_all]
    change (allN n T).arity - 1 = _
    rw [ih]
    omega

theorem holds_allN (T : Term τ) :
    ∀ n ≤ T.arity, ∀ l : List A, l.length + n = T.arity →
      (Holds I (allN n T) l ↔ ∀ m : List A, m.length = n → Holds I T (l ++ m)) := by
  intro n
  induction n with
  | zero =>
    intro _ l _
    simp [allN]
  | succ n ih =>
    intro hn l hl
    have h1 : 1 ≤ (Term.all^[n] T).arity := by
      change 1 ≤ (allN n T).arity
      rw [arity_allN]
      omega
    have h2 : l.length + 1 = (Term.all^[n] T).arity := by
      change l.length + 1 = (allN n T).arity
      rw [arity_allN]
      omega
    show Holds I (Term.all^[n + 1] T) l ↔ _
    rw [Function.iterate_succ_apply', holds_all h1 h2]
    constructor
    · intro hall m hm
      cases m with
      | nil => simp at hm
      | cons a m =>
        have := (ih (by omega) (l ++ [a]) (by simp; omega)).mp (hall a) m (by simpa using hm)
        simpa using this
    · intro hall a
      refine (ih (by omega) (l ++ [a]) (by simp; omega)).mpr ?_
      intro m hm
      have := hall (a :: m) (by simp [hm])
      simpa using this

theorem arity_top (X : Term τ) : (top X).arity = X.arity := arity_union rfl

theorem holds_top (X : Term τ) {l : List A} (hl : l.length = X.arity) : Holds I (top X) l := by
  rw [top, holds_union (show X.arity = (neg X).arity from rfl) hl]
  by_cases h : Holds I X l
  · exact Or.inl h
  · exact Or.inr ⟨hl, h⟩

theorem arity_bot (X : Term τ) : (bot X).arity = X.arity := by simp [bot, arity]

theorem not_holds_bot (X : Term τ) (l : List A) : ¬ Holds I (bot X) l := by
  rintro ⟨-, h1, -, h2⟩
  exact h2 h1

theorem arity_eqn (T S : Term τ) : (eqn T S).arity = 0 := by
  rw [eqn, arity_allN]
  have h1 := arity_union_le (inter T S) (inter (neg T) (neg S))
  have h2 := arity_inter_le T S
  omega

/-- The equation `T = S` holds exactly when `T` and `S` denote the same relation. -/
theorem holds_eqn {T S : Term τ} (h : T.arity = S.arity) :
    Holds I (eqn T S) [] ↔ ∀ l : List A, l.length = T.arity → (Holds I T l ↔ Holds I S l) := by
  have hTS : (inter T S).arity = T.arity := by simp [arity, h]
  have hN : (inter (neg T) (neg S)).arity = T.arity := by simp [arity, h]
  have hU : (union (inter T S) (inter (neg T) (neg S))).arity = T.arity := by
    rw [arity_union (hTS.trans hN.symm), hTS]
  rw [eqn, holds_allN _ T.arity (Nat.le_of_eq hU.symm) [] (by simp [hU])]
  simp only [List.nil_append]
  apply forall_congr'
  intro l
  apply imp_congr_right
  intro hl
  rw [holds_union (hTS.trans hN.symm) (by rw [hTS]; exact hl)]
  constructor
  · rintro (⟨-, hT, hS⟩ | ⟨-, ⟨-, hT⟩, ⟨-, hS⟩⟩)
    · exact ⟨fun _ => hS, fun _ => hT⟩
    · exact ⟨fun h' => absurd h' hT, fun h' => absurd h' hS⟩
  · intro hiff
    by_cases hT : Holds I T l
    · exact Or.inl ⟨h, hT, hiff.mp hT⟩
    · exact Or.inr ⟨by simp [arity, h], ⟨hl, hT⟩, ⟨hl.trans h, fun hS => hT (hiff.mpr hS)⟩⟩

end Semantics

end Alg

end OpenProblems
