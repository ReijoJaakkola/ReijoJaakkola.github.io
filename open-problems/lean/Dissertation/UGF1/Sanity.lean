import Dissertation.UGF1.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# UGF₁ (manuscript 005): sanity checks of the definitions

The three examples after Definition `int:def:ugf` (lines 99–103), with ternary `R, S`, unary `P`
and binary `T`, and variables `x, y, z = 0, 1, 2`:

* `∃y∃z(R(x,y,z) ∧ S(z,y,x) ∧ P(y) ∧ x ≠ z)` is in UGF₁ (`ex1_ugf1`);
* `∃y∃z(R(x,y,z) ∧ T(x,y))` is guarded and one-dimensional but not uniform (`ex2_*`);
* `∃z(R(x,y,z) ∧ P(z))` is guarded and uniform but not one-dimensional (`ex3_*`).
-/

namespace Dissertation

namespace UGF

namespace Sanity1

open Fml

/-- Ternary `R, S`, unary `P`, binary `T`. -/
inductive Sym
  | R | S | P | T
  deriving DecidableEq

/-- The vocabulary of the examples. -/
abbrev voc : Vocab := ⟨Sym, fun | .R => 3 | .S => 3 | .P => 1 | .T => 2⟩

/-- `∃y∃z(R(x,y,z) ∧ S(z,y,x) ∧ P(y) ∧ x ≠ z)`. -/
def ex1 : Fml voc ℕ :=
  ex {1, 2} (conj (rel Sym.R ![0, 1, 2])
    (conj (rel Sym.S ![2, 1, 0]) (conj (rel Sym.P ![1]) (neg (eq 0 2)))))

/-- `∃y∃z(R(x,y,z) ∧ T(x,y))`. -/
def ex2 : Fml voc ℕ := ex {1, 2} (conj (rel Sym.R ![0, 1, 2]) (rel Sym.T ![0, 1]))

/-- `∃z(R(x,y,z) ∧ P(z))`. -/
def ex3 : Fml voc ℕ := ex {2} (conj (rel Sym.R ![0, 1, 2]) (rel Sym.P ![2]))

theorem fv_R : (rel Sym.R ![0, 1, 2] : Fml voc ℕ).freeVars = {0, 1, 2} := by decide

theorem ex1_ugf1 : ex1.IsUGF1 := by
  unfold ex1
  refine isUGF1_block (α := (rel Sym.R ![0, 1, 2] : Fml voc ℕ)) trivial ?_ ?_ ?_
  · rw [fv_R]
    refine .conj (.base ?_) (.conj (.base ?_) (.neg (.base (piece_eq (by decide) (by decide)))))
    · exact ⟨isUGF1_atom trivial, by decide, Or.inr (Or.inr ⟨Sym.S, ![2, 1, 0], rfl, by decide⟩)⟩
    · exact piece_of_card_le_one (isUGF1_atom trivial) (by decide) (by decide)
  · rw [fv_R]
    decide
  · decide

theorem ex2_gf : ex2.IsGF := .ex trivial (.rel _ _) (by decide) (by decide)

theorem ex2_oneDim : ex2.OneDim := by
  intro ys χ h
  rcases h with h | h | h | h
  · cases h
    decide
  · cases h
  · cases h
  · cases h

theorem ex2_not_uniform : ¬ ex2.IsUniform := by
  intro h
  have hm := h (conj (rel Sym.R ![0, 1, 2]) (rel Sym.T ![0, 1])) (Or.inr (Or.inl rfl))
  have hfv : (conj (rel Sym.R ![0, 1, 2]) (rel Sym.T ![0, 1]) : Fml voc ℕ).freeVars =
      {0, 1, 2} := by decide
  rw [hfv] at hm
  cases hm with
  | base h =>
    obtain ⟨-, h | ⟨x, -, h⟩ | ⟨x, y, -, -, h⟩ | h | ⟨zs, α, χ, h, -⟩⟩ := h
    · rw [hfv] at h
      exact absurd h (by decide)
    · rw [hfv] at h
      have := congrArg Finset.card h
      rw [Finset.card_singleton] at this
      exact absurd this (by decide)
    · cases h
    · exact h
    · cases h
  | conj _ h2 =>
    cases h2 with
    | base h =>
      obtain ⟨-, h | ⟨x, -, h⟩ | ⟨x, y, -, -, h⟩ | h | ⟨zs, α, χ, h, -⟩⟩ := h
      · exact absurd h (by decide)
      · have := congrArg Finset.card h
        rw [Finset.card_singleton] at this
        exact absurd this (by decide)
      · cases h
      · exact absurd (show Finset.univ.image ![0, 1] = ({0, 1, 2} : Finset ℕ) from h)
          (by decide)
      · cases h

theorem ex3_gf : ex3.IsGF := .ex trivial (.rel _ _) (by decide) (by decide)

theorem ex3_uniform : ex3.IsUniform := by
  unfold ex3
  rw [isUniform_ex]
  refine ⟨.base ⟨ex3_gf, Or.inr (Or.inr (Or.inr (Or.inr ⟨{2}, _, _, rfl, rfl⟩)))⟩, ?_⟩
  have hb : BoolComb (Piece ({0, 1, 2} : Finset ℕ))
      (conj (rel Sym.R ![0, 1, 2]) (rel Sym.P ![2]) : Fml voc ℕ) := by
    refine .conj (.base ?_) (.base ?_)
    · exact fv_R ▸ piece_atom (α := (rel Sym.R ![0, 1, 2] : Fml voc ℕ)) trivial
    · exact piece_of_card_le_one (isUGF1_atom trivial) (by decide) (by decide)
  exact (isUGF1_of_boolComb hb).1.2

theorem ex3_not_oneDim : ¬ ex3.OneDim := by
  intro h
  have := h {2} _ (self_mem_sub _)
  exact absurd this (by decide)

end Sanity1

end UGF

end Dissertation
