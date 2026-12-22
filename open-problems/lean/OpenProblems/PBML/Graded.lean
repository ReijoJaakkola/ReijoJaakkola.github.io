import Dissertation.PML.Main
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Size

/-!
# Graded polyadic modal logic `PML(p, s, ¬)` with tuple counting

Syntax and semantics for Theorem `mod:th:count` of manuscript 003
(`Polyadic-Boolean-Modal-Logics`). A graded diamond `⟨≥ h T⟩(ψ₀, …, ψ_m)`, for a term
`T = ws R` of `PML(p, s, ¬)` (a word `ws` over `p, s, ¬` applied to the symbol `R`, as in
`Dissertation.PML`), holds at `w` iff at least `h` distinct tuples `b ∈ ⟦T⟧` have `b 0 = w` and
`ψⱼ` true at `b (j + 1)`. A tuple with `b 0 = w` is determined by its successor tuple
`(b 1, …, b (m + 1))`, so this counts distinct successor tuples, whose coordinates may coincide.
The count is a cardinal in `ℕ∞` (`Set.encard`); infinite models are allowed.

Two lengths are used: `size` counts the binary digits of each threshold (the manuscript's "bits of
each threshold"), `usize` counts each threshold `h` as `h` symbols (unary coding). Both count
every operator of a word, every argument position and every connective.
-/

universe u v

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model)

/-- Formulas of graded `PML(p, s, ¬)` over `σ`. -/
inductive GFml (σ : Sig) : Type
  | prop (P : ℕ)
  | neg (φ : GFml σ)
  | conj (φ ψ : GFml σ)
  /-- `⟨≥ h ws R⟩(ψ₀, …, ψ_m)`. -/
  | gdia (h : ℕ) (R : σ.Sym) (ws : List PML.Op) (args : Fin (σ.nargs R + 1) → GFml σ)

variable {σ : Sig} {W : Type u}

namespace GFml

/-- The successor tuples counted by a graded diamond at `w`. -/
def succs (M : Model σ W) (R : σ.Sym) (ws : List PML.Op) (P : Fin (σ.nargs R + 1) → W → Prop)
    (w : W) : Set (Fin (σ.nargs R + 2) → W) :=
  {b | b ∈ PML.termSem M R ws ∧ b 0 = w ∧ ∀ j, P j (b j.succ)}

/-- Truth at a world. -/
def Sat (M : Model σ W) : GFml σ → W → Prop
  | prop P, w => w ∈ M.val P
  | neg φ, w => ¬ φ.Sat M w
  | conj φ ψ, w => φ.Sat M w ∧ ψ.Sat M w
  | gdia h R ws args, w =>
    (h : ℕ∞) ≤ {b : Fin (σ.nargs R + 2) → W | b ∈ PML.termSem M R ws ∧ b 0 = w ∧
      ∀ j, (args j).Sat M (b j.succ)}.encard

/-- Length with binary thresholds. -/
def size : GFml σ → ℕ
  | prop _ => 1
  | neg φ => φ.size + 1
  | conj φ ψ => φ.size + ψ.size + 1
  | gdia h _ ws args => Nat.size h + ws.length + 1 + ∑ j, (args j).size

/-- Length with unary thresholds. -/
def usize : GFml σ → ℕ
  | prop _ => 1
  | neg φ => φ.usize + 1
  | conj φ ψ => φ.usize + ψ.usize + 1
  | gdia h _ ws args => h + ws.length + 1 + ∑ j, (args j).usize

/-- All accessibility relations used are binary. -/
def Binary : GFml σ → Prop
  | prop _ => True
  | neg φ => φ.Binary
  | conj φ ψ => φ.Binary ∧ ψ.Binary
  | gdia _ R _ args => σ.nargs R = 0 ∧ ∀ j, (args j).Binary

theorem size_le_usize : ∀ φ : GFml σ, φ.size ≤ φ.usize
  | prop _ => le_rfl
  | neg φ => by have := size_le_usize φ; simp only [size, usize]; omega
  | conj φ ψ => by
    have := size_le_usize φ
    have := size_le_usize ψ
    simp only [size, usize]; omega
  | gdia h R ws args => by
    simp only [size, usize]
    have h1 : Nat.size h ≤ h := Nat.size_le.2 (Nat.lt_two_pow_self)
    have h2 : ∑ j, (args j).size ≤ ∑ j, (args j).usize :=
      Finset.sum_le_sum fun j _ => size_le_usize (args j)
    omega

end GFml

/-- Pointed satisfiability: true at some world of some model with a non-empty domain. -/
def GSatisfiable (φ : GFml σ) : Prop :=
  ∃ (W : Type u) (_ : Nonempty W) (M : Model σ W) (w : W), φ.Sat M w

end PBML

end OpenProblems
