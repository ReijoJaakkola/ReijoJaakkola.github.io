import CQC.Entropy

/-!
# The finite information inequality (Section 4)

Six indices `I = {0,1} × ℤ/3`, formal observations `X i, W i, E i j, Z i j, D i a r`,
the error term `δ` (lists I–IV) and the inequality (4)
`∑ i, H(X i | D i (a*,0)) ≤ 12 000 000 δ`.

The data of the inequality are abstracted into a `RuleSystem`: a finite alphabet, a finite
list of local rules `(u, b, a)`, a set of live symbols and the initial symbol `a*`.
-/

open Finset

namespace CQC

/-- The six indices `{0,1} × ℤ/3ℤ`. -/
abbrev Idx := Bool × ZMod 3

namespace Idx

/-- `i ↦ ī` (change the first coordinate). -/
def bar (i : Idx) : Idx := (!i.1, i.2)
/-- `i ↦ i⁺`. -/
def pl (i : Idx) : Idx := (i.1, i.2 + 1)
/-- `i ↦ i⁻`. -/
def mi (i : Idx) : Idx := (i.1, i.2 - 1)

theorem pl_ne (i : Idx) : pl i ≠ i := by revert i; decide
theorem mi_ne (i : Idx) : mi i ≠ i := by revert i; decide
theorem pl_ne_mi (i : Idx) : pl i ≠ mi i := by revert i; decide
theorem bar_ne (i : Idx) : bar i ≠ i := by revert i; decide
theorem bar_ne_pl (i : Idx) : bar i ≠ pl i := by revert i; decide
theorem bar_ne_mi (i : Idx) : bar i ≠ mi i := by revert i; decide
theorem bar_pl (i : Idx) : bar (pl i) = pl (bar i) := by revert i; decide
theorem bar_mi (i : Idx) : bar (mi i) = mi (bar i) := by revert i; decide
theorem pl_mi (i : Idx) : pl (mi i) = i := by revert i; decide
theorem mi_pl (i : Idx) : mi (pl i) = i := by revert i; decide

/-- `i ↦ i⁺` as a permutation. -/
def plEquiv : Idx ≃ Idx where
  toFun := pl
  invFun := mi
  left_inv := mi_pl
  right_inv := pl_mi

/-- `i ↦ i⁻` as a permutation. -/
def miEquiv : Idx ≃ Idx where
  toFun := mi
  invFun := pl
  left_inv := pl_mi
  right_inv := mi_pl

/-- For two distinct indices there is a third one. -/
theorem exists_third (i j : Idx) : ∃ k, k ≠ i ∧ k ≠ j := by revert i j; decide

/-- For two indices there are two further distinct ones. -/
theorem exists_two (i : Idx) : ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k := by revert i; decide

end Idx

/-- The formal observations. -/
inductive Obs (Sym : Type) where
  | X : Idx → Obs Sym
  | W : Idx → Obs Sym
  | E : Idx → Idx → Obs Sym
  | Z : Idx → Idx → Obs Sym
  | D : Idx → Sym → ℕ → Obs Sym
  deriving DecidableEq

namespace Obs
/-- The position of an observation (`r` for `D i a r`, zero otherwise). -/
def pos {Sym : Type} : Obs Sym → ℕ
  | D _ _ r => r
  | _ => 0
end Obs

/-- A rule `(u, b, a)`: input word, displacement, output symbol. -/
abbrev Rule (Sym : Type) := List Sym × ℕ × Sym

/-- The data from which inequality (4) is built. -/
structure RuleSystem (Sym : Type) where
  rules : Finset (Rule Sym)
  live : Sym → Bool
  init : Sym

open Obs Idx

variable {Sym : Type} [DecidableEq Sym]

/-- `B_i(a, r) = (D_{i⁺}(a, r), D_{i⁻}(a, r))`. -/
def Bset (i : Idx) (a : Sym) (r : ℕ) : Finset (Obs Sym) := {D (pl i) a r} ∪ {D (mi i) a r}

/-- `B_i(u; k)`: concatenation of `B_i(u_r, k + r)`. -/
def Bu (i : Idx) : List Sym → ℕ → Finset (Obs Sym)
  | [], _ => ∅
  | a :: u, k => Bset i a k ∪ Bu i u (k + 1)

/-- `D_i(w)` for a word `w` placed from position `s` on. -/
def Dl (i : Idx) : List Sym → ℕ → Finset (Obs Sym)
  | [], _ => ∅
  | a :: w, s => {D i a s} ∪ Dl i w (s + 1)

/-- `Y_i = (X_{i⁺}, X_{i⁻})`. -/
def Yset (i : Idx) : Finset (Obs Sym) := {X (pl i)} ∪ {X (mi i)}
/-- `G_i = (X_i, Y_i)`. -/
def Gset (i : Idx) : Finset (Obs Sym) := {X i} ∪ Yset i
/-- `L_i = (Z_{i,ī}, Z_{i⁺,ī⁺}, Z_{i⁻,ī⁻})`. -/
def Lset (i : Idx) : Finset (Obs Sym) :=
  {Z i (bar i)} ∪ ({Z (pl i) (bar (pl i))} ∪ {Z (mi i) (bar (mi i))})

set_option synthInstance.maxSize 4096 in
/-- Codes for the terms of lists I and III. Terms whose free indices are required to be
distinct evaluate to `0` when they are not. -/
inductive Code where
  | XX (i j : Idx) | EXX (i j : Idx) | EX (i j : Idx) | XZ1 (i j : Idx) | XZ2 (i j : Idx)
  | ZX (i j : Idx) | ZXX (i j k : Idx) | ZZ (i j k : Idx) | ZE1 (i j k : Idx) | ZE2 (i j k : Idx)
  | W1 (i : Idx) | W2 (i : Idx) | W3 (i : Idx) | W4 (i : Idx)
  deriving Fintype

/-- Codes for the terms of list II (for a fixed symbol). -/
inductive Code2 where
  | D1 (r : Fin 3) (i : Idx) | D2 (r : Fin 3) (i j : Idx)
  | D3 (r : Fin 2) (i j : Idx) | D4 (r : Fin 2) (i j : Idx)
  deriving Fintype

/-- Pairwise distinctness of three indices. -/
def Distinct3 (i j k : Idx) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

instance (i j k : Idx) : Decidable (Distinct3 i j k) := by unfold Distinct3; infer_instance

/-- Value of a coded term of lists I and III. -/
def Code.val (h : Finset (Obs Sym) → ℝ) : Code → ℝ
  -- List I
  | .XX i j => if i ≠ j then MI h {X i} {X j} ∅ else 0
  | .EXX i j => if i ≠ j then H h {E i j} ({X i} ∪ {X j}) else 0
  | .EX i j => if i ≠ j then MI h {E i j} {X i} ∅ else 0
  | .XZ1 i j => if i ≠ j then H h {X j} ({X i} ∪ {Z i j}) else 0
  | .XZ2 i j => if i ≠ j then H h {X i} ({X j} ∪ {Z i j}) else 0
  | .ZX i j => if i ≠ j then MI h {Z i j} {X j} ∅ else 0
  | .ZXX i j k => if Distinct3 i j k then MI h {Z i j} ({X i} ∪ {X k}) ∅ else 0
  | .ZZ i j k => if Distinct3 i j k then MI h ({Z i j} ∪ {X j}) ({Z i k} ∪ {X k}) {X i} else 0
  | .ZE1 i j k => if Distinct3 i j k then H h {Z i k} ({Z i j} ∪ {E j k}) else 0
  | .ZE2 i j k => if Distinct3 i j k then H h {Z k j} ({Z i j} ∪ {E i k}) else 0
  -- List III
  | .W1 i => H h {W i} (Gset i)
  | .W2 i => MI h {W i} (Yset i) ∅
  | .W3 i => MI h (Lset i) (Gset i) ∅
  | .W4 i => H h {W (bar i)} ({W i} ∪ Lset i)

/-- Value of a coded term of list II for the symbol `a`. -/
def Code2.val (h : Finset (Obs Sym) → ℝ) (a : Sym) : Code2 → ℝ
  | .D1 r i => H h {D i a r} {X i}
  | .D2 r i j => if i ≠ j then H h {D j a r} ({E i j} ∪ {D i a r}) else 0
  | .D3 r i j => if i ≠ j then H h {D i a (r + 1)} ({Z i j} ∪ {D j a r}) else 0
  | .D4 r i j => if i ≠ j then H h {D j a r} ({Z i j} ∪ {D i a (r + 1)}) else 0

/-- A rule term of list IV: `H(D_i(a, b) | W_i B_i(u; 0))`. -/
def ruleTerm (h : Finset (Obs Sym) → ℝ) (i : Idx) (ρ : Rule Sym) : ℝ :=
  H h {D i ρ.2.2 ρ.2.1} ({W i} ∪ Bu i ρ.1 0)

/-- A recovery term of list IV: `H(Y_i | W_i X_i B_i(a, 0))`. -/
def liveTerm (h : Finset (Obs Sym) → ℝ) (i : Idx) (a : Sym) : ℝ :=
  H h (Yset i) ({W i} ∪ {X i} ∪ Bset i a 0)

variable [Fintype Sym]

/-- The error term `δ`: the sum of all terms of lists I–IV. -/
def delta (S : RuleSystem Sym) (h : Finset (Obs Sym) → ℝ) : ℝ :=
  (∑ c : Code, c.val h) + (∑ a : Sym, ∑ c : Code2, c.val h a) +
    (∑ i : Idx, ∑ ρ ∈ S.rules, ruleTerm h i ρ) +
    (∑ i : Idx, ∑ a ∈ univ.filter (fun a => S.live a = true), liveTerm h i a)

/-- The left-hand side of (4): `∑_i H(X_i | D_i(a*, 0))`. -/
def lhs (S : RuleSystem Sym) (h : Finset (Obs Sym) → ℝ) : ℝ :=
  ∑ i : Idx, H h {X i} {D i S.init 0}

/-- Inequality (4) for the set function `h`. -/
def Ineq4 (S : RuleSystem Sym) (h : Finset (Obs Sym) → ℝ) : Prop :=
  lhs S h ≤ 12000000 * delta S h

end CQC
