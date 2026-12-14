import CQC.Labels

/-!
# Inequality (4) as an explicit integer linear form

`form4 S` is a finite multiset of pairs `(c, A)` (an integer coefficient and an index set) with
`∑ c · h(A) = 12 000 000 · δ(h) - lhs(h)` for every set function `h` (`eval_form4`). It is built
from the same lists I–IV as `delta`, with `H(A | B) ↦ h(A ∪ B) - h(B)` and
`I(A ; B | C) ↦ h(A ∪ C) + h(B ∪ C) - h(A ∪ B ∪ C) - h(C)`.

Splitting by the sign of the coefficients (`LForm.pos`, `LForm.neg`, repeated according to the
coefficients) gives inequality (14): `∑_{A ∈ neg} h(A) ≤ ∑_{A ∈ pos} h(A)`.
-/

open Finset

namespace CQC

/-- A homogeneous integer linear form in joint entropies: a multiset of signed index sets. -/
abbrev LForm (α : Type) := Multiset (ℤ × Finset α)

namespace LForm

variable {α : Type} [DecidableEq α]

/-- The value `∑ c · h(A)` of a form at a set function `h`. -/
noncomputable def eval (L : LForm α) (h : Finset α → ℝ) : ℝ := (L.map fun t => (t.1 : ℝ) * h t.2).sum

/-- Evaluation as an additive map. -/
noncomputable def evalHom (h : Finset α → ℝ) : LForm α →+ ℝ where
  toFun L := L.eval h
  map_zero' := by simp [eval]
  map_add' L L' := by simp [eval, Multiset.map_add, Multiset.sum_add]

theorem eval_add (L L' : LForm α) (h : Finset α → ℝ) : (L + L').eval h = L.eval h + L'.eval h :=
  (evalHom h).map_add L L'

theorem eval_zero (h : Finset α → ℝ) : (0 : LForm α).eval h = 0 := (evalHom h).map_zero

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → LForm α) (h : Finset α → ℝ) :
    (∑ i ∈ s, f i).eval h = ∑ i ∈ s, (f i).eval h :=
  map_sum (evalHom h) f s

theorem eval_nsmul (k : ℕ) (L : LForm α) (h : Finset α → ℝ) : (k • L).eval h = k * L.eval h := by
  have := map_nsmul (evalHom h) k L
  simp only [evalHom, nsmul_eq_mul] at this
  exact this

theorem eval_smul (c : ℤ) (L : LForm α) (h : Finset α → ℝ) :
    LForm.eval (L.map fun t => (c * t.1, t.2)) h = c * L.eval h := by
  simp only [eval, Multiset.map_map, Function.comp_def, Int.cast_mul, mul_assoc]
  rw [Multiset.sum_map_mul_left]

theorem eval_neg (L : LForm α) (h : Finset α → ℝ) :
    LForm.eval (L.map fun t => (-t.1, t.2)) h = -L.eval h := by
  simp only [eval, Multiset.map_map, Function.comp_def, Int.cast_neg, neg_mul]
  rw [Multiset.sum_map_neg]

/-- `H(A | B)` as a form. -/
def fH (A B : Finset α) : LForm α := (1, A ∪ B) ::ₘ (-1, B) ::ₘ 0

/-- `I(A ; B | C)` as a form. -/
def fMI (A B C : Finset α) : LForm α :=
  (1, A ∪ C) ::ₘ (1, B ∪ C) ::ₘ (-1, A ∪ B ∪ C) ::ₘ (-1, C) ::ₘ 0

theorem eval_fH (A B : Finset α) (h : Finset α → ℝ) : (fH A B).eval h = H h A B := by
  simp [fH, eval, H]
  ring

theorem eval_fMI (A B C : Finset α) (h : Finset α → ℝ) : (fMI A B C).eval h = MI h A B C := by
  simp [fMI, eval, MI]
  ring

/-- The sets with positive coefficient, repeated according to the coefficient. -/
def pos (L : LForm α) : Multiset (Finset α) := L.bind fun t => Multiset.replicate t.1.toNat t.2

/-- The sets with negative coefficient, repeated according to the coefficient. -/
def neg (L : LForm α) : Multiset (Finset α) := L.bind fun t => Multiset.replicate (-t.1).toNat t.2

/-- `∑ c · h(A) = ∑_{A ∈ pos} h(A) - ∑_{A ∈ neg} h(A)`. -/
theorem eval_eq (L : LForm α) (h : Finset α → ℝ) :
    L.eval h = ((pos L).map h).sum - ((neg L).map h).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [eval, pos, neg]
  | cons t L ih =>
    simp only [eval, pos, neg, Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind,
      Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul] at ih ⊢
    have key : ((t.1.toNat : ℕ) : ℝ) - (((-t.1).toNat : ℕ) : ℝ) = t.1 := by
      have := Int.toNat_sub_toNat_neg t.1
      exact_mod_cast this
    rw [ih]
    rw [← key]
    ring

/-- All index sets occurring in the form. -/
def support (L : LForm α) : Finset α := (L.map Prod.snd).sup

theorem subset_support {L : LForm α} {t : ℤ × Finset α} (ht : t ∈ L) : t.2 ⊆ support L :=
  Multiset.le_sup (Multiset.mem_map_of_mem Prod.snd ht)

theorem subset_support_pos {L : LForm α} {A : Finset α} (hA : A ∈ pos L) : A ⊆ support L := by
  obtain ⟨t, ht, hA⟩ := Multiset.mem_bind.mp hA
  rw [Multiset.eq_of_mem_replicate hA]
  exact subset_support ht

theorem subset_support_neg {L : LForm α} {A : Finset α} (hA : A ∈ neg L) : A ⊆ support L := by
  obtain ⟨t, ht, hA⟩ := Multiset.mem_bind.mp hA
  rw [Multiset.eq_of_mem_replicate hA]
  exact subset_support ht

end LForm

open Obs Idx LForm

variable (Sym : Type) [DecidableEq Sym]

/-- The forms of the coded terms of lists I and III. -/
def Code.form : Code → LForm (Obs Sym)
  | .XX i j => if i ≠ j then fMI {X i} {X j} ∅ else 0
  | .EXX i j => if i ≠ j then fH {E i j} ({X i} ∪ {X j}) else 0
  | .EX i j => if i ≠ j then fMI {E i j} {X i} ∅ else 0
  | .XZ1 i j => if i ≠ j then fH {X j} ({X i} ∪ {Z i j}) else 0
  | .XZ2 i j => if i ≠ j then fH {X i} ({X j} ∪ {Z i j}) else 0
  | .ZX i j => if i ≠ j then fMI {Z i j} {X j} ∅ else 0
  | .ZXX i j k => if Distinct3 i j k then fMI {Z i j} ({X i} ∪ {X k}) ∅ else 0
  | .ZZ i j k => if Distinct3 i j k then fMI ({Z i j} ∪ {X j}) ({Z i k} ∪ {X k}) {X i} else 0
  | .ZE1 i j k => if Distinct3 i j k then fH {Z i k} ({Z i j} ∪ {E j k}) else 0
  | .ZE2 i j k => if Distinct3 i j k then fH {Z k j} ({Z i j} ∪ {E i k}) else 0
  | .W1 i => fH {W i} (Gset i)
  | .W2 i => fMI {W i} (Yset i) ∅
  | .W3 i => fMI (Lset i) (Gset i) ∅
  | .W4 i => fH {W (bar i)} ({W i} ∪ Lset i)

/-- The forms of the coded terms of list II. -/
def Code2.form (a : Sym) : Code2 → LForm (Obs Sym)
  | .D1 r i => fH {D i a r} {X i}
  | .D2 r i j => if i ≠ j then fH {D j a r} ({E i j} ∪ {D i a r}) else 0
  | .D3 r i j => if i ≠ j then fH {D i a (r + 1)} ({Z i j} ∪ {D j a r}) else 0
  | .D4 r i j => if i ≠ j then fH {D j a r} ({Z i j} ∪ {D i a (r + 1)}) else 0

variable {Sym}

theorem Code.eval_form (c : Code) (h : Finset (Obs Sym) → ℝ) :
    (Code.form Sym c).eval h = c.val h := by
  cases c <;> simp only [Code.form, Code.val] <;> (try split_ifs) <;>
    simp only [eval_fH, eval_fMI, eval_zero]

theorem Code2.eval_form (a : Sym) (c : Code2) (h : Finset (Obs Sym) → ℝ) :
    (Code2.form Sym a c).eval h = c.val h a := by
  cases c <;> simp only [Code2.form, Code2.val] <;> (try split_ifs) <;>
    simp only [eval_fH, eval_zero]

/-- The form of a rule term. -/
def ruleForm (i : Idx) (ρ : Rule Sym) : LForm (Obs Sym) := fH {D i ρ.2.2 ρ.2.1} ({W i} ∪ Bu i ρ.1 0)

/-- The form of a recovery term. -/
def liveForm (i : Idx) (a : Sym) : LForm (Obs Sym) := fH (Yset i) ({W i} ∪ {X i} ∪ Bset i a 0)

variable [Fintype Sym]

/-- The form of `δ`. -/
def deltaForm (S : RuleSystem Sym) : LForm (Obs Sym) :=
  (∑ c : Code, Code.form Sym c) + (∑ a : Sym, ∑ c : Code2, Code2.form Sym a c) +
    (∑ i : Idx, ∑ ρ ∈ S.rules, ruleForm i ρ) +
    (∑ i : Idx, ∑ a ∈ univ.filter (fun a => S.live a = true), liveForm i a)

/-- The form of the left-hand side of (4). -/
def lhsForm (S : RuleSystem Sym) : LForm (Obs Sym) := ∑ i : Idx, fH {X i} {D i S.init 0}

/-- **Inequality (4) as a form**: `12 000 000 δ - lhs`. The coefficient is kept inside the pairs
(rather than as a repeated sum), so the form has as many entries as the lists I–IV. -/
def form4 (S : RuleSystem Sym) : LForm (Obs Sym) :=
  (deltaForm S).map (fun t => (12000000 * t.1, t.2)) + (lhsForm S).map fun t => (-t.1, t.2)

theorem eval_deltaForm (S : RuleSystem Sym) (h : Finset (Obs Sym) → ℝ) :
    (deltaForm S).eval h = delta S h := by
  simp only [deltaForm, delta, eval_add, eval_sum, Code.eval_form, Code2.eval_form, ruleForm,
    liveForm, eval_fH, ruleTerm, liveTerm]

theorem eval_lhsForm (S : RuleSystem Sym) (h : Finset (Obs Sym) → ℝ) :
    (lhsForm S).eval h = lhs S h := by
  simp only [lhsForm, lhs, eval_sum, eval_fH]

theorem eval_form4 (S : RuleSystem Sym) (h : Finset (Obs Sym) → ℝ) :
    (form4 S).eval h = 12000000 * delta S h - lhs S h := by
  rw [form4, eval_add, eval_smul, eval_neg, eval_deltaForm, eval_lhsForm]
  push_cast
  ring

/-- Inequality (4) holds for `h` iff `∑_{neg} h ≤ ∑_{pos} h` (the form (14)). -/
theorem ineq4_iff (S : RuleSystem Sym) (h : Finset (Obs Sym) → ℝ) :
    Ineq4 S h ↔ (((form4 S).neg).map h).sum ≤ (((form4 S).pos).map h).sum := by
  have := eval_eq (form4 S) h
  rw [eval_form4] at this
  unfold Ineq4
  constructor <;> intro h' <;> linarith

end CQC
