module

public import FLTPA.Internal.SignedSum
public import Mathlib.Tactic.LinearCombination

/-!
# Signed binary digits in a model of arithmetic

All table entries are integers in the difference ring. In an expansion
of a whole table, a single digit position is used for all its entries.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def scale (i : V) : Signed V := inc (Exp.exp i)

@[simp] lemma scale_zero : scale (0 : V) = 1 := by simp [scale]
@[simp] lemma scale_pos (i : V) : 0 < scale i := by simp [scale]

lemma scale_mono {i j : V} (h : i ≤ j) : scale i ≤ scale j :=
  inc_le.mpr (exp_monotone_le.mpr h)

lemma scale_add (i j : V) : scale (i+j) = scale i * scale j := by
  simp [scale, exp_add]

lemma scale_succ (i : V) : scale (i+1) = scale i * 2 := by simp [scale, exp_add, map_ofNat]

lemma scale_internal {f : V → V} (hf : Numeric f) : Integral (fun i ↦ scale (f i)) :=
  .embed hf.exp

noncomputable def digit (x : Signed V) (i : V) : Signed V :=
  inc (pos x / Exp.exp i % 2) - inc (pos (-x) / Exp.exp i % 2)

noncomputable def high (x : Signed V) (i : V) : Signed V :=
  inc (pos x / Exp.exp i) - inc (pos (-x) / Exp.exp i)

lemma digit_internal {x : V → Signed V} {d : V → V} (hx : Integral x) (hd : Numeric d) :
    Integral (fun i ↦ digit (x i) (d i)) :=
  .of_diff ((hx.plus.div hd.exp).mod (.const 2)) ((hx.minus.div hd.exp).mod (.const 2))
    (fun _ ↦ rfl)

lemma high_internal {x : V → Signed V} {d : V → V} (hx : Integral x) (hd : Numeric d) :
    Integral (fun i ↦ high (x i) (d i)) :=
  .of_diff (hx.plus.div hd.exp) (hx.minus.div hd.exp) (fun _ ↦ rfl)

lemma digit_abs (x : Signed V) (i : V) : |digit x i| ≤ 1 := by
  unfold digit
  rcases mod_two (pos x / Exp.exp i) with h|h <;>
    rcases mod_two (pos (-x) / Exp.exp i) with h'|h' <;> simp [h,h']

lemma high_step (x : Signed V) (i : V) : high x i = digit x i + 2 * high x (i+1) := by
  have h (a : V) : inc (a / Exp.exp i) =
      2 * inc (a / Exp.exp (i+1)) + inc (a / Exp.exp i % 2) := by
    rw [exp_succ, mul_comm 2 (Exp.exp i), Arithmetic.div_mul]
    simpa only [map_add, map_mul, map_ofNat] using
      congrArg inc (Arithmetic.div_add_mod (a / Exp.exp i) 2).symm
  unfold high digit
  rw [h (pos x), h (pos (-x))]; ring

lemma high_zero {x : Signed V} {n : V} (hx : |x| < scale n) : high x n = 0 := by
  have hh {y : Signed V} (hy : y < scale n) : pos y < Exp.exp n := by
    apply inc_lt.mp
    rw [inc_pos_part]
    exact max_lt hy (scale_pos _)
  have hp := hh ((le_abs_self x).trans_lt hx)
  have hm := hh ((neg_le_abs x).trans_lt hx)
  simp [high, hp, hm]

lemma expand_with_tail (x : Signed V) (n : V) :
    zsum n (fun i ↦ scale i * digit x i) + scale n * high x n = x := by
  have hd := (scale_internal (Numeric.id (V := V))).mul (digit_internal (.const x) .id)
  have ht := (scale_internal (Numeric.id (V := V))).mul (high_internal (.const x) .id)
  refine initial_induction n ((hd.prefixes.add ht).eq (.const x)) ?_ ?_
  · simpa [high] using parts x
  · intro i _ ih
    rw [zsum_succ hd, scale_succ]
    rw [high_step x i] at ih
    linear_combination ih

/-- An endpoint of size exactly `2^h` needs the digit at position `h`. -/
lemma expand {x : Signed V} {h : V} (hx : |x| ≤ scale h) :
    zsum (h+1) (fun i ↦ scale i * digit x i) = x := by
  have hlt : scale h < scale (h+1) := by simp [scale]
  simpa only [high_zero (hx.trans_lt hlt), mul_zero, add_zero] using expand_with_tail x (h+1)

end FLTPA.Crossing
