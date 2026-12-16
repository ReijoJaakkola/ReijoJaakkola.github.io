module

public import FLTPA.Crossing.Digits

/-!
# Splitting a dyadic coefficient into three ranges

The original exponent is `p - L`. At new denominator `2^d` put `y = p + d`.
The retained window has length `w`. All three parts are numerical functions
of the shifted index, even for an internal, nonstandard exponent window.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Window

noncomputable def flag (a b : V) : V := 1 - (a - b)

lemma flag_on {a b : V} (h : a ≤ b) : flag a b = 1 := by
  rw [flag, sub_spec_of_le h, Arithmetic.sub_zero]

lemma flag_off {a b : V} (h : b < a) : flag a b = 0 :=
  sub_spec_of_le (pos_iff_one_le.mp (pos_sub_iff_lt.mpr h))

lemma flag_numeric {a b : V → V} (ha : Numeric a) (hb : Numeric b) :
    Numeric (fun i ↦ flag (a i) (b i)) := (Numeric.const 1).sub (ha.sub hb)

noncomputable def keep (L w y : V) : V := flag L y * (1 - flag (L+w) y)

noncomputable def cut (L w y : V) : V := keep L w y * (y-L)

noncomputable def carry (L w y : V) : Signed V :=
  inc (flag (L+w) y) * scale (y-(L+w))

noncomputable def dust (L y : V) : Signed V :=
  inc (1 - flag L y) * scale y

lemma keep_numeric (L w : V) {p : V → V} (hp : Numeric p) :
    Numeric (fun i ↦ keep L w (p i)) :=
  (flag_numeric (.const L) hp).mul ((Numeric.const 1).sub (flag_numeric (.const _) hp))

lemma cut_numeric (L w : V) {p : V → V} (hp : Numeric p) :
    Numeric (fun i ↦ cut L w (p i)) :=
  (keep_numeric L w hp).mul (hp.sub (.const _))

lemma carry_integral (L w : V) {p : V → V} (hp : Numeric p) :
    Integral (fun i ↦ carry L w (p i)) :=
  (Integral.embed (flag_numeric (.const _) hp)).mul (scale_internal (hp.sub (.const _)))

lemma dust_integral (L : V) {p : V → V} (hp : Numeric p) :
    Integral (fun i ↦ dust L (p i)) :=
  (Integral.embed ((Numeric.const 1).sub (flag_numeric (.const _) hp))).mul (scale_internal hp)

lemma keep_cases (L w y : V) : keep L w y = 0 ∨ keep L w y = 1 := by
  unfold keep
  rcases le_or_gt L y with h | h
  · rcases le_or_gt (L+w) y with h' | h'
    · simp [flag_on h, flag_on h']
    · simp [flag_on h, flag_off h']
  · simp [flag_off h]

lemma cut_lt (L y : V) {w : V} (hw : 0 < w) : cut L w y < w := by
  unfold cut keep
  rcases le_or_gt L y with h | h
  · rcases le_or_gt (L+w) y with h' | h'
    · simpa [flag_on h, flag_on h']
    · rw [flag_on h, flag_off h', Arithmetic.sub_zero, one_mul, one_mul]
      apply lt_of_add_lt_add_left (a := L)
      rw [add_tsub_self_of_le h]
      exact h'
  · simpa [flag_off h]

lemma dust_bound (L y : V) : |dust L y| ≤ scale L := by
  rcases le_or_gt L y with h | h
  · simp [dust, flag_on h, (scale_pos _).le]
  · simpa only [dust, flag_off h, Arithmetic.sub_zero, map_one, one_mul,
        abs_of_pos (scale_pos _)] using scale_mono h.le

lemma decompose (L w y : V) :
    scale y = scale L * (scale (cut L w y) * inc (keep L w y)) +
      scale (L+w) * carry L w y + dust L y := by
  unfold cut keep carry dust
  rcases le_or_gt L y with h | h
  · rcases le_or_gt (L+w) y with h' | h'
    · simp [flag_on h, flag_on h', ← scale_add, add_tsub_self_of_le h']
    · simp [flag_on h, flag_off h', ← scale_add, add_tsub_self_of_le h]
  · have hh : y < L+w := h.trans_le (by simp)
    simp [flag_off h, flag_off hh]

end Window
end FLTPA.Crossing
