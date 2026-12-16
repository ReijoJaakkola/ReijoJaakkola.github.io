module

public import FLTPA.Signed
public import FLTPA.Contact.Powers

/-!
# Width and count estimates for the crossing test

All widths and coefficients live in the model. In particular the threshold
for the four digit positions can depend on a nonstandard table bound.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma le_quotient {a b d : V} (hd : 0 < d) (h : d * a ≤ b) : a ≤ b / d :=
  lt_succ_iff_le.mp (Arithmetic.lt_of_mul_lt_mul_left
    (h.trans_lt (Arithmetic.lt_mul_div_succ _ hd)))

lemma quotient_anti (k : V) {d d' : V} (hd : 0 < d) (h : d ≤ d') : k / d' ≤ k / d :=
  le_quotient hd ((Arithmetic.mul_le_mul_right h).trans (Arithmetic.mul_div_le _ _))

lemma quotient_le (k : V) {d : V} (hd : 0 < d) : k / d ≤ k :=
  (Arithmetic.le_mul_of_pos_left hd).trans (Arithmetic.mul_div_le _ _)

lemma eighth_step {m : V} (h : 64 ≤ m) : (m + 1)^8 ≤ 2*m^8 := by
  have hh : 16 * (m + 1) ≤ 17 * m := by
    apply inc_le.mp
    have := inc_le.mpr h
    simp only [map_add, map_one, map_ofNat, map_mul] at this ⊢
    linarith
  have hu := pow_le_pow_left₀ (by simp) hh 8
  rw [mul_pow, mul_pow] at hu
  refine le_of_mul_le_mul_left ?_ (show 0 < (16:V)^8 by norm_num)
  refine hu.trans ?_
  rw [← mul_assoc]
  exact Arithmetic.mul_le_mul_right (by norm_num)

/-- A polynomial absorbed by a binary exponential, proved using arithmetic induction. -/
lemma eighth_le {m : V} (h : 64 ≤ m) : m^8 ≤ Exp.exp m := by
  obtain ⟨k, rfl⟩ := exists_add_of_le h
  clear h
  induction k using pa_induction
  · let a : V := 64
    exact ⟨“i. ∃ x y z, x = (&a+i)*(&a+i) ∧ y = x*x ∧
        !powDef.val.emb z (&a+i) 2 ∧ y*y ≤ z”,
      by intro i; simp [pow_two_exp, a]; ring_nf⟩
  case zero =>
    rw [add_zero, ← pow_two_exp, show (64:V) = ((64:ℕ):V) by norm_num, pow_two_natCast]
    norm_num
  case succ i ih =>
    rw [← add_assoc, exp_succ]
    exact (eighth_step (by simp)).trans (Arithmetic.mul_le_mul_left ih)

/-- A sufficient width for expanding four tables with entries bounded by `2^(C*k)`. -/
def threshold (C D : V) : V := 2 * D * (64 + 4 * C * D)

lemma digit_count {C D k : V} (hd : 0 < D) (hk : threshold C D ≤ k) :
    (C*k + 1)^4 * Exp.exp (k / (2*D)) ≤ Exp.exp (k / D) := by
  let m := k / (2*D)
  have hd' : 0 < 2 * D := mul_pos (by simp) hd
  have hm : 64 + 4*C*D ≤ m := le_quotient hd' hk
  have h64 : 64 ≤ m := le_trans (by simp) hm
  have h1 : 1 ≤ m := le_trans (by norm_num) h64
  have hk' : k ≤ 4*D*m := calc
    k ≤ 2*D*(m+1) := (lt_mul_div_succ k hd').le
    _ ≤ 2*D*(m+m) := Arithmetic.mul_le_mul_left (by gcongr)
    _ = _ := by ring
  have hsq : C*k + 1 ≤ m^2 := calc
    C*k + 1 ≤ C*(4*D*m) + m := add_le_add (Arithmetic.mul_le_mul_left hk') h1
    _ = (1 + 4*C*D)*m := by ring
    _ ≤ m*m := Arithmetic.mul_le_mul_right (le_trans (by gcongr; norm_num) hm)
    _ = _ := by ring
  have hpoly : (C*k + 1)^4 ≤ Exp.exp m := calc
    _ ≤ (m^2)^4 := pow_le_pow_left₀ (by simp) hsq _
    _ = m^8 := by ring
    _ ≤ _ := eighth_le h64
  have hm' : m + m ≤ k / D := by
    apply le_quotient hd
    rw [show D * (m + m) = 2 * D * m by ring]
    exact Arithmetic.mul_div_le _ _
  refine (Arithmetic.mul_le_mul_right hpoly).trans ?_
  change Exp.exp m * Exp.exp m ≤ _
  rw [← exp_add]
  exact exp_monotone_le.mpr hm'

/-- The accuracy and number of words after the remainder of a block has
been treated by coordinate tensors. -/
lemma word_budget {b D n s k : V} (hd : 0 < D) (hb : b = 8*D)
    (hn : b ≤ n) (hs : s < b) (hk : k = b*n+s) (A : V) :
    (A+1)*k ≤ 2*b*(A+1)*n ∧
    Exp.exp n * Exp.exp n * Exp.exp (2*s) ≤ Exp.exp (k/(2*D)) := by
  have hb' : 0 < b := hb.symm ▸ mul_pos (by norm_num) hd
  have hs' : s ≤ b*n := (hs.le.trans hn).trans (Arithmetic.le_mul_of_pos_left hb')
  constructor
  · rw [hk]
    calc
      _ ≤ (A+1)*(b*n+b*n) := Arithmetic.mul_le_mul_left (by gcongr)
      _ = _ := by ring
  · rw [← exp_add, ← exp_add, exp_monotone_le]
    apply le_quotient (mul_pos (by norm_num) hd)
    calc
      _ ≤ 2*D*(n+n+2*n) := Arithmetic.mul_le_mul_left
        (add_le_add (le_refl _) (Arithmetic.mul_le_mul_left (hs.le.trans hn)))
      _ = b*n := by rw [hb]; ring
      _ ≤ k := by rw [hk]; simp

/-- After taking the four binary digits as well, the entire list fits. -/
lemma block_budget {b C D n s k : V} (hd : 0 < D) (hb : b = 8*D)
    (hn : b ≤ n) (hs : s < b) (hk : k = b*n+s) (hc : threshold C D ≤ k) :
    (C*k + 1)^4 * (Exp.exp n * Exp.exp n * Exp.exp (2*s)) ≤ Exp.exp (k/D) :=
  (Arithmetic.mul_le_mul_left (word_budget hd hb hn hs hk 0).2).trans (digit_count hd hc)

/-- Width on a list of Theorem 6.3, where the application uses `t = 100`
and `t = 10000`. -/
noncomputable def testWidth (t j T r : V) : V :=
  Exp.exp (1 + 12*r + (t+1)*T - j)

lemma testWidth_gt {j B T : V} (h : j+B ≤ T) (t r : V) :
    B < testWidth t j T r := by
  have hh : j+B ≤ 1 + 12*r + (t+1)*T :=
    h.trans (le_add_left (Arithmetic.le_mul_of_pos_left (by simp)))
  obtain ⟨a, ha⟩ := exists_add_of_le hh
  unfold testWidth
  refine lt_of_le_of_lt ?_ (lt_exp _)
  rw [ha, add_assoc, Arithmetic.add_sub_self']
  simp

end FLTPA.Crossing
