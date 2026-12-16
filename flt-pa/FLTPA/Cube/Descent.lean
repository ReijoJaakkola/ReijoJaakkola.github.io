module

public import FLTPA.Cube.Minimal
public import FLTPA.Cube.Extraction

/-!
# Fermat's Last Theorem for exponent three in every model of PA

The smaller signed triple contradicts the least positive squared product.
The last step returns to the original semiring and the graph of exponentiation.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Signed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma triple_cubes {u v k : Signed V} (hc : IsCoprime u v) (hn : u * v * (u - v) ≠ 0)
    (he : u * v * (u - v) = k ^ 3) :
    ∃ a b c, u = a ^ 3 ∧ v = b ^ 3 ∧ u - v = c ^ 3 := by
  obtain ⟨huv, hd⟩ := mul_ne_zero_iff.mp hn
  have hud : IsCoprime u (u - v) := by
    rw [show u - v = -v + u * 1 by ring]
    exact hc.neg_right.add_mul_left_right 1
  have hvd : IsCoprime v (u - v) := by
    rw [show u - v = u + v * (-1) by ring]
    exact hc.symm.add_mul_left_right (-1)
  obtain ⟨a, ha⟩ := cube_of_coprime (left_ne_zero_of_mul huv) (hc.mul_right hud)
    (c := k) (by rw [← he]; ring)
  obtain ⟨b, hb⟩ := cube_of_coprime (right_ne_zero_of_mul huv) (hc.symm.mul_right hvd)
    (c := k) (by rw [← he]; ring)
  obtain ⟨c, hc⟩ := cube_of_coprime hd (hud.symm.mul_right hvd.symm)
    (c := k) (by rw [← he]; ring)
  exact ⟨a, b, c, ha, hb, hc⟩

lemma product_decrease {x y z p c A : Signed V} (hn : x * y * z ≠ 0) (hz : z = 3 * c)
    (hp : p ^ 3 * A = c ^ 3) : p ^ 2 < (x * y * z) ^ 2 := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp [hz] at hn
  have hA : A ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 hc (by simpa using hp.symm)
  have hle : |p| ≤ |c| := by
    have hh : |p| ^ 3 ≤ |c| ^ 3 := by
      rw [← abs_pow, ← abs_pow, ← hp, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_abs hA)
    exact le_of_not_gt (fun h ↦ not_lt_of_ge hh (pow_lt_pow_left₀ h (abs_nonneg _) (by decide)))
  have hz' : |c| < |z| := by
    rw [hz, abs_mul, abs_of_pos (by norm_num : (0 : Signed V) < 3)]
    exact lt_mul_of_one_lt_left (abs_pos.mpr hc) (by norm_num)
  rw [_root_.sq_lt_sq, abs_mul (x * y)]
  exact (hle.trans_lt hz').trans_le (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_abs (left_ne_zero_of_mul hn)))

lemma scalar_parameters {t y c : Signed V} (ht : t ≠ 0) (hc : IsCoprime (3 * t) y)
    (he : t * (27 * t ^ 2 - 9 * t * y + y ^ 2) = c ^ 3) : ∃ k, t = k ^ 3 := by
  have hy : IsCoprime t y := (IsCoprime.mul_left_iff.mp hc).2
  apply cube_of_coprime ht _ he
  rw [show 27 * t ^ 2 - 9 * t * y + y ^ 2 = y ^ 2 + t * (27*t - 9*y) by ring]
  exact hy.pow_right.add_mul_left_right _

theorem no_minimal {x y z : Signed V} (h : Minimal x y z) : False := by
  obtain ⟨x, y, z, h, hz⟩ := orient h
  obtain ⟨t, c, ht, _, hz, hc, heq⟩ := h.prepare hz
  obtain ⟨k, hk⟩ := scalar_parameters ht hc heq
  obtain ⟨u, v, huv, hp⟩ := Eis.extract_parameters ht hc heq
  have hn : u * v * (u - v) ≠ 0 := hp ▸ ht
  obtain ⟨a, b, d, ha, hb, hd⟩ := triple_cubes huv hn (hp.symm.trans hk)
  have he : b ^ 3 + d ^ 3 = a ^ 3 := by rw [← ha, ← hb, ← hd]; ring
  have hp' : t = (b * d * a) ^ 3 := by rw [hp, hd, ha, hb]; ring
  have hne : b * d * a ≠ 0 := fun hzero ↦ ht (by rw [hp', hzero]; simp)
  have hlt := product_decrease (p := b * d * a) h.nz hz
    (A := 27 * t ^ 2 - 9 * t * y + y ^ 2) (by rw [← hp']; exact heq)
  exact not_lt_of_ge (h.least b d a hne he) hlt

theorem no_signed_cube {x y z : Signed V} (hn : x * y * z ≠ 0) :
    x ^ 3 + y ^ 3 ≠ z ^ 3 := by
  intro heq
  obtain ⟨_, _, _, h⟩ := minimal_exists hn heq
  exact no_minimal h

end FLTPA.Signed

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma pow_standard_exponent (x : V) (n : ℕ) : pow x (n : V) = x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, pow_succ, ih, _root_.pow_succ]

lemma pow_three_eq (x : V) : pow x 3 = x ^ 3 := by
  simpa using pow_standard_exponent x 3

/-- Exponent three, in every model of PA. -/
theorem exponent_three_in : ExponentThreeIn V := by
  intro x y z hx hy hz heq
  have hn : Signed.inc x * Signed.inc y * Signed.inc z ≠ 0 :=
    (mul_pos (mul_pos (Signed.inc_pos.mpr hx) (Signed.inc_pos.mpr hy)) (Signed.inc_pos.mpr hz)).ne'
  apply Signed.no_signed_cube hn
  simp only [pow_three_eq] at heq
  simpa only [map_add, map_pow] using congrArg Signed.inc heq

theorem exponent_three : ExponentThree := fun _ _ _ ↦ exponent_three_in

end FLTPA
