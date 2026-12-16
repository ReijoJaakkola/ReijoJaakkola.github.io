module

public import FLTPA.Crossing.Precision
public import FLTPA.Crossing.Window

/-!
# Restoring exact equality after an expansion

For denominator `2^D`, the retained exponents are in `[-L,H)`.
Both correction terms are integers. Bounds use the size of the terminal
tables and the number of terms, and are independent of all original
exponents and of `D`.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Restore

open Window

noncomputable def middle (D L P n : V) (p : V → V) (f : V → Signed V) : Signed V :=
  zsum n (fun i ↦ scale (cut D P (p i + L)) * (inc (keep D P (p i + L)) * f i))

noncomputable def upper (D L P n : V) (p : V → V) (f : V → Signed V) : Signed V :=
  zsum n (fun i ↦ carry D P (p i + L) * f i)

noncomputable def lower (D L n : V) (p : V → V) (f : V → Signed V) : Signed V :=
  zsum n (fun i ↦ dust D (p i + L) * f i)

variable {D L H P n B U : V} {p : V → V} {f : V → Signed V}

lemma split (hp : Numeric p) (hf : Integral f) (D L P n : V) :
    scale L * zsum n (fun i ↦ scale (p i) * f i) =
      scale D * middle D L P n p f + scale (D+P) * upper D L P n p f + lower D L n p f := by
  have hh := hp.add (.const L)
  have he := (scale_internal hp).mul hf
  have ha := (scale_internal (cut_numeric D P hh)).mul
    ((Integral.embed (keep_numeric D P hh)).mul hf)
  have hb := (carry_integral D P hh).mul hf
  have hc := (dust_integral D hh).mul hf
  have ht := (Integral.const (scale D)).mul ha
  have hu := (Integral.const (scale (D+P))).mul hb
  unfold middle upper lower
  rw [← mul_zsum he, ← mul_zsum ha, ← mul_zsum hb, ← zsum_add ht hu, ← zsum_add (ht.add hu) hc]
  apply congrArg (zsum n)
  funext i
  rw [← mul_assoc, ← scale_add, add_comm L, decompose D P]
  ring

lemma lower_bound (hp : Numeric p) (hf : Integral f) (hn : n ≤ Exp.exp U)
    (ht : ∀ i < n, |f i| ≤ scale B) (D L : V) :
    |lower D L n p f| ≤ scale D * scale (U+B) := by
  have hg := (dust_integral D (hp.add (.const L))).mul hf
  have hh (i : V) (hi : i < n) :
      |dust D (p i + L) * f i| ≤ scale D * scale B := by
    rw [abs_mul]
    exact mul_le_mul (dust_bound _ _) (ht i hi) (abs_nonneg _) (scale_pos _).le
  apply (abs_zsum_le hg hh).trans
  refine (mul_le_mul_of_nonneg_right (inc_le.mpr hn)
    (mul_nonneg (scale_pos D).le (scale_pos B).le)).trans_eq ?_
  rw [scale_add]
  change scale U * _ = _
  ring

lemma keep_abs (x : Signed V) (D P y : V) :
    |inc (keep D P y) * x| ≤ |x| := by
  rcases keep_cases D P y with h|h <;> simp [h]

lemma middle_bound (hp : Numeric p) (hf : Integral f) (hn : n ≤ Exp.exp U)
    (ht : ∀ i < n, |f i| ≤ scale B) (D L : V) (hP : 0 < P) :
    |middle D L P n p f| ≤ scale P * scale (U+B) := by
  have hh := hp.add (.const L)
  have ha := (scale_internal (cut_numeric D P hh)).mul
    ((Integral.embed (keep_numeric D P hh)).mul hf)
  apply (abs_zsum_le ha (B := scale P * scale B) (n := n) ?_).trans
  · refine (mul_le_mul_of_nonneg_right (inc_le.mpr hn)
      (mul_nonneg (scale_pos P).le (scale_pos B).le)).trans_eq ?_
    rw [scale_add]
    change scale U * _ = _
    ring
  · intro i hi
    rw [abs_mul, abs_of_pos (scale_pos _)]
    exact mul_le_mul (scale_mono (cut_lt _ _ hP).le) ((keep_abs _ _ _ _).trans (ht i hi))
      (abs_nonneg _) (scale_pos _).le

lemma bound_first {x v y z a b : Signed V} (hl : L ≤ P)
    (he : |scale D * x - v - scale (D+P)*z| * scale P ≤ scale D)
    (hs : scale L * v = scale D*y + scale (D+P)*b + a)
    (ha : |a| ≤ scale D * scale U) :
    |scale L*x - y - scale P*(b+scale L*z)| ≤ scale (U+1) := by
  have hh : scale D * (scale L*x - y - scale P*(b+scale L*z)) =
      (scale D * x - v - scale (D+P)*z) * scale L + a := by
    rw [scale_add D P] at hs ⊢
    linear_combination hs
  have herr := (mul_le_mul_of_nonneg_left (scale_mono hl)
    (abs_nonneg (scale D*x - v - scale (D+P)*z))).trans he
  apply le_of_mul_le_mul_left _ (scale_pos D)
  have hb := abs_add_le ((scale D*x - v - scale (D+P)*z)*scale L) a
  rw [← hh, abs_mul, abs_mul, abs_of_pos (scale_pos _), abs_of_pos (scale_pos _)] at hb
  have h₁ : 1 ≤ scale U := by rw [← scale_zero (V := V)]; exact scale_mono (by simp)
  rw [scale_succ]
  linarith only [hb, herr, ha, mul_le_mul_of_nonneg_left h₁ (scale_pos D).le]

lemma bound_second {x y a b : Signed V} (hl : L ≤ P)
    (hx : |x| ≤ scale U) (hy : |y| ≤ scale P * scale U) (ha : |a| ≤ scale (U+1))
    (he : scale L * x = y + a + scale P * b) : |b| ≤ scale (U+2) := by
  have hh : |scale L * x| ≤ scale P * scale U := by
    rw [abs_mul, abs_of_pos (scale_pos _)]
    exact mul_le_mul (scale_mono hl) hx (abs_nonneg _) (scale_pos _).le
  have hp : 1 ≤ scale P := by rw [← scale_zero (V := V)]; exact scale_mono (by simp)
  have ha' : |a| ≤ scale P * scale (U+1) :=
    ha.trans (le_mul_of_one_le_left (scale_pos _).le hp)
  rw [scale_succ] at ha'
  apply le_of_mul_le_mul_left _ (scale_pos P)
  rw [show (2:V) = 1+1 by norm_num, ← add_assoc, scale_succ, scale_succ]
  obtain ⟨hl₁,hu₁⟩ := abs_le.mp hh
  obtain ⟨hl₂,hu₂⟩ := abs_le.mp hy
  obtain ⟨hl₃,hu₃⟩ := abs_le.mp ha'
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h]
    linarith only [he,hu₁,hl₂,hl₃]
  · rw [abs_of_nonpos h]
    linarith only [he,hl₁,hu₂,hu₃]

/-- The low and high tables correct the middle sum exactly. -/
theorem equality {x : Signed V} (hp : Numeric p) (hf : Integral f) (hn : n ≤ Exp.exp U)
    (ht : ∀ i < n, |f i| ≤ scale B) (hx : |x| ≤ scale B) (hl : L ≤ P) (hP : 0 < P)
    (he : Near D P P (scale D * x - zsum n (fun i ↦ scale (p i)*f i))) :
    ∃ a b : Signed V, |a| ≤ scale (U+B+1) ∧ |b| ≤ scale (U+B+2) ∧
      scale L * x = middle D L P n p f + a + scale P * b := by
  obtain ⟨z,hz⟩ := he
  let b := upper D L P n p f + scale L*z
  let a := scale L*x - middle D L P n p f - scale P*b
  have hh : |a| ≤ scale (U+B+1) :=
    bound_first hl hz (split hp hf _ _ _ _) (lower_bound hp hf hn ht _ _)
  have he' : scale L * x = middle D L P n p f + a + scale P * b := by unfold a; ring
  exact ⟨a,b,hh,bound_second hl (hx.trans (scale_mono (by simp)))
    (middle_bound hp hf hn ht D L hP) hh he',he'⟩

end Restore
end FLTPA.Crossing
