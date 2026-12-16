module

public import FLTPA.Crossing.Crop
public import FLTPA.Crossing.Counts

/-!
# Normalization of the four-party test

The absolute error and the integer multiple are controlled at the same
time. The proof uses ordered ring inequalities after clearing denominators.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma error_budget {a b : Signed V} {P Q L k d : V} (hk : 0 < k)
    (hd : d = P + 4*k) (hq : P+k ≤ Q)
    (ha : |a| * scale Q ≤ scale L) (hb : |b| ≤ scale (L+3*k)) :
    |scale d * a + b| * scale P ≤ scale L * scale d := by
  have ha' : |a| * scale (P+k) ≤ scale L :=
    (mul_le_mul_of_nonneg_left (scale_mono hq) (abs_nonneg _)).trans ha
  have h₁ : |scale d * a| ≤ scale (L+3*k) := calc
    _ = |a| * scale (P+k) * scale (3*k) := by
      rw [abs_mul, abs_of_pos (scale_pos _), show d = P+k+3*k by rw [hd]; ring, scale_add]
      ring
    _ ≤ _ := by
      rw [scale_add L]
      exact mul_le_mul_of_nonneg_right ha' (scale_pos _).le
  have h₂ : |scale d * a + b| ≤ scale (L+4*k) := calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ scale (L+3*k) + scale (L+3*k) := add_le_add h₁ hb
    _ = scale (L+3*k+1) := by rw [scale_succ]; ring
    _ ≤ _ := scale_mono (by
      rw [show L+4*k = L+3*k+k by ring]
      exact add_le_add (le_refl _) (pos_iff_one_le.mp hk))
  refine (mul_le_mul_of_nonneg_right h₂ (scale_pos _).le).trans_eq ?_
  rw [← scale_add, ← scale_add, hd]
  congr 1
  ring

namespace Trial

variable {s : Trial V} {k L P Q d : V}

lemma change_witness (hq : P ≤ Q) (x : Quad V) (z : Signed V) :
    scale L * (scale d * target x - (s.crop L d (d+P)).value x -
        scale (d+P) * (s.spill L d (d+P) x + scale (Q-P) * z)) =
    scale d * (scale L * target x - s.value x - scale (L+Q) * z) + s.tail L d x := by
  have he : scale (L+(d+P)) * scale (Q-P) = scale d * scale (L+Q) := by
    rw [← scale_add, ← scale_add, add_assoc L, add_assoc d, add_tsub_self_of_le hq]
    congr 1
    ring
  have hc := s.crop_value L d (d+P) x
  rw [scale_add L] at hc he
  linear_combination hc - z * he

lemma crop_close (hk : 0 < k) (hd : d = P + 4*k) (hq : P+k ≤ Q)
    (hn : s.n ≤ Exp.exp k) (hf : s.Fits k) (ht : s.Bounded k 1)
    (hc : s.Close k L Q) : (s.crop L d (d+P)).Close k d P := by
  intro x hx
  obtain ⟨z,hz⟩ := hc x hx
  refine ⟨s.spill L d (d+P) x + scale (Q-P) * z, ?_⟩
  apply le_of_mul_le_mul_left _ (scale_pos L)
  rw [← mul_assoc]
  have hw := change_witness (s := s) (L := L) (d := d) ((show P ≤ P+k by simp).trans hq) x z
  have he := error_budget hk hd hq hz (s.tail_le hn hf ht L d hx)
  rw [← hw, abs_mul, abs_of_pos (scale_pos _)] at he
  exact he

end Trial

/-- The normalization lemma of §6.2. The start shift `L` is arbitrary
and there is no upper bound on the shifted exponents in the hypothesis. -/
theorem normalize {s : Trial V} {A D k L Q : V} (hd : 0 < D) (hk : 0 < k)
    (hq : A*k + k ≤ Q) (hn : s.n ≤ Exp.exp (k/D))
    (hf : s.Fits k) (ht : s.Bounded k 1) (hc : s.Close k L Q) : F A D k := by
  let d := (A+4)*k
  have he : d = A*k + 4*k := by unfold d; ring
  have hw : 0 < d + A*k := by
    have hh : 0 < d := mul_pos (by simp) hk
    exact hh.trans_le (by simp)
  have hn' := hn.trans (exp_monotone_le.mpr (quotient_le k hd))
  exact ⟨s.crop L d (d+A*k), hn, hf, s.crop_bounded ht _ _ _,
    fun _ _ ↦ Window.cut_lt _ _ hw, Trial.crop_close hk he hq hn' hf ht hc⟩

lemma F.mono {A A' D D' k : V} (hd : 0 < D) (hk : 0 < k)
    (ha : A ≤ A') (hD : D ≤ D') (h : F A' D' k) : F A D k := by
  obtain ⟨s,hn,hf,ht,he,hc⟩ := h
  have hn' := hn.trans (exp_monotone_le.mpr (quotient_anti k hd hD))
  rcases ha.eq_or_lt with rfl | hlt
  · exact ⟨s, hn', hf, ht, he, hc⟩
  · refine normalize hd hk ?_ hn' hf ht hc
    simpa only [add_mul, one_mul] using
      (Arithmetic.mul_le_mul_right (a := k) (succ_le_iff_lt.mpr hlt))

end FLTPA.Crossing
