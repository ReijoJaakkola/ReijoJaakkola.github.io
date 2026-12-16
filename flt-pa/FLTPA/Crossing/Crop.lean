module

public import FLTPA.Crossing.Trial
public import FLTPA.Crossing.Window

/-!
# Changing the dyadic window of a trial

Rows outside the window have their first local table set to zero.
Keeping them with zero value avoids reindexing an internal list.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Trial

open Window

variable (s : Trial V)

noncomputable def crop (L d w : V) : Trial V where
  n := s.n
  u := s.u
  v := s.v
  p r := cut L w (s.p r + d)
  t₁ r x i j := inc (keep L w (s.p r + d)) * s.t₁ r x i j
  t₂ := s.t₂
  t₃ := s.t₃
  t₄ := s.t₄
  hu := s.hu
  hv := s.hv
  hp := cut_numeric _ _ (s.hp.add (.const _))
  ht₁ := fun _ _ _ _ hr hx hi hj ↦
    (Integral.embed (keep_numeric _ _ ((s.hp.compose hr).add (.const _)))).mul
      (s.ht₁ hr hx hi hj)
  ht₂ := s.ht₂
  ht₃ := s.ht₃
  ht₄ := s.ht₄

lemma crop_bounded {k : V} (ht : s.Bounded k 1) (L d w : V) :
    (s.crop L d w).Bounded k 1 := by
  intro r hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht r hr
  refine ⟨?_,h₂,h₃,h₄⟩
  intro x hx i hi j hj
  change |inc (keep L w (s.p r + d)) * s.t₁ r x i j| ≤ 1
  rcases keep_cases L w (s.p r + d) with h|h
  · simp [h]
  · simpa only [h, map_one, one_mul] using h₁ x hx i hi j hj

lemma crop_contract (L d w : V) (x : Quad V) (r : V) :
    (s.crop L d w).contract x r = inc (keep L w (s.p r + d)) * s.contract x r := by
  unfold contract
  rw [← mul_zsum (s.entry_row x r)]
  change zsum (s.wires r) _ = zsum (s.wires r) _
  apply congrArg (zsum _)
  funext j
  simp only [entry, split, crop, mul_assoc]

noncomputable def spill (L d w : V) (x : Quad V) : Signed V :=
  zsum s.n (fun r ↦ carry L w (s.p r + d) * s.contract x r)

noncomputable def tail (L d : V) (x : Quad V) : Signed V :=
  zsum s.n (fun r ↦ dust L (s.p r + d) * s.contract x r)

lemma spill_integral (L d w : V) (x : Quad V) :
    Integral (fun r ↦ carry L w (s.p r + d) * s.contract x r) :=
  (carry_integral L w (s.hp.add (.const d))).mul (s.contract_integral x)

lemma tail_integral (L d : V) (x : Quad V) :
    Integral (fun r ↦ dust L (s.p r + d) * s.contract x r) :=
  (dust_integral L (s.hp.add (.const d))).mul (s.contract_integral x)

/-- An exact decomposition on the common denominator `2^(L+d)`. -/
lemma crop_value (L d w : V) (x : Quad V) :
    scale d * s.value x = scale L * (s.crop L d w).value x +
      scale (L+w) * s.spill L d w x + s.tail L d x := by
  have ha := s.terms_integral x
  have hb := (s.crop L d w).terms_integral x
  have hc := s.spill_integral L d w x
  have he := s.tail_integral L d x
  have hg := (Integral.const (scale L)).mul hb
  have hi := (Integral.const (scale (L+w))).mul hc
  unfold value spill tail
  rw [← mul_zsum ha, ← mul_zsum hb, ← mul_zsum hc]
  rw [show (s.crop L d w).n = s.n from rfl, ← zsum_add hg hi, ← zsum_add (hg.add hi) he]
  apply congrArg (zsum s.n)
  funext r
  rw [crop_contract, ← mul_assoc, ← scale_add, add_comm d, decompose L w]
  change _ = scale L * (scale (cut L w (s.p r + d)) * _) + _ + _
  ring

lemma tail_le {k : V} (hn : s.n ≤ Exp.exp k) (hf : s.Fits k) (ht : s.Bounded k 1)
    (L d : V) {x : Quad V} (hx : Inside k x) :
    |s.tail L d x| ≤ scale (L+3*k) := by
  have hh (r : V) (hr : r < s.n) :
      |dust L (s.p r + d) * s.contract x r| ≤ scale L * scale (2*k) := by
    rw [abs_mul]
    exact mul_le_mul (dust_bound _ _) (contract_abs hf ht hx hr) (abs_nonneg _) (scale_pos _).le
  refine (abs_zsum_le (s.tail_integral L d x) hh).trans ?_
  calc
    _ ≤ scale k * (scale L * scale (2*k)) :=
      mul_le_mul_of_nonneg_right (inc_le.mpr hn)
        (mul_nonneg (scale_pos _).le (scale_pos _).le)
    _ = _ := by rw [← scale_add, ← scale_add]; congr 1; ring

end Trial
end FLTPA.Crossing
