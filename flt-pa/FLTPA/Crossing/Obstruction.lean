module

public import FLTPA.Crossing.Expand
public import FLTPA.Crossing.Normalize

/-!
# The arithmetic crossing implication

The statement is uniform in a model of PA. The obstruction at the two
lists of test widths is an explicit hypothesis. All thresholds are
chosen in the same model, after the proposed height bound is given.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma BoundedAt.mono {t : Local V} {r k u v : V} {a b : Signed V}
    (ht : BoundedAt t r k u v a) (h : a ≤ b) : BoundedAt t r k u v b :=
  fun x hx i hi j hj ↦ (ht x hx i hi j hj).trans h

lemma F.to_G {A D k : V} (h : F A D k) : G A D (A+4) k := by
  obtain ⟨s,hn,hf,ht,he,hc⟩ := h
  refine ⟨s, hn, hf, ?_, ?_, hc⟩
  · have hh : 1 ≤ scale ((A+4)*k) := by
      rw [← scale_zero (V := V)]
      exact scale_mono (by simp)
    intro r hr
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ht r hr
    exact ⟨h₁.mono hh, h₂.mono hh, h₃.mono hh, h₄.mono hh⟩
  · intro r hr
    exact (he r hr).le.trans (add_le_add (le_refl _) (Arithmetic.mul_le_mul_right (by simp)))

/-- The factor from the four digit choices is absorbed before cropping.
The original upper bound on the exponents is not needed in this direction. -/
theorem G.to_F {A C D k : V} (hd : 0 < D) (hk : 0 < k) (hc : threshold C D ≤ k)
    (h : G (A+1) (2*D) C k) : F A D k := by
  obtain ⟨s, hn, hf, ht, _, he⟩ := h
  refine normalize hd hk ?_ ?_ (s.expandRows_fits hf (C*k))
    (s.expandRows_bounded k (C*k)) (Trial.expandRows_close ht he)
  · rw [add_mul, one_mul]
  · change s.n * (C*k+1)^4 ≤ _
    rw [mul_comm]
    exact (Arithmetic.mul_le_mul_left hn).trans (digit_count hd hc)

/-- The two lists in Theorem 6.3. All constants are in the model here.
The intended application instantiates them by standard numerals. -/
def BadScales (A D T₀ j₁ j₂ : V) : Prop :=
  ∀ T, T₀ ≤ T → ∃ r < T, ¬F A D (testWidth 100 j₁ T r) ∨ ¬F A D (testWidth 10000 j₂ T r)

def NoCrossingAt (A D : V) : Prop :=
  ∀ C b : V, ∃ k : V, 0 < k ∧ b ≤ k ∧ ¬G A D C k

lemma BadScales.arbitrarily_large {A D T₀ j₁ j₂ : V} (h : BadScales A D T₀ j₁ j₂) (B : V) :
    ∃ k, B < k ∧ ¬F A D k := by
  let T := T₀ + (j₁+j₂+B)
  obtain ⟨r, _, h₁ | h₂⟩ := h T (by unfold T; simp)
  · have hh : j₁+B ≤ T :=
      le_add_left (add_le_add (by simp) (le_refl _))
    exact ⟨_, testWidth_gt hh 100 r, h₁⟩
  · have hh : j₂+B ≤ T :=
      le_add_left (add_le_add (by simp) (le_refl _))
    exact ⟨_, testWidth_gt hh 10000 r, h₂⟩

/-- The model-wise implication of Corollary 6.4. The table bound and the
starting width are universally quantified *after* fixing the two constants. -/
theorem BadScales.noCrossing {A D T₀ j₁ j₂ : V} (hd : 0 < D) (h : BadScales A D T₀ j₁ j₂) :
    NoCrossingAt (A+1) (2*D) := by
  intro C b
  obtain ⟨k,hk,hf⟩ := h.arbitrarily_large (threshold C D + b)
  have hk' : 0 < k := lt_of_le_of_lt (by simp) hk
  exact ⟨k, hk', le_trans (by simp) hk.le, fun hg ↦
    hf (G.to_F hd hk' (le_trans (by simp) hk.le) hg)⟩

end FLTPA.Crossing
