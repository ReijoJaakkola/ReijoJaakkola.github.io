module

public import FLTPA.Crossing.Replacement

/-!
# A fixed precision at all depths in the error calculation of Appendix B

With `U = J*k`, target precision `a*U` and state bound `2^(C*U)`,
one test at `J*(2*a+C+1)` suffices for this calculation. The original
argument iterates `a ↦ a + J*(a+C+1) + 6`. The gain comes from discarding
a whole subtree using its integer value before expanding its children.
The result here assumes the combinatorial construction of a plan.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Plan

lemma depth_loss {h k : V} (hk : 2*h ≤ k) : h*(k/(2*h)+1) ≤ k := by
  apply le_of_mul_le_mul_left _ (show (0:V) < 2 by simp)
  have he := Arithmetic.mul_div_le k (2*h)
  calc
    _ = 2*h*(k/(2*h)) + 2*h := by ring
    _ ≤ k+k := add_le_add he hk
    _ = _ := by ring

lemma slots_bound (h : ℕ) (k : V) :
    slots (k/(2*(h:V))) h * slots (k/(2*(h:V))) h ≤ Exp.exp k := by
  unfold slots
  rw [← exp_add, exp_monotone_le]
  exact le_trans (le_of_eq (by ring)) (Arithmetic.mul_div_le k (2*(h:V)))

def accuracy (J a C : V) : V := J*(2*a+C+1)

lemma precision_eq {U J k : V} (hu : U = J*k) (a C : V) :
    accuracy J a C * k = (a*U+U) + C*U + a*U := by rw [hu]; unfold accuracy; ring

/-- All conclusions are simultaneous in the valuation. The powers
of two, terminal nodes and zero slots depend only on the chosen plan.
The exponent bound in `F` is used only for the availability of the trial. -/
theorem fixed_precision {h : ℕ} {a C J U k : V}
    (hj : 0 < J) (hu : U = J*k) (hk : 2*(h:V) ≤ k)
    (ht : F (accuracy J a C) (2*(h:V)) k) :
    let R := accuracy J a C
    let d := (R+4)*k
    let q := k/(2*(h:V))
    let P := a*U
    let L := d+(P+U)+C*U
    ∃ w : Trial V, w.Fits k ∧ w.Bounded k 1 ∧ w.n ≤ Exp.exp q ∧
      (∀ j < w.n, w.p j < d+R*k) ∧ w.Close k d (R*k) ∧
      ∀ (s : Plan V) (r : V) (f : V → Signed V), Integral f →
        s.Built w f k d (C*U) h r →
        Near L P P (scale L * f r - zsum (slots q h) (s.contribution f d (R*k) q h r L)) := by
  obtain ⟨w,hn,hfit,hb,hw,hc⟩ := ht
  refine ⟨w,hfit,hb,hn,hw,hc,?_⟩
  intro s r f hf hs
  have he := precision_eq hu a C
  rw [he] at hc
  change Near _ _ _ (_ - zsum _ (s.contribution _ _ (accuracy J a C*k) _ _ _ _))
  rw [he]
  have hk' : k ≤ U := hu.symm ▸ Arithmetic.le_mul_of_pos_left hj
  exact flat_error hf (hs.valid hf hn hc)
    (add_le_add (le_refl _) ((depth_loss hk).trans hk'))

end Plan
end FLTPA.Crossing
