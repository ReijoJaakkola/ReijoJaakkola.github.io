module

public import FLTPA.Crossing.Uncross

/-!
# Propagation of approximation errors through a crossing replacement

An arbitrary common denominator is allowed for the child answers.
Only the bit lengths and the accuracy estimates of Appendix B enter.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Trial

variable {s : Trial V} {d L M P H k N : V} {g y : V → Signed V}

lemma combine_near (hg : Integral g) (hy : Integral y)
    (hn : s.n ≤ Exp.exp k) (hp : ∀ r < s.n, s.p r ≤ L+L)
    (hh : ∀ r < s.n, Near d (M+L) (P+k+L) (scale d * g r - y r)) :
    Near (d+L) M P (scale d * s.combine g - s.combine y) := by
  have ha := (scale_internal s.hp).mul hg
  have hb := (scale_internal s.hp).mul hy
  have hc := (Integral.const (scale d)).mul ha
  unfold combine
  rw [← mul_zsum ha, ← zsum_sub hc hb]
  apply Near.sum (hc.sub hb) hn
  intro r hr
  rw [show scale d * (scale (s.p r)*g r) - scale (s.p r)*y r =
    scale (s.p r) * (scale d * g r - y r) by ring]
  exact (hh r hr).shift (by simp) (hp r hr)

theorem propagate {x : V → Quad V} {f : V → Signed V} (hx : Labels x) (hf : Integral f)
    (hi : ∀ i < N, Inside k (x i)) (ht : ∀ i < N, |f i| ≤ 1) (hN : N ≤ Exp.exp H)
    (hc : s.Close k L M) (hn : s.n ≤ Exp.exp k) (hp : ∀ r < s.n, s.p r ≤ L+L)
    (hM : P+1+H ≤ M) (hy : Integral y)
    (hh : ∀ r < s.n, Near d (P+1+L) (P+1+k+L) (scale d * s.child x f N r - y r)) :
    Near (d+L) P P (scale (d+L) * zsum N (fun i ↦ f i * target (x i)) - s.combine y) := by
  have old := (uncross hc hx hf hi ht hN hM).weaken
    (le_trans (show P+1 ≤ P+1+H by simp) hM) (le_refl _)
  have he : Near (d+L) (P+1) (P+1) (scale d *
      (scale L * zsum N (fun i ↦ f i * target (x i)) - s.combine (s.child x f N))) :=
    old.move (by rw [add_assoc]) (le_of_eq (by ring))
  rw [_root_.mul_sub, ← mul_assoc, ← scale_add] at he
  have hnew := combine_near (s.child_integral hx hf N) hy hn hp hh
  exact he.trans hnew |>.weaken (by simp) (le_refl _)

/-- The precisions displayed in Appendix B suffice for this step.
Here `U = J*k`, `R = J*(a+C+1)`, and `A` is the next required accuracy
per unit of width. This also applies with a smaller `A` whenever the
displayed inequality holds. -/
theorem patch_step {x : V → Quad V} {f : V → Signed V} {U J a C R A : V}
    (hk : 0 < k) (hJ : 0 < J) (hU : U = J*k) (hR : R = J*(a+C+1))
    (hA : a*U+1+k+(R+4)*k ≤ A*U)
    (hx : Labels x) (hf : Integral f) (hi : ∀ i < N, Inside k (x i))
    (ht : ∀ i < N, |f i| ≤ 1) (hN : N ≤ Exp.exp (C*U))
    (hc : s.Close k ((R+4)*k) (R*k)) (hn : s.n ≤ Exp.exp k)
    (hp : ∀ r < s.n, s.p r < (R+4)*k+R*k)
    (hy : Integral y) (hh : ∀ r < s.n,
      Near d (A*U) (A*U) (scale d * s.child x f N r - y r)) :
    Near (d+(R+4)*k) (a*U) (a*U) (scale (d+(R+4)*k) *
      zsum N (fun i ↦ f i * target (x i)) - s.combine y) := by
  apply propagate hx hf hi ht hN hc hn _ _ hy
  · intro r hr
    exact (hh r hr).weaken ((add_le_add (by simp) (le_refl _)).trans hA) hA
  · intro r hr
    exact (hp r hr).le.trans (add_le_add (le_refl _) (Arithmetic.mul_le_mul_right (by simp)))
  · have hh : 1 ≤ U := pos_iff_one_le.mp (hU.symm ▸ mul_pos hJ hk)
    refine (add_le_add (add_le_add (le_refl _) hh) (le_refl _)).trans_eq ?_
    rw [hR,hU]; ring

lemma original_budget (a R : V) (hk : 0 < k) {U : V} (hu : k ≤ U) :
    a*U+1+k+(R+4)*k ≤ (a+R+6)*U := by
  have hh : 1 ≤ U := (pos_iff_one_le.mp hk).trans hu
  refine (add_le_add (add_le_add (add_le_add (le_refl _) hh) hu)
    (Arithmetic.mul_le_mul_left hu)).trans_eq ?_
  ring

end Trial
end FLTPA.Crossing
