module

public import FLTPA.Crossing.Digits

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Write a digit choice as two pairs of positions in base `N`. -/
noncomputable def d₁ (N d : V) : V := d / (N*N) / N
noncomputable def d₂ (N d : V) : V := d / (N*N) % N
noncomputable def d₃ (N d : V) : V := d % (N*N) / N
noncomputable def d₄ (N d : V) : V := d % (N*N) % N

noncomputable def shift (N d : V) : V :=
  (d₁ N d + d₂ N d) + (d₃ N d + d₄ N d)

lemma d₁_numeric (N : V) {p : V → V} (hp : Numeric p) : Numeric (fun i ↦ d₁ N (p i)) :=
  (hp.div (.const _)).div (.const _)

lemma d₂_numeric (N : V) {p : V → V} (hp : Numeric p) : Numeric (fun i ↦ d₂ N (p i)) :=
  (hp.div (.const _)).mod (.const _)

lemma d₃_numeric (N : V) {p : V → V} (hp : Numeric p) : Numeric (fun i ↦ d₃ N (p i)) :=
  (hp.mod (.const _)).div (.const _)

lemma d₄_numeric (N : V) {p : V → V} (hp : Numeric p) : Numeric (fun i ↦ d₄ N (p i)) :=
  (hp.mod (.const _)).mod (.const _)

lemma shift_numeric (N : V) {p : V → V} (hp : Numeric p) : Numeric (fun i ↦ shift N (p i)) :=
  ((d₁_numeric N hp).add (d₂_numeric N hp)).add ((d₃_numeric N hp).add (d₄_numeric N hp))

noncomputable def pairProduct (x y : Signed V) (N d : V) : Signed V :=
  scale (d/N + d%N) * (digit x (d/N) * digit y (d%N))

lemma pairProduct_internal (x y : Signed V) (N : V) : Integral (pairProduct x y N) := by
  have hd := Numeric.id.div (Numeric.const N)
  have he := Numeric.id.mod (Numeric.const N)
  exact (scale_internal (hd.add he)).mul
    ((digit_internal (.const x) hd).mul (digit_internal (.const y) he))

lemma expand_pair {x y : Signed V} {h : V} (hx : |x| ≤ scale h) (hy : |y| ≤ scale h) :
    zsum ((h+1)*(h+1)) (pairProduct x y (h+1)) = x*y := by
  have hd (z : Signed V) : Integral (fun i ↦ scale i * digit z i) :=
    (scale_internal .id).mul (digit_internal (.const z) .id)
  have hh := zsum_product (hd x) (hd y) (h+1) (h+1)
  rw [expand hx, expand hy] at hh
  refine Eq.trans (congrArg (zsum _) (funext fun d ↦ ?_)) hh
  unfold pairProduct
  rw [scale_add]
  ring

/-- Expand a fourfold product. The output is flat so the same index can
be used in the four local tables independently of the contracted wires. -/
lemma expand_four {x y z w : Signed V} {h : V}
    (hx : |x| ≤ scale h) (hy : |y| ≤ scale h) (hz : |z| ≤ scale h) (hw : |w| ≤ scale h) :
    zsum ((h+1)^4) (fun d ↦ scale (shift (h+1) d) *
      ((digit x (d₁ (h+1) d) * digit y (d₂ (h+1) d)) *
       (digit z (d₃ (h+1) d) * digit w (d₄ (h+1) d)))) = (x*y)*(z*w) := by
  let N := h+1
  have hh := zsum_product (pairProduct_internal x y N) (pairProduct_internal z w N)
    (N*N) (N*N)
  rw [expand_pair hx hy, expand_pair hz hw, show (N*N)*(N*N) = (h+1)^4 by unfold N; ring] at hh
  refine Eq.trans (congrArg (zsum _) (funext fun d ↦ ?_)) hh
  unfold shift pairProduct d₁ d₂ d₃ d₄ N
  rw [scale_add]
  ring

end FLTPA.Crossing
