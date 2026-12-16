module

public import FLTPA.Crossing.FourDigits
public import FLTPA.Crossing.Trial

/-!
# Ternary expansion of an entire witness

For each old row use one row per four digit positions. Only the four
digits and the old row number enter the new power of two. This preserves
locality in the four parties.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Trial

variable (s : Trial V)

noncomputable def expandRows (h : V) : Trial V where
  n := s.n * (h+1)^4
  u r := s.u (r/(h+1)^4)
  v r := s.v (r/(h+1)^4)
  p r := s.p (r/(h+1)^4) + shift (h+1) (r%(h+1)^4)
  t₁ r x i j := digit (s.t₁ (r/(h+1)^4) x i j) (d₁ (h+1) (r%(h+1)^4))
  t₂ r x i j := digit (s.t₂ (r/(h+1)^4) x i j) (d₂ (h+1) (r%(h+1)^4))
  t₃ r x i j := digit (s.t₃ (r/(h+1)^4) x i j) (d₃ (h+1) (r%(h+1)^4))
  t₄ r x i j := digit (s.t₄ (r/(h+1)^4) x i j) (d₄ (h+1) (r%(h+1)^4))
  hu := s.hu.compose (Numeric.id.div (.const _))
  hv := s.hv.compose (Numeric.id.div (.const _))
  hp := (s.hp.compose (Numeric.id.div (.const _))).add
    (shift_numeric _ (Numeric.id.mod (.const _)))
  ht₁ := fun _ _ _ _ hr hx hi hj ↦ digit_internal
    (s.ht₁ (hr.div (.const _)) hx hi hj) (d₁_numeric _ (hr.mod (.const _)))
  ht₂ := fun _ _ _ _ hr hx hi hj ↦ digit_internal
    (s.ht₂ (hr.div (.const _)) hx hi hj) (d₂_numeric _ (hr.mod (.const _)))
  ht₃ := fun _ _ _ _ hr hx hi hj ↦ digit_internal
    (s.ht₃ (hr.div (.const _)) hx hi hj) (d₃_numeric _ (hr.mod (.const _)))
  ht₄ := fun _ _ _ _ hr hx hi hj ↦ digit_internal
    (s.ht₄ (hr.div (.const _)) hx hi hj) (d₄_numeric _ (hr.mod (.const _)))

lemma expandRows_fits {k : V} (hf : s.Fits k) (h : V) : (s.expandRows h).Fits k :=
  fun _ hr ↦ hf _ (div_lt_of_lt_mul hr)

lemma expandRows_bounded (k h : V) : (s.expandRows h).Bounded k 1 := by
  intro r _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x _ i _ j _ <;> exact digit_abs _ _

noncomputable def piece (h : V) (x : Quad V) (r d w : V) : Signed V :=
  let q := s.split r w
  ((digit (s.t₁ r x.x₁ q.x₁ q.x₄) (d₁ (h+1) d) *
    digit (s.t₂ r x.x₂ q.x₁ q.x₃) (d₂ (h+1) d)) *
   (digit (s.t₃ r x.x₃ q.x₂ q.x₃) (d₃ (h+1) d) *
    digit (s.t₄ r x.x₄ q.x₂ q.x₄) (d₄ (h+1) d)))

lemma piece_integral (h : V) (x : Quad V) (r : V) : Integral₂ (s.piece h x r) := by
  have hd := Numeric.id.fst (V := V)
  have hw := Numeric.id.snd (V := V)
  have hu := Numeric.const (Exp.exp (s.u r))
  have hv := Numeric.const (Exp.exp (s.v r))
  have hi := (hw.div (hv.mul hv)).div hu
  have hj := (hw.div (hv.mul hv)).mod hu
  have ha := (hw.mod (hv.mul hv)).div hv
  have hb := (hw.mod (hv.mul hv)).mod hv
  exact ((digit_internal (s.ht₁ (.const r) (.const x.x₁) hi hb) (d₁_numeric _ hd)).mul
    (digit_internal (s.ht₂ (.const r) (.const x.x₂) hi ha) (d₂_numeric _ hd))).mul
    ((digit_internal (s.ht₃ (.const r) (.const x.x₃) hj ha) (d₃_numeric _ hd)).mul
    (digit_internal (s.ht₄ (.const r) (.const x.x₄) hj hb) (d₄_numeric _ hd)))

noncomputable def weighted (h : V) (x : Quad V) (r d w : V) : Signed V :=
  scale (s.p r + shift (h+1) d) * s.piece h x r d w

lemma weighted_integral (h : V) (x : Quad V) (r : V) : Integral₂ (s.weighted h x r) :=
  (scale_internal ((Numeric.const (s.p r)).add (shift_numeric (h+1) Numeric.id.fst))).mul
    (s.piece_integral h x r)

lemma expanded_term (h : V) (x : Quad V) (r : V) {d : V} (hd : d < (h+1)^4) :
    scale ((s.expandRows h).p (r*(h+1)^4+d)) *
      (s.expandRows h).contract x (r*(h+1)^4+d) =
    zsum (s.wires r) (s.weighted h x r d) := by
  unfold weighted
  rw [mul_zsum ((s.piece_integral h x r).left d)]
  unfold contract entry piece split
  simp only [wires, expandRows,
    Arithmetic.div_mul_add r _ hd, mod_mul_add_of_lt r _ hd]

variable {s : Trial V} {k h : V} {x : Quad V} {r : V}

lemma collapse_digits (ht : s.Bounded k (scale h)) (hx : Inside k x) (hr : r < s.n)
    {w : V} (hw : w < s.wires r) :
    zsum ((h+1)^4) (fun d ↦ s.weighted h x r d w) = scale (s.p r) * s.entry x r w := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht r hr
  obtain ⟨hi,hj,ha,hb⟩ := s.split_inside hw
  obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := hx
  have he : zsum ((h+1)^4) (fun d ↦ scale (shift (h+1) d) * s.piece h x r d w) =
      s.entry x r w :=
    expand_four (h₁ _ hx₁ _ hi _ hb) (h₂ _ hx₂ _ hi _ ha)
      (h₃ _ hx₃ _ hj _ ha) (h₄ _ hx₄ _ hj _ hb)
  have hg := (scale_internal (shift_numeric (h+1) .id)).mul ((s.piece_integral h x r).right w)
  unfold weighted
  simp_rw [scale_add (s.p r), mul_assoc, mul_zsum hg, he]

lemma collapse_row (ht : s.Bounded k (scale h)) (hx : Inside k x) (hr : r < s.n) :
    zsum ((h+1)^4) (fun d ↦ scale ((s.expandRows h).p (r*(h+1)^4+d)) *
       (s.expandRows h).contract x (r*(h+1)^4+d)) = scale (s.p r) * s.contract x r := by
  have hh := s.weighted_integral h x r
  have he := ((s.expandRows h).terms_integral x).compose
    ((Numeric.const (r*(h+1)^4)).add .id)
  rw [zsum_congr he (hh.zsum_family (.const (s.wires r))) (fun _ hd ↦ s.expanded_term h x r hd)]
  rw [zsum_comm hh]
  rw [zsum_congr (hh.flip.zsum_family (.const ((h+1)^4)))
    ((Integral.const (scale (s.p r))).mul (s.entry_row x r)) (fun _ hw ↦ collapse_digits ht hx hr hw)]
  exact mul_zsum (s.entry_row x r) _ _

/-- A simultaneous expansion for all four exposed coordinates.
No choice made in constructing `expandRows` depends on the input. -/
theorem expandRows_value (ht : s.Bounded k (scale h)) (hx : Inside k x) :
    (s.expandRows h).value x = s.value x := by
  have he := (s.expandRows h).terms_integral x
  have hh : Integral₂ (fun r d ↦ scale ((s.expandRows h).p (r*(h+1)^4+d)) *
       (s.expandRows h).contract x (r*(h+1)^4+d)) :=
    he.compose ((Numeric.id.fst.mul (.const ((h+1)^4))).add Numeric.id.snd)
  unfold value
  rw [show (s.expandRows h).n = s.n*(h+1)^4 from rfl, zsum_blocks he]
  exact zsum_congr (hh.zsum_family (.const _)) (s.terms_integral x)
    (fun _ hr ↦ collapse_row ht hx hr)

theorem expandRows_close {L P : V} (ht : s.Bounded k (scale h)) (hc : s.Close k L P) :
    (s.expandRows h).Close k L P := by
  intro x hx
  rw [expandRows_value ht hx]
  exact hc x hx

end Trial
end FLTPA.Crossing
