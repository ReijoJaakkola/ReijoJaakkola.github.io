module

public import FLTPA.Crossing.Blocks

/-!
# A sum of local images of a direct sum

An index `i*m+j` addresses word `j` in the local maps of image `i`.
The same external scalar multiplies all words in that image.
The four maps of a word may be arbitrary, subject only to the common
entry bound. Thus no assumptions about a particular block library are
needed to pass from this representation to the test.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Trial

variable (s : Trial V)

/-- Absorb an integral scalar into the first of the four local maps. -/
noncomputable def weight {c : V → Signed V} (hc : Integral c) : Trial V where
  n := s.n
  u := s.u
  v := s.v
  p := s.p
  t₁ r x i j := c r * s.t₁ r x i j
  t₂ := s.t₂
  t₃ := s.t₃
  t₄ := s.t₄
  hu := s.hu
  hv := s.hv
  hp := s.hp
  ht₁ := fun _ _ _ _ hr hx hi hj ↦ (hc.compose hr).mul (s.ht₁ hr hx hi hj)
  ht₂ := s.ht₂
  ht₃ := s.ht₃
  ht₄ := s.ht₄

lemma weight_contract {c : V → Signed V} (hc : Integral c) (x : Quad V) (r : V) :
    (s.weight hc).contract x r = c r * s.contract x r := by
  unfold contract
  rw [← mul_zsum (s.entry_row x r)]
  change zsum (s.wires r) _ = zsum (s.wires r) _
  apply congrArg (zsum _)
  funext j
  simp only [entry, split, weight, mul_assoc]

lemma weight_bound {c : V → Signed V} (hc : Integral c) {k a b : V}
    (ht : s.Bounded k (scale a)) (hm : ∀ r < s.n, |c r| ≤ scale b) :
    (s.weight hc).Bounded k (scale (b+a)) := by
  intro r hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht r hr
  have hh : scale a ≤ scale (b+a) := scale_mono (by simp)
  refine ⟨?_,h₂.mono hh,h₃.mono hh,h₄.mono hh⟩
  intro x hx i hi j hj
  change |c r * s.t₁ r x i j| ≤ _
  rw [abs_mul, scale_add]
  exact mul_le_mul (hm _ hr) (h₁ _ hx _ hi _ hj) (abs_nonneg _) (scale_pos _).le

noncomputable def wordValue (q m : V) (c : V → Signed V) (x : Quad V) : Signed V :=
  zsum q fun i ↦ c i * zsum m (fun j ↦
    scale (s.p (i*m+j)) * s.contract x (i*m+j))

lemma word_integral (x : Quad V) (m : V) :
    Integral₂ (fun i j ↦ scale (s.p (i*m+j)) * s.contract x (i*m+j)) :=
  (s.terms_integral x).compose ((Numeric.id.fst.mul (.const m)).add Numeric.id.snd)

lemma weight_value {c : V → Signed V} {q m : V} (hc : Integral c) (hn : s.n = q*m)
    (x : Quad V) :
    (s.weight (hc.compose (Numeric.id.div (.const m)))).value x = s.wordValue q m c x := by
  have hd := hc.compose (Numeric.id.div (.const m))
  let t := s.weight hd
  have he := t.terms_integral x
  have hh := t.word_integral x m
  have hs := s.word_integral x m
  unfold value wordValue
  rw [show t.n = q*m from hn, zsum_blocks he]
  apply zsum_congr (hh.zsum_family (.const m)) (hc.mul (hs.zsum_family (.const m)))
  intro i _
  rw [← mul_zsum (hs.left i)]
  apply zsum_congr (hh.left i) ((Integral.const _).mul (hs.left i))
  intro j hj
  rw [weight_contract]
  change scale (s.p (i*m+j)) * (c ((i*m+j)/m) * _) = _
  rw [Arithmetic.div_mul_add _ _ hj]
  ring

end Trial

/-- The direct-sum expansion at rate one. `M` bounds one map entry
per position, and `C` controls the dyadic scalar. -/
def DirectTest (a C M b n : V) : Prop :=
  ∃ (q : V) (c : V → Signed V) (s : Trial V),
    q ≤ Exp.exp n ∧ Integral c ∧ (∀ i < q, |c i| ≤ scale (2*C*n)) ∧
    s.n = q * Exp.exp n ∧ s.Fits (b*n) ∧ s.Bounded (b*n) (scale (M*n)) ∧
    ∀ x, Inside (b*n) x → ∃ z : Signed V,
      |scale (C*n) * target x - s.wordValue q (Exp.exp n) c x -
        scale (C*n + a*n) * z| * scale (a*n) ≤ scale (C*n)

theorem DirectTest.to_block {a C M b n : V} (h : DirectTest a C M b n) :
    BlockTest a (2*C+M) b n := by
  obtain ⟨q,c,s,hq,hc,hm,hn,hfit,hb,he⟩ := h
  have hd := hc.compose (Numeric.id.div (.const (Exp.exp n)))
  refine ⟨C*n, s.weight hd, ?_, hfit, ?_, ?_⟩
  · change s.n ≤ _
    rw [hn]
    exact Arithmetic.mul_le_mul_right hq
  · rw [add_mul]
    apply s.weight_bound hd hb
    intro r hr
    rw [hn] at hr
    exact hm _ (div_lt_of_lt_mul hr)
  · intro x hx
    rw [s.weight_value hc hn]
    exact he x hx

/-- Only one choice of accuracy is needed for the noncomparison. -/
theorem BadScales.reject_direct {A D T i j e : V} (hd : 0 < D) (h : BadScales A D T i j)
    (he : 4*D ≤ Exp.exp e) (C M N : V) :
    ∃ m, N < Exp.exp m ∧ ¬DirectTest ((A+1)*Exp.exp e) C M (Exp.exp e) (Exp.exp m) := by
  obtain ⟨m,hm,hh⟩ := h.exact_blocks hd he (2*C+M) N
  exact ⟨m,hm,fun hg ↦ hh hg.to_block⟩

end FLTPA.Crossing
