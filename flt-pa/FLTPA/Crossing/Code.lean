module

public import FLTPA.Crossing.Trial

/-!
# A single arithmetic code for a crossing witness

The functional presentation of the test does not quantify over external
subsets. It suffices to code the finite rectangles that can be inspected
at the given width. Entries beyond the rectangles have no effect.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Code

noncomputable def read (a : V) : Local V := fun r x i j ↦
  let z := znth a ⟪r,⟪x,⟪i,j⟫⟫⟫
  inc (π₁ z) - inc (π₂ z)

lemma regular (a : V) : Regular (read a) := by
  intro r x i j hr hx hi hj
  have hh := (Numeric.const a).get (hr.pair (hx.pair (hi.pair hj)))
  exact .of_diff hh.fst hh.snd (fun _ ↦ rfl)

/-- Four metadata fields and the four local tables. -/
noncomputable def unpack (n u v p a b c d : V) : Trial V where
  n := n
  u := znth u
  v := znth v
  p := znth p
  t₁ := read a
  t₂ := read b
  t₃ := read c
  t₄ := read d
  hu := (Numeric.const _).get .id
  hv := (Numeric.const _).get .id
  hp := (Numeric.const _).get .id
  ht₁ := regular _
  ht₂ := regular _
  ht₃ := regular _
  ht₄ := regular _

noncomputable def decode (c : V) : Trial V :=
  unpack (π₁ (π₁ (π₁ c))) (π₂ (π₁ (π₁ c))) (π₁ (π₂ (π₁ c))) (π₂ (π₂ (π₁ c)))
    (π₁ (π₁ (π₂ c))) (π₂ (π₁ (π₂ c))) (π₁ (π₂ (π₂ c))) (π₂ (π₂ (π₂ c)))

noncomputable def pack (n u v p a b c d : V) : V :=
  ⟪⟪⟪n,u⟫,⟪v,p⟫⟫,⟪⟪a,b⟫,⟪c,d⟫⟫⟫

@[simp] lemma decode_pack (n u v p a b c d : V) :
    decode (pack n u v p a b c d) = unpack n u v p a b c d := by
  simp [decode, pack]

noncomputable def flatten (t : Local V) (w : V) : Signed V :=
  t (π₁ w) (π₁ (π₂ w)) (π₁ (π₂ (π₂ w))) (π₂ (π₂ (π₂ w)))

noncomputable def encode (t : Local V) (n B : V) : V :=
  table (⟪n,⟪B,⟪B,B⟫⟫⟫ + 1) (fun w ↦ ⟪pos (flatten t w), pos (-flatten t w)⟫)

lemma read_encode {t : Local V} (ht : Regular t) {n B r x i j : V}
    (hr : r < n) (hx : x < B) (hi : i < B) (hj : j < B) :
    read (encode t n B) r x i j = t r x i j := by
  have hh : Integral (flatten t) := ht Numeric.id.fst Numeric.id.snd.fst
    Numeric.id.snd.snd.fst Numeric.id.snd.snd.snd
  have hw : ⟪r,⟪x,⟪i,j⟫⟫⟫ < ⟪n,⟪B,⟪B,B⟫⟫⟫ + 1 :=
    lt_succ_iff_le.mpr (pair_le_pair hr.le (pair_le_pair hx.le (pair_le_pair hi.le hj.le)))
  unfold read encode
  rw [table_spec (hh.plus.pair hh.minus) _ _ hw]
  simp only [flatten, pi₁_pair, pi₂_pair, parts]

end Code

namespace Trial

def SameTable (s : Trial V) (k : V) (a b : Local V) : Prop :=
  ∀ r < s.n, ∀ x < Exp.exp k, ∀ i < Exp.exp (s.u r), ∀ j < Exp.exp (s.v r),
    a r x i j = b r x i j

structure Copy (s t : Trial V) (k : V) : Prop where
  length : t.n = s.n
  u : ∀ r < s.n, t.u r = s.u r
  v : ∀ r < s.n, t.v r = s.v r
  p : ∀ r < s.n, t.p r = s.p r
  t₁ : s.SameTable k s.t₁ t.t₁
  t₂ : s.SameTable k s.t₂ t.t₂
  t₃ : s.SameTable k s.t₃ t.t₃
  t₄ : s.SameTable k s.t₄ t.t₄

variable {s t : Trial V} {k : V}

lemma exists_code (hf : s.Fits k) : ∃ c : V, Copy s (Code.decode c) k := by
  let B := Exp.exp k
  have hh (a : Local V) (ha : Regular a) :
      s.SameTable k a (Code.read (Code.encode a s.n B)) := by
    intro r hr x hx i hi j hj
    have hu : s.u r ≤ k := le_trans (by simp) (hf r hr)
    have hv : s.v r ≤ k := le_trans (by simp) (hf r hr)
    exact (Code.read_encode ha hr hx (hi.trans_le (exp_monotone_le.mpr hu))
      (hj.trans_le (exp_monotone_le.mpr hv))).symm
  refine ⟨Code.pack s.n (table s.n s.u) (table s.n s.v) (table s.n s.p)
    (Code.encode s.t₁ s.n B) (Code.encode s.t₂ s.n B)
    (Code.encode s.t₃ s.n B) (Code.encode s.t₄ s.n B), ?_⟩
  rw [Code.decode_pack]
  exact ⟨rfl, table_spec s.hu _, table_spec s.hv _, table_spec s.hp _,
    hh _ s.ht₁, hh _ s.ht₂, hh _ s.ht₃, hh _ s.ht₄⟩

namespace Copy

lemma fits (h : Copy s t k) (hf : s.Fits k) : t.Fits k := by
  intro r hr
  rw [h.length] at hr
  rw [h.u r hr, h.v r hr]
  exact hf r hr

lemma bounded (h : Copy s t k) {B : Signed V} (ht : s.Bounded k B) : t.Bounded k B := by
  intro r hr
  rw [h.length] at hr
  rw [h.u r hr, h.v r hr]
  have aux {a b : Local V} (he : s.SameTable k a b) (ha : BoundedAt a r k (s.u r) (s.v r) B) :
      BoundedAt b r k (s.u r) (s.v r) B := by
    intro x hx i hi j hj
    rw [← he r hr x hx i hi j hj]
    exact ha x hx i hi j hj
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht r hr
  exact ⟨aux h.t₁ h₁, aux h.t₂ h₂, aux h.t₃ h₃, aux h.t₄ h₄⟩

lemma contract_eq (h : Copy s t k) {x : Quad V} (hx : Inside k x) {r : V} (hr : r < s.n) :
    t.contract x r = s.contract x r := by
  have he : t.wires r = s.wires r := by rw [wires_eq, wires_eq, h.u r hr, h.v r hr]
  unfold contract
  rw [he]
  apply zsum_congr (t.entry_row _ _) (s.entry_row _ _)
  intro w hw
  have hs : t.split r w = s.split r w := by simp only [split, h.u r hr, h.v r hr]
  obtain ⟨hi,hj,ha,hb⟩ := s.split_inside hw
  obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := hx
  simp only [entry, hs, h.t₁ _ hr _ hx₁ _ hi _ hb, h.t₂ _ hr _ hx₂ _ hi _ ha,
    h.t₃ _ hr _ hx₃ _ hj _ ha, h.t₄ _ hr _ hx₄ _ hj _ hb]

lemma value_eq (h : Copy s t k) {x : Quad V} (hx : Inside k x) :
    t.value x = s.value x := by
  unfold value
  rw [h.length]
  apply zsum_congr (t.terms_integral x) (s.terms_integral x)
  intro r hr
  rw [h.p r hr, h.contract_eq hx hr]

lemma close (h : Copy s t k) {L P : V} (hc : s.Close k L P) : t.Close k L P := by
  intro x hx
  rw [h.value_eq hx]
  exact hc x hx

end Copy
end Trial

/-- A common arithmetic test with an exclusive upper limit on row powers. -/
def Passes (k D L P b w : V) (s : Trial V) : Prop :=
  s.n ≤ Exp.exp (k/D) ∧ s.Fits k ∧ s.Bounded k (scale b) ∧
  (∀ r < s.n, s.p r < w) ∧ s.Close k L P

def Coded (k D L P b w : V) : Prop := ∃ c : V, Passes k D L P b w (Code.decode c)

theorem coded_iff {k D L P b w : V} :
    Coded k D L P b w ↔ ∃ s : Trial V, Passes k D L P b w s := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨_,hc⟩
  · rintro ⟨s,hn,hf,ht,he,hc⟩
    obtain ⟨c,h⟩ := Trial.exists_code hf
    refine ⟨c, h.length.trans_le hn, h.fits hf, h.bounded ht, ?_, h.close hc⟩
    intro r hr
    rw [h.length] at hr
    rw [h.p r hr]
    exact he r hr

theorem F_iff_coded {A D k : V} :
    F A D k ↔ Coded k D ((A+4)*k) (A*k) 0 ((A+4)*k + A*k) := by
  simp only [coded_iff, F, Passes, scale_zero]

theorem G_iff_coded {A D C k : V} :
    G A D C k ↔ Coded k D (C*k) (A*k) (C*k) (C*k + C*k + 1) := by
  simp only [coded_iff, G, Passes, lt_succ_iff_le]

end FLTPA.Crossing
