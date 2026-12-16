module

public import FLTPA.Crossing.Precision
public import FLTPA.Crossing.Trial
public import FLTPA.Crossing.Window

/-!
# Uncrossing one pair of equalities

Fix the boundary input. Each assignment of the old states contributes a
sign or zero and four exposed labels. The same trial is used for every
assignment. The child of a row is computed by summing that row's four-table
contraction over the old states.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma zsum_sub {f g : V → Signed V} (hf : Integral f) (hg : Integral g) (n : V) :
    zsum n (fun i ↦ f i - g i) = zsum n f - zsum n g := by
  have hh : ∀ i, -g i = -1 * g i := by simp
  simp_rw [sub_eq_add_neg, hh]
  rw [zsum_add hf ((Integral.const (-1)).mul hg), mul_zsum hg, neg_one_mul]

structure Labels (x : V → Quad V) : Prop where
  a : Numeric (fun i ↦ (x i).x₁)
  b : Numeric (fun i ↦ (x i).x₂)
  c : Numeric (fun i ↦ (x i).x₃)
  d : Numeric (fun i ↦ (x i).x₄)

variable {x : V → Quad V}

lemma Labels.compose (hx : Labels x) {p : V → V} (hp : Numeric p) :
    Labels (fun i ↦ x (p i)) :=
  ⟨hx.a.compose hp,hx.b.compose hp,hx.c.compose hp,hx.d.compose hp⟩

lemma Labels.target (hx : Labels x) : Integral (fun i ↦ Crossing.target (x i)) := by
  have H := ((Window.flag_numeric hx.a hx.c).mul (Window.flag_numeric hx.c hx.a)).mul
    ((Window.flag_numeric hx.b hx.d).mul (Window.flag_numeric hx.d hx.b))
  have he (a b : V) : Window.flag a b * Window.flag b a =
      if a = b then (1:V) else 0 := by
    rcases lt_trichotomy a b with h|h|h
    · simp [Window.flag_off h, h.ne]
    · subst b; simp [Window.flag_on]
    · simp [Window.flag_off h,h.ne']
  convert Integral.embed H using 1
  funext i
  unfold Crossing.target
  simp only [he]
  split_ifs <;> simp_all

lemma Trial.entry_family (s : Trial V) (hx : Labels x) {r w : V → V}
    (hr : Numeric r) (hw : Numeric w) :
    Integral (fun i ↦ s.entry (x i) (r i) (w i)) := by
  have hu := (s.hu.compose hr).exp
  have hv := (s.hv.compose hr).exp
  have hv' := hv.mul hv
  have hi := (hw.div hv').div hu
  have hj := (hw.div hv').mod hu
  have ha := (hw.mod hv').div hv
  have hb := (hw.mod hv').mod hv
  exact ((s.ht₁ hr hx.a hi hb).mul (s.ht₂ hr hx.b hi ha)).mul
    ((s.ht₃ hr hx.c hj ha).mul (s.ht₄ hr hx.d hj hb))

lemma Trial.contract_family (s : Trial V) (hx : Labels x) {r : V → V} (hr : Numeric r) :
    Integral (fun i ↦ s.contract (x i) (r i)) := by
  have hh : Integral₂ (fun i w ↦ s.entry (x i) (r i) w) :=
    s.entry_family (hx.compose Numeric.id.fst) (hr.compose Numeric.id.fst) Numeric.id.snd
  have hu := (s.hu.compose hr).exp
  have hv := (s.hv.compose hr).exp
  exact hh.zsum_family ((hu.mul hu).mul (hv.mul hv))

namespace Trial

variable (s : Trial V) {f : V → Signed V}

noncomputable def child (x : V → Quad V) (f : V → Signed V) (N r : V) : Signed V :=
  zsum N (fun i ↦ f i * s.contract (x i) r)

noncomputable def combine (g : V → Signed V) : Signed V :=
  zsum s.n (fun r ↦ scale (s.p r) * g r)

lemma child_integral (hx : Labels x) (hf : Integral f) (N : V) :
    Integral (s.child x f N) := by
  have hh : Integral₂ (fun r i ↦ f i * s.contract (x i) r) :=
    (hf.compose Numeric.id.snd).mul
      (s.contract_family (hx.compose Numeric.id.snd) Numeric.id.fst)
  exact hh.zsum_family (.const N)

lemma combined_integral (hx : Labels x) (hf : Integral f) :
    Integral (fun i ↦ f i * s.value (x i)) := by
  have hh : Integral₂ (fun i r ↦ scale (s.p r) * s.contract (x i) r) :=
    (scale_internal (s.hp.compose Numeric.id.snd)).mul
      (s.contract_family (hx.compose Numeric.id.fst) Numeric.id.snd)
  exact hf.mul (hh.zsum_family (.const s.n))

lemma sum_over_states (hx : Labels x) (hf : Integral f) (N : V) :
    zsum N (fun i ↦ f i * s.value (x i)) = s.combine (s.child x f N) := by
  have hh : Integral₂ (fun i r ↦ f i * (scale (s.p r) * s.contract (x i) r)) :=
    (hf.compose Numeric.id.fst).mul
      ((scale_internal (s.hp.compose Numeric.id.snd)).mul
        (s.contract_family (hx.compose Numeric.id.fst) Numeric.id.snd))
  unfold value combine child
  simp_rw [← mul_zsum (s.terms_integral _)]
  rw [zsum_comm hh]
  apply congrArg (zsum _)
  funext r
  rw [← mul_zsum (hf.mul (s.contract_family hx (.const r)))]
  apply congrArg (zsum _)
  funext i
  ring

variable {s : Trial V} {N k L M P H : V}

/-- One substitution for a fixed boundary. `H` bounds the bit length
of the number of old assignments. -/
theorem uncross (hc : s.Close k L M) (hx : Labels x) (hf : Integral f)
    (hi : ∀ i < N, Inside k (x i)) (ht : ∀ i < N, |f i| ≤ 1)
    (hn : N ≤ Exp.exp H) (hp : P + H ≤ M) :
    Near L M P (scale L * zsum N (fun i ↦ f i * target (x i)) -
      s.combine (s.child x f N)) := by
  have ha := (Integral.const (scale L)).mul (hf.mul hx.target)
  have hb := s.combined_integral hx hf
  rw [← s.sum_over_states hx hf, ← mul_zsum (hf.mul hx.target), ← zsum_sub ha hb]
  apply Near.sum (ha.sub hb) hn
  intro i hii
  have hh : Near L M M (scale L * target (x i) - s.value (x i)) := hc _ (hi _ hii)
  rw [show scale L * (f i * target (x i)) - f i * s.value (x i) =
      f i * (scale L * target (x i) - s.value (x i)) by ring]
  exact (hh.sign (ht _ hii)).weaken (le_refl _) hp

end Trial
end FLTPA.Crossing
