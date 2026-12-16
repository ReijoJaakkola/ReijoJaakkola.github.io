module

public import FLTPA.Crossing.Paths
public import FLTPA.Crossing.Restore
public import FLTPA.Crossing.Counts

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Plan

variable (s : Plan V)

/-- The algebraic output required from the terminal decoder. At each
surviving slot its integer value splits into `m` weighted terms. These
are the digits of the terminal table in the intended application. -/
def Decoded (f : V → Signed V) (g : V → V → Signed V) (d R q m B : V)
    (h : ℕ) (r t : V) : Prop :=
  ∀ i < slots q h, let z := s.route d R q h r t i
    z.live = 1 →
    (∀ j < m, |g z.node j| ≤ scale B) ∧
    f z.node = zsum m (fun j ↦ scale j * g z.node j)

noncomputable def slotPower (d R q m : V) (h : ℕ) (r t u : V) : V :=
  (s.route d R q h r t (u/m)).power + u%m

noncomputable def slotEntry (g : V → V → Signed V) (d R q m : V) (h : ℕ)
    (r t u : V) : Signed V :=
  let z := s.route d R q h r t (u/m)
  inc z.live * g z.node (u%m)

lemma slotPower_numeric (d R q m : V) (h : ℕ) (r t : V) :
    Numeric (s.slotPower d R q m h r t) :=
  (s.route_numeric d R q h (.const r) (.const t) (Numeric.id.div (.const m))).2.1.add
    (Numeric.id.mod (.const m))

variable {g : V → V → Signed V} {f : V → Signed V}

lemma slotEntry_integral (hg : Integral₂ g) (d R q m : V) (h : ℕ) (r t : V) :
    Integral (s.slotEntry g d R q m h r t) := by
  obtain ⟨ha,_,hc⟩ :=
    s.route_numeric d R q h (.const r) (.const t) (Numeric.id.div (.const m))
  exact (Integral.embed hc).mul (hg.apply ha (Numeric.id.mod (.const m)))

variable {s : Plan V} {d R q m B r t : V} {h : ℕ}

lemma Decoded.bound (hd : s.Decoded f g d R q m B h r t) {u : V} (hu : u < slots q h * m) :
    |s.slotEntry g d R q m h r t u| ≤ scale B := by
  have hm : 0 < m := by
    by_contra! h'
    have hm' : m = 0 := le_antisymm h' (by simp)
    simp [hm'] at hu
  rcases s.route_cases d R q h r t (u/m) with he|⟨he,_⟩
  · simp [slotEntry,he,(scale_pos _).le]
  · have hh := (hd _ (div_lt_of_lt_mul hu) he).1 _ (mod_lt u hm)
    simpa only [slotEntry, he, map_one, one_mul] using hh

lemma Decoded.value (hf : Integral f) (hg : Integral₂ g)
    (hd : s.Decoded f g d R q m B h r t) :
    zsum (slots q h * m) (fun u ↦ scale (s.slotPower d R q m h r t u) *
      s.slotEntry g d R q m h r t u) =
    zsum (slots q h) (s.contribution f d R q h r t) := by
  let z := s.route d R q h r t
  let part := fun i j ↦ scale ((z i).power + j) * (inc (z i).live * g (z i).node j)
  have he : Integral₂ part := by
    obtain ⟨ha,hb,hc⟩ := s.route_numeric d R q h (.const r) (.const t) Numeric.id.fst
    exact (scale_internal (hb.add Numeric.id.snd)).mul
      ((Integral.embed hc).mul (hg.apply ha Numeric.id.snd))
  change zsum (slots q h * m) (fun u ↦ part (u/m) (u%m)) = _
  rw [zsum_flatten he]
  apply zsum_congr (he.zsum_family (.const m)) (s.contribution_integral hf d R q h
    (.const r) (.const t) .id)
  intro i hi
  have hh : zsum m (part i) = inc (z i).live * (scale (z i).power *
      zsum m (fun j ↦ scale j * g (z i).node j)) := by
    have H := (scale_internal (Numeric.id (V := V))).mul (hg.left (z i).node)
    rw [← mul_zsum H, ← mul_zsum ((Integral.const _).mul H)]
    apply congrArg (zsum m)
    funext j
    unfold part
    rw [scale_add]
    ring
  rw [hh]
  change _ = inc (z i).live * (scale (z i).power * f (z i).node)
  rcases s.route_cases d R q h r t i with h₀|⟨h₁,_⟩
  · have hz : (z i).live = 0 := h₀
    simp [hz]
  · have hx : f (z i).node = _ := (hd i hi h₁).2
    rw [← hx]

end Plan
end FLTPA.Crossing
