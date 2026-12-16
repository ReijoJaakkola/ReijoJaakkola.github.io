module

public import FLTPA.Crossing.Plan

/-!
# Flattening the pruned expansion

Each path has one slot per level, padded to the full branching bound.
A slot representing an absent branch has coefficient zero. The terminal
node, cumulative exponent and survival bit do not use the valuation.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Window

structure PathEnd (V : Type*) where
  node : V
  power : V
  live : V

namespace Plan

variable (s : Plan V)

noncomputable def slots (q : V) (h : ℕ) : V := Exp.exp ((h:V)*q)

@[simp] lemma slots_zero (q : V) : slots q 0 = 1 := by simp [slots]

lemma slots_succ (q : V) (h : ℕ) : slots q (h+1) = Exp.exp q * slots q h := by
  unfold slots
  rw [Nat.cast_succ, add_mul, one_mul, add_comm, exp_add]

/-- At each step split off the most significant digit. -/
noncomputable def route (d R q : V) : ℕ → V → V → V → PathEnd V
  | 0, r, t, _ => ⟨r,t,keep d R t⟩
  | h+1, r, t, u =>
      let j := u / slots q h
      let z := route d R q h (s.child r j) (t-d+s.power r j) (u % slots q h)
      ⟨z.node,z.power,keep d R t * flag (j+1) (s.count r) * z.live⟩

lemma route_numeric (d R q : V) (h : ℕ) {r t u : V → V}
    (hr : Numeric r) (ht : Numeric t) (hu : Numeric u) :
    Numeric (fun i ↦ (s.route d R q h (r i) (t i) (u i)).node) ∧
    Numeric (fun i ↦ (s.route d R q h (r i) (t i) (u i)).power) ∧
    Numeric (fun i ↦ (s.route d R q h (r i) (t i) (u i)).live) := by
  induction h generalizing r t u with
  | zero =>
    simp only [route]
    exact ⟨hr,ht,keep_numeric d R ht⟩
  | succ h ih =>
    have hj := hu.div (.const (slots q h))
    obtain ⟨ha,hb,hc⟩ := ih (s.child_def.apply hr hj)
      ((ht.sub (.const d)).add (s.power_def.apply hr hj)) (hu.mod (.const (slots q h)))
    simp only [route]
    exact ⟨ha,hb, ((keep_numeric d R ht).mul
      (flag_numeric (hj.add (.const 1)) (s.count_def.compose hr))).mul hc⟩

lemma route_cases (d R q : V) (h : ℕ) (r t u : V) :
    let z := s.route d R q h r t u
    z.live = 0 ∨ z.live = 1 ∧ d ≤ z.power ∧ z.power < d+R := by
  induction h generalizing r t u with
  | zero =>
    simp only [route]
    rcases keep_cases d R t with h|h
    · exact .inl h
    · exact .inr ⟨h,Pruning.kept h⟩
  | succ h ih =>
    rw [route]
    let j := u / slots q h
    have hh := ih (s.child r j) (t-d+s.power r j) (u % slots q h)
    rcases keep_cases d R t with he|he
    · simp [he]
    rcases le_or_gt (j+1) (s.count r) with hn|hn
    · simpa only [j, he, flag_on hn, one_mul] using hh
    · simp [j] at hn
      simp [flag_off hn]

noncomputable def contribution (f : V → Signed V) (d R q : V) (h : ℕ) (r t u : V) :
    Signed V :=
  let z := s.route d R q h r t u
  inc z.live * (scale z.power * f z.node)

variable {f : V → Signed V}

lemma contribution_integral (hf : Integral f) (d R q : V) (h : ℕ) {r t u : V → V}
    (hr : Numeric r) (ht : Numeric t) (hu : Numeric u) :
    Integral (fun i ↦ s.contribution f d R q h (r i) (t i) (u i)) := by
  obtain ⟨ha,hb,hc⟩ := s.route_numeric d R q h hr ht hu
  exact (Integral.embed hc).mul ((scale_internal hb).mul (hf.compose ha))

lemma zsum_truncate (hf : Integral f) {n m : V} (hn : n ≤ m)
    (h : ∀ i < m, n ≤ i → f i = 0) : zsum m f = zsum n f := by
  obtain ⟨b,rfl⟩ := exists_add_of_le hn
  rw [zsum_append hf]
  have hg := hf.compose ((Numeric.const n).add .id)
  rw [zsum_congr hg (.const 0) (n := b) (fun i hi ↦ h (n+i) (by gcongr) (by simp))]
  simp [zsum_const]

lemma contribution_step (f : V → Signed V) (d R q : V) (h : ℕ) (r t j u : V)
    (hu : u < slots q h) :
    s.contribution f d R q (h+1) r t (j * slots q h + u) =
    inc (keep d R t) * (inc (flag (j+1) (s.count r)) *
      s.contribution f d R q h (s.child r j) (t-d+s.power r j) u) := by
  simp only [contribution, route, Arithmetic.div_mul_add _ _ hu, mod_mul_add_of_lt _ _ hu,
    map_mul, mul_assoc]

lemma block_value (hf : Integral f) (d R q : V) (h : ℕ) (r t j : V) :
    zsum (slots q h) (fun u ↦ s.contribution f d R q (h+1) r t (j*slots q h+u)) =
      inc (keep d R t) * (inc (flag (j+1) (s.count r)) *
        zsum (slots q h) (s.contribution f d R q h (s.child r j) (t-d+s.power r j))) := by
  have ha := s.contribution_integral hf d R q (h+1) (.const r) (.const t)
    ((Numeric.const (j*slots q h)).add .id)
  have hb := s.contribution_integral hf d R q h (.const (s.child r j))
    (.const (t-d+s.power r j)) .id
  have hc := (Integral.const (inc (flag (j+1) (s.count r)))).mul hb
  rw [← mul_zsum hb, ← mul_zsum hc]
  exact zsum_congr ha ((Integral.const _).mul hc)
    (fun u hu ↦ s.contribution_step f d R q h r t j u hu)

variable {s : Plan V} {d T H M P q r : V}

theorem flatten (hf : Integral f) {h : ℕ} (hv : s.Valid f d T H M q h r) (t : V) :
    zsum (slots q h) (s.contribution f d (T+H+M) q h r t) =
      s.run f d (T+H+M) h r t := by
  induction h generalizing r t with
  | zero =>
    rw [slots_zero]
    have he := s.contribution_integral hf d (T+H+M) q 0 (.const r) (.const t) .id
    rw [show (1:V) = 0+1 by simp, zsum_succ he, zsum_zero, zero_add]
    rfl
  | succ h ih =>
    rw [Valid] at hv
    obtain ⟨_,hn,_,hv⟩ := hv
    let R := T+H+M
    have hu := s.contribution_integral hf d R q (h+1) (.const r) (.const t) .id
    have hh : Integral₂ (fun j u ↦ s.contribution f d R q (h+1) r t (j*slots q h+u)) :=
      hu.compose ((Numeric.id.fst.mul (.const (slots q h))).add Numeric.id.snd)
    have hg := hh.zsum_family (.const (slots q h))
    rw [slots_succ, zsum_blocks hu, run, zsum_truncate hg hn]
    · have ha := s.row_integral hf d R r t h
      rw [← mul_zsum ha]
      apply zsum_congr hg ((Integral.const _).mul ha)
      intro j hj
      rw [s.block_value hf, flag_on (succ_le_iff_lt.mpr hj), map_one, one_mul, ih (hv j hj)]
    · intro j _ hj
      rw [s.block_value hf, flag_off (lt_succ_iff_le.mpr hj), map_zero, zero_mul, mul_zero]

/-- The same list of slots works for any valuation satisfying the
one-step hypotheses. In particular it works for all boundary inputs. -/
theorem flat_error (hf : Integral f) {h : ℕ} (hv : s.Valid f d T H M q h r)
    (hp : P + (h:V)*(q+1) ≤ T) :
    Near (d+T+H) M P
      (scale (d+T+H) * f r - zsum (slots q h)
        (s.contribution f d (T+H+M) q h r (d+T+H))) := by
  rw [flatten hf hv]
  exact valid_run hf hv hp _

end Plan
end FLTPA.Crossing
