import Dissertation.SCL.Bounded.Interp
import Dissertation.SCL.Bounded.Count
import Mathlib.Data.Fin.VecNotation

/-!
# Initial segments, successor cuts and finite cuts (manuscript 012, "Reduction to ordinal cuts")

* `segmentTest` discharges `SegmentTest`: the universal initial-segment relativization. The
  segment below `x` is interpreted one-dimensionally with parameter `x` (`segT`), the formula is
  closed universally and relativized by `Tmpl.interp`, and an empty segment is accepted by the
  disjunct `∀y ¬(y < x)`.
* `succCut` discharges `SuccCut`: "`B_{α+1}` is definable by checking `B_α` on every proper
  initial segment (including the empty one)". For `α = 0`, `B_1` is `⊥` on non-empty orders.
* `finiteCuts` discharges `FiniteCuts`: `B_n` by `SuccCut` from `B_0 = ⊥`, and `B_ω` by the
  first-order sentence "there is a greatest element, and every element with a predecessor has an
  immediate predecessor" (`omegaF`). The manuscript uses the abstract reachability test instead;
  any definition of `B_ω` serves.

**Not yet author-audited.**
-/

namespace Dissertation

namespace Bounded

open SCL PF PF.Fml Ordinal

/-! ### The segment below the parameter `0` -/

/-- The segment `{y | y < x}` below the value `x` of the variable `0`: one-dimensional, with the
order and equality of the ambient structure. -/
def segT : Tmpl ordVocab where
  k := 1
  dP as := .lfp 0 [1] (.lit true () ![1, 0]) as
  dN as := .lfp 0 [1] (.lit false () ![1, 0]) as
  eP as := .lfp 0 [1, 2] (.eq true 1 2) as
  eN as := .lfp 0 [1, 2] (.eq false 1 2) as
  lP as := .lfp 0 [1, 2] (.lit true () ![1, 2]) as
  lN as := .lfp 0 [1, 2] (.lit false () ![1, 2]) as

theorem segT_wf : segT.WFT := by
  intro as Γ
  refine ⟨fun h => ⟨⟨by simp, by simp [h, segT], trivial⟩, ⟨by simp, by simp [h, segT], trivial⟩⟩,
    fun h => ⟨⟨by simp, by simp [h, segT], trivial⟩, ⟨by simp, by simp [h, segT], trivial⟩,
      ⟨by simp, by simp [h, segT], trivial⟩, ⟨by simp, by simp [h, segT], trivial⟩⟩⟩

section Seg

variable {A : Type} (r : A → A → Prop)

theorem sat_seg1 (pos : Bool) (a : ℕ) (ρ : ℕ → List A → Prop) (s : ℕ → A) :
    (Fml.lfp 0 [1] (.lit pos () ![1, 0]) [a]).Sat (ordInterp r) ρ s ↔
      (r (s a) (s 0) ↔ pos = true) := by
  show lfpF _ _ _ _ _ _ _ ↔ _
  rw [lfpF_const _ (by simp [frv])]
  simp [Fml.Sat, ordInterp]

theorem sat_seg2 (pos : Bool) (a b : ℕ) (ρ : ℕ → List A → Prop) (s : ℕ → A) :
    (Fml.lfp 0 [1, 2] (.lit pos () ![1, 2]) [a, b]).Sat (ordInterp r) ρ s ↔
      (r (s a) (s b) ↔ pos = true) := by
  show lfpF _ _ _ _ _ _ _ ↔ _
  rw [lfpF_const _ (by simp [frv])]
  simp [Fml.Sat, ordInterp]

theorem sat_segEq (pos : Bool) (a b : ℕ) (ρ : ℕ → List A → Prop) (s : ℕ → A) :
    (Fml.lfp 0 [1, 2] (.eq pos 1 2) [a, b]).Sat (ordInterp r) ρ s ↔ (s a = s b ↔ pos = true) := by
  show lfpF _ _ _ _ _ _ _ ↔ _
  rw [lfpF_const _ (by simp [frv])]
  simp [Fml.Sat]

open Classical in
/-- The projection onto the segment below `x₀`, with a default value `d`. -/
noncomputable def segπ (x₀ : A) (d : {y // r y x₀}) (t : List A) : {y // r y x₀} :=
  if h : r (t.headD x₀) x₀ then ⟨t.headD x₀, h⟩ else d

theorem segπ_single {x₀ : A} (d : {y // r y x₀}) {a : A} (h : r a x₀) : segπ r x₀ d [a] = ⟨a, h⟩ := by
  simp [segπ, h]

theorem segValid (x₀ : A) (d : {y // r y x₀}) (s₀ : ℕ → A) (hx : s₀ 0 = x₀) :
    Tmpl.Valid (ordInterp r) (Subrel r (r · x₀)) segT 1 s₀ (fun t => ∃ a, t = [a] ∧ r a x₀)
      (segπ r x₀ d) where
  pos := Nat.one_pos
  surj b := ⟨[b.1], rfl, ⟨b.1, rfl, b.2⟩, by rw [segπ_single r d b.2]⟩
  dP as ρ s hl hg := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    show (Fml.lfp 0 [1] (.lit true () ![1, 0]) [a] : Fml ordVocab).Sat _ ρ s ↔ _
    rw [sat_seg1, hg 0 Nat.one_pos, hx]
    simp
  dN as ρ s hl hg := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    show (Fml.lfp 0 [1] (.lit false () ![1, 0]) [a] : Fml ordVocab).Sat _ ρ s ↔ _
    rw [sat_seg1, hg 0 Nat.one_pos, hx]
    simp
  eP as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    obtain ⟨a', ha', hra⟩ := hDa
    obtain ⟨b', hb', hrb⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha' hb'
    show (Fml.lfp 0 [1, 2] (.eq true 1 2) [a, b] : Fml ordVocab).Sat _ ρ s ↔ _
    rw [sat_segEq, List.map_singleton, List.map_singleton, ha', hb', segπ_single r d hra,
      segπ_single r d hrb]
    simp
  eN as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    obtain ⟨a', ha', hra⟩ := hDa
    obtain ⟨b', hb', hrb⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha' hb'
    show (Fml.lfp 0 [1, 2] (.eq false 1 2) [a, b] : Fml ordVocab).Sat _ ρ s ↔ _
    rw [sat_segEq, List.map_singleton, List.map_singleton, ha', hb', segπ_single r d hra,
      segπ_single r d hrb]
    simp
  lP as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    obtain ⟨a', ha', hra⟩ := hDa
    obtain ⟨b', hb', hrb⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha' hb'
    show (Fml.lfp 0 [1, 2] (.lit true () ![1, 2]) [a, b] : Fml ordVocab).Sat _ ρ s ↔ _
    rw [sat_seg2, List.map_singleton, List.map_singleton, ha', hb', segπ_single r d hra,
      segπ_single r d hrb]
    simp [Subrel]
  lN as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    obtain ⟨a', ha', hra⟩ := hDa
    obtain ⟨b', hb', hrb⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha' hb'
    show (Fml.lfp 0 [1, 2] (.lit false () ![1, 2]) [a, b] : Fml ordVocab).Sat _ ρ s ↔ _
    rw [sat_seg2, List.map_singleton, List.map_singleton, ha', hb', segπ_single r d hra,
      segπ_single r d hrb]
    simp [Subrel]

end Seg

/-! ### `SegmentTest` -/

/-- `∀x (∀y ¬(y < x) ∨ (∀z̄ φ)^{<x})`. -/
noncomputable def segF (φ : SCL.Formula ordVocab ℕ) : PF.Fml ordVocab :=
  .all 0 (.or (.all 1 (.lit false () ![1, 0])) (segT.interp 1 (closeAll (pfOf φ))))

theorem wf_segF (φ : SCL.Formula ordVocab ℕ) : (segF φ).WF (fun _ => none) :=
  ⟨trivial, segT.wf_interp 1 segT_wf Nat.one_pos _ _ ((wf_closeAll _ _).2 (wf_pfOf φ))⟩

/-- **Relativization to initial segments.** -/
theorem segmentTest : SegmentTest := by
  intro φ
  refine ⟨(segF φ).toSCL, fun A _ r _ s => ?_⟩
  rw [PF.holds_toSCL _ (wf_segF φ) (fun _ _ => False)]
  refine forall_congr' fun x => ?_
  by_cases hne : ∃ y, r y x
  · obtain ⟨y, hy⟩ := hne
    have hv := segValid r x ⟨y, hy⟩ (Function.update s 0 x) (by simp)
    have h := Tmpl.sat_interp_closed hv ((wf_closeAll _ _).2 (wf_pfOf φ)) (fv_closeAll _)
      (fun _ _ => False) (fun _ => ⟨y, hy⟩) (fun _ _ => False) (fun _ _ => rfl)
    rw [sat_closeAll] at h
    show (∀ b, _) ∨ _ ↔ _
    constructor
    · rintro (h1 | h2) s'
      · have := h1 y
        simp [Fml.Sat, ordInterp, hy] at this
      · exact (sat_pfOf φ _ _ s').1 (h.1 h2 s')
    · intro h2
      exact Or.inr (h.2 fun s' => (sat_pfOf φ _ _ s').2 (h2 s'))
  · have hall : ∀ b, ¬ r b x := fun b hb => hne ⟨b, hb⟩
    constructor
    · intro _ s'
      exact absurd ⟨(s' 0).1, (s' 0).2⟩ hne
    · intro _
      left
      intro b
      simp [Fml.Sat, ordInterp, hall b]

/-! ### `SuccCut` -/

/-- The false formula, as an SCL formula. -/
noncomputable def falseF : SCL.Formula ordVocab ℕ := (PF.Fml.ff : PF.Fml ordVocab).toSCL

theorem holds_falseF {A : Type} (r : A → A → Prop) (s : ℕ → A) :
    ¬ Holds (ordInterp r) falseF s := by
  have hwf : (PF.Fml.ff : PF.Fml ordVocab).WF (fun _ => none) := trivial
  rw [falseF, PF.holds_toSCL _ hwf (fun _ _ => False)]
  exact id

theorem cutDef_zero : CutDefSCL 0 :=
  ⟨falseF, fun _ _ r _ s => iff_of_false (holds_falseF r s) fun h => lt_irrefl _ (zero_le.trans_lt h)⟩

theorem cutDef_one : CutDefSCL 1 := by
  refine ⟨falseF, fun A _ r _ s => iff_of_false (holds_falseF r s) fun h => ?_⟩
  exact type_ne_zero_of_nonempty r (Order.lt_one_iff.1 h)

/-- **Successor cuts.** -/
theorem succCut : SuccCut := by
  intro α ⟨φ, hφ⟩
  by_cases hα : α = 0
  · subst hα
    rw [Order.succ_eq_add_one, zero_add]
    exact cutDef_one
  obtain ⟨φ', hφ'⟩ := segmentTest φ
  refine ⟨φ', fun A _ r _ s => ?_⟩
  rw [hφ' A r s, Order.lt_succ_iff]
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have htx : typein r (enum r ⟨α, hlt⟩) = α := typein_enum r hlt
    generalize enum r ⟨α, hlt⟩ = x at htx
    have hα0 : (0 : Ordinal) < α := lt_of_le_of_ne zero_le (Ne.symm hα)
    have h0 : (0 : Ordinal) < type r := hα0.trans hlt
    have hty : typein r (enum r ⟨0, h0⟩) = 0 := typein_enum r h0
    generalize enum r ⟨0, h0⟩ = y at hty
    have hyx : r y x := by
      rw [← typein_lt_typein r, hty, htx]
      exact hα0
    have : Nonempty {z // r z x} := ⟨⟨y, hyx⟩⟩
    have h1 := (hφ _ (Subrel r (r · x)) (fun _ => ⟨y, hyx⟩)).1 (h x _)
    rw [type_subrel, htx] at h1
    exact lt_irrefl α h1
  · intro hle x s'
    have : Nonempty {y // r y x} := ⟨s' 0⟩
    rw [hφ _ (Subrel r (r · x)) s', type_subrel]
    exact (typein_lt_type r x).trans_le hle

/-! ### `FiniteCuts` -/

/-- `B_ω` on non-empty well-orders: a greatest element, and an immediate predecessor for every
element that has a predecessor. -/
def omegaF : PF.Fml ordVocab :=
  .and (.ex 0 (.all 1 (.lit false () ![0, 1])))
    (.all 0 (.or (.all 1 (.lit false () ![1, 0]))
      (.ex 1 (.and (.lit true () ![1, 0])
        (.all 2 (.or (.lit false () ![1, 2]) (.lit false () ![2, 0])))))))

theorem sat_omegaF {A : Type} (r : A → A → Prop) (ρ : ℕ → List A → Prop) (s : ℕ → A) :
    omegaF.Sat (ordInterp r) ρ s ↔ (∃ m, ∀ b, ¬ r m b) ∧
      ∀ a, (∀ b, ¬ r b a) ∨ ∃ b, r b a ∧ ∀ c, ¬ r b c ∨ ¬ r c a := by
  simp [omegaF, Fml.Sat, ordInterp]

theorem omega_iff {A : Type} [Nonempty A] (r : A → A → Prop) [IsWellOrder A r] :
    ((∃ m, ∀ b, ¬ r m b) ∧ ∀ a, (∀ b, ¬ r b a) ∨ ∃ b, r b a ∧ ∀ c, ¬ r b c ∨ ¬ r c a) ↔
      type r < ω := by
  constructor
  · rintro ⟨⟨m, hm⟩, hp⟩
    by_contra hge
    rw [not_lt] at hge
    rcases hge.lt_or_eq with hlt | heq
    · have hte : typein r (enum r ⟨ω, hlt⟩) = ω := typein_enum r hlt
      generalize enum r ⟨ω, hlt⟩ = e at hte
      rcases hp e with hleast | ⟨y, hy, himm⟩
      · have h0 : (0 : Ordinal) < type r := omega0_pos.trans hlt
        apply hleast (enum r ⟨0, h0⟩)
        rw [← typein_lt_typein r, typein_enum, hte]
        exact omega0_pos
      · have hy' : typein r y < ω := by
          rw [← hte]
          exact (typein_lt_typein r).2 hy
        obtain ⟨n, hn⟩ := lt_omega0.1 hy'
        have hc : ((n + 1 : ℕ) : Ordinal) < type r := (natCast_lt_omega0 _).trans hlt
        rcases himm (enum r ⟨_, hc⟩) with h1 | h1
        · apply h1
          rw [← typein_lt_typein r, typein_enum, hn]
          exact_mod_cast Nat.lt_succ_self n
        · apply h1
          rw [← typein_lt_typein r, typein_enum, hte]
          exact natCast_lt_omega0 _
    · have hm' : typein r m < ω := heq ▸ typein_lt_type r m
      obtain ⟨n, hn⟩ := lt_omega0.1 hm'
      have hc : ((n + 1 : ℕ) : Ordinal) < type r := heq ▸ natCast_lt_omega0 _
      apply hm (enum r ⟨_, hc⟩)
      rw [← typein_lt_typein r, typein_enum, hn]
      exact_mod_cast Nat.lt_succ_self n
  · intro hlt
    obtain ⟨N, hN⟩ := lt_omega0.1 hlt
    have hN0 : N ≠ 0 := by
      rintro rfl
      exact type_ne_zero_of_nonempty r (by simp at hN)
    -- every `typein` is a natural number below `N`
    have hnat : ∀ b, ∃ j : ℕ, typein r b = j ∧ j < N := by
      intro b
      have h2 : typein r b < N := hN ▸ typein_lt_type r b
      obtain ⟨j, hj⟩ := lt_omega0.1 (h2.trans (natCast_lt_omega0 N))
      rw [hj] at h2
      exact ⟨j, hj, by exact_mod_cast h2⟩
    have hlast : ((N - 1 : ℕ) : Ordinal) < type r := by
      rw [hN]
      exact_mod_cast (by omega : N - 1 < N)
    refine ⟨⟨enum r ⟨_, hlast⟩, fun b hb => ?_⟩, fun a => ?_⟩
    · have h1 := (typein_lt_typein r).2 hb
      rw [typein_enum] at h1
      obtain ⟨j, hj, hjN⟩ := hnat b
      rw [hj] at h1
      have : N - 1 < j := by exact_mod_cast h1
      omega
    · by_cases hex : ∃ b, r b a
      · right
        obtain ⟨b, hb⟩ := hex
        obtain ⟨j, hj, hjN⟩ := hnat a
        obtain ⟨i, hi, -⟩ := hnat b
        have hij : i < j := by
          have := (typein_lt_typein r).2 hb
          rw [hi, hj] at this
          exact_mod_cast this
        have hc : ((j - 1 : ℕ) : Ordinal) < type r := by
          rw [hN]
          exact_mod_cast (by omega : j - 1 < N)
        refine ⟨enum r ⟨_, hc⟩, ?_, fun c => ?_⟩
        · rw [← typein_lt_typein r, typein_enum, hj]
          exact_mod_cast (by omega : j - 1 < j)
        · by_contra hcon
          rw [not_or, not_not, not_not] at hcon
          obtain ⟨h1, h2⟩ := hcon
          have h1' := (typein_lt_typein r).2 h1
          have h2' := (typein_lt_typein r).2 h2
          rw [typein_enum] at h1'
          obtain ⟨l, hl, -⟩ := hnat c
          rw [hl] at h1' h2'
          rw [hj] at h2'
          have e1 : j - 1 < l := by exact_mod_cast h1'
          have e2 : l < j := by exact_mod_cast h2'
          omega
      · left
        intro b hb
        exact hex ⟨b, hb⟩

theorem cutDef_omega : CutDefSCL ω := by
  refine ⟨omegaF.toSCL, fun A _ r _ s => ?_⟩
  have hwf : omegaF.WF (fun _ => none) := by simp [omegaF, PF.Fml.WF]
  rw [PF.holds_toSCL _ hwf (fun _ _ => False), sat_omegaF]
  exact omega_iff r

/-- **Finite cuts and `B_ω`.** -/
theorem finiteCuts : FiniteCuts := by
  intro α hα
  rcases hα.lt_or_eq with hlt | rfl
  · obtain ⟨n, rfl⟩ := lt_omega0.1 hlt
    induction n with
    | zero => exact cutDef_zero
    | succ n ih =>
      rw [Nat.cast_add_one, ← Order.succ_eq_add_one]
      exact succCut _ (ih (natCast_lt_omega0 n).le (natCast_lt_omega0 n))
  · exact cutDef_omega

end Bounded

end Dissertation
