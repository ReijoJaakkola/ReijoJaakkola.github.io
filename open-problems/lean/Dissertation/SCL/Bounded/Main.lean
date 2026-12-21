import Dissertation.SCL.Bounded.Defs
import Dissertation.LFP1.FromSCL

/-!
# Manuscript 012, Part I: the assembly

`part1_of` derives the statement of Part I (`Part1`, in `SCL/Bounded/Defs.lean`) from nine lemmas
of the manuscript, stated here as named `Prop`s:

* `FiniteCuts`: `B_α` is SCL-definable for `α ≤ ω` ("Reduction to ordinal cuts");
* `SuccCut`: `B_{α+1}` is definable from `B_α`, by testing `B_α` on all proper initial segments;
* `CountableFormulas`: there are countably many formulas over `{<}`;
* `CutForward`, `CutBackward`: Lemma `ord:cut`;
* `CutArith`: Lemma `ord:arithmetic`, closure of definable cuts under `+` and `·`;
* `SCLtoUSO`: `SCL ≤ ∀SO` over `{<}` (dissertation, Corollary 4.20; Theorem 4.17 without its bound on
  the number of variables);
* `SegmentTest`: relativization to initial segments, an instance of Lemma `ord:interpret`;
* `CodingSim`: Lemmas `ord:coding` and `ord:uso`. A property `C` of well-orders has an SCL-definable
  complement, implies infinity and holds at every `δ > ω` closed under `+` and `·`. On countably
  infinite well-orders satisfying `C`, every `∀SO` formula is equivalent to an SCL formula.

**These nine statements are not yet proved.** This file fixes their statements and checks that they
give Part I. They are discharged in other files; until all are, `Part1` is not proved.

The assembly follows the manuscript. `δ` is the least `α` with `B_α` not SCL-definable. It exists
and is countable because there are countably many formulas but uncountably many countable cuts.
It is `> ω` and a limit by `FiniteCuts` and `SuccCut`. By `CutArith` it is closed under `+` and `·`.
Lemma `ord:cut` makes it the least `α` with `αSCL ≰ SCL`. `SCL ≤ ∀SO` gives `δ_SCL ≤ δ_USO`.

For `δ_USO ≤ δ_SCL`, suppose a `∀SO` formula `Ψ` defined `B_δ` (Lemma `ord:reflectlower`, first
half, without the constructible hierarchy). Then "every initial segment, and the whole order,
satisfies `¬C ∨ G_Ψ`" would define `B_δ` in SCL. On an order of type `< δ` every segment is
countable, and a segment satisfying `C` is infinite, so `G_Ψ` holds there exactly when `Ψ` does.
On an order of type `≥ δ`, the segment of type `δ` satisfies `C` and fails `Ψ`.

Formulas are combined through positive formulas (`sclAnd`, `sclOr`). Truth is compositional there,
and the translations in both directions are those of Theorem 4.21.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace Bounded

open SCL Ordinal

/-! ### Conjunction and disjunction through positive formulas -/

section Bridge

variable {τ : Vocab} [Fintype τ.Sym]

/-- An SCL formula as a positive formula without free relation variables (Theorem 4.21). -/
noncomputable def pfOf (φ : SCL.Formula τ ℕ) : PF.Fml τ := (ToLFP1.tr φ).toPF

theorem wf_pfOf (φ : SCL.Formula τ ℕ) : (pfOf φ).WF (fun _ => none) :=
  LFP1.wf_toPF _ (ToLFP1.wf_tr φ) _

theorem sat_pfOf (φ : SCL.Formula τ ℕ) {A : Type u} (I : τ.Interp A) (ρ : ℕ → List A → Prop)
    (s : ℕ → A) : (pfOf φ).Sat I ρ s ↔ Holds I φ s :=
  (LFP1.sat_toPF I _ (ToLFP1.wf_tr φ) ρ s).trans (ToLFP1.sat_tr φ I s)

/-- `φ ∧ ψ`. -/
noncomputable def sclAnd (φ ψ : SCL.Formula τ ℕ) : SCL.Formula τ ℕ :=
  (PF.Fml.and (pfOf φ) (pfOf ψ)).toSCL

/-- `φ ∨ ψ`. -/
noncomputable def sclOr (φ ψ : SCL.Formula τ ℕ) : SCL.Formula τ ℕ :=
  (PF.Fml.or (pfOf φ) (pfOf ψ)).toSCL

theorem holds_sclAnd (φ ψ : SCL.Formula τ ℕ) {A : Type u} (I : τ.Interp A) (s : ℕ → A) :
    Holds I (sclAnd φ ψ) s ↔ Holds I φ s ∧ Holds I ψ s := by
  have hwf : (PF.Fml.and (pfOf φ) (pfOf ψ)).WF (fun _ => none) := by
    simp only [PF.Fml.WF]
    exact ⟨wf_pfOf φ, wf_pfOf ψ⟩
  rw [sclAnd, PF.holds_toSCL I hwf (fun _ _ => False) s]
  simp only [PF.Fml.Sat]
  exact and_congr (sat_pfOf φ I _ s) (sat_pfOf ψ I _ s)

theorem holds_sclOr (φ ψ : SCL.Formula τ ℕ) {A : Type u} (I : τ.Interp A) (s : ℕ → A) :
    Holds I (sclOr φ ψ) s ↔ Holds I φ s ∨ Holds I ψ s := by
  have hwf : (PF.Fml.or (pfOf φ) (pfOf ψ)).WF (fun _ => none) := by
    simp only [PF.Fml.WF]
    exact ⟨wf_pfOf φ, wf_pfOf ψ⟩
  rw [sclOr, PF.holds_toSCL I hwf (fun _ _ => False) s]
  simp only [PF.Fml.Sat]
  exact or_congr (sat_pfOf φ I _ s) (sat_pfOf ψ I _ s)

end Bridge

/-! ### The nine lemmas, as statements -/

/-- Finite cuts and `B_ω` are SCL-definable (manuscript 012, "Reduction to ordinal cuts"). -/
def FiniteCuts : Prop := ∀ α : Ordinal.{0}, α ≤ ω → CutDefSCL α

/-- `B_{α+1}` is SCL-definable when `B_α` is ("Reduction to ordinal cuts"). -/
def SuccCut : Prop := ∀ α : Ordinal.{0}, CutDefSCL α → CutDefSCL (Order.succ α)

/-- There are countably many formulas over `{<}`. -/
def CountableFormulas : Prop := Countable (SCL.Formula ordVocab ℕ)

/-- **Lemma `ord:cut`, first implication**: if `B_α` is SCL-definable, then `αSCL ≤ SCL`. -/
def CutForward : Prop := ∀ α : Ordinal.{0}, CutDefSCL α → BoundedLE α

/-- **Lemma `ord:cut`, second implication**: for an infinite limit `λ`, if `λSCL ≤ SCL` then `B_λ`
is SCL-definable. -/
def CutBackward : Prop := ∀ l : Ordinal.{0}, Order.IsSuccLimit l → BoundedLE l → CutDefSCL l

/-- **Lemma `ord:arithmetic`**: SCL-definable cuts are closed under ordinal addition and
multiplication. -/
def CutArith : Prop := ∀ a b : Ordinal.{0}, CutDefSCL a → CutDefSCL b →
  CutDefSCL (a + b) ∧ CutDefSCL (a * b)

/-- **`SCL ≤ ∀SO`** (dissertation, Corollary 4.20; Theorem 4.17 without its bound on the number of
variables), over `{<}`: every SCL formula is equivalent to a `∀SO` formula. -/
def SCLtoUSO : Prop := ∀ φ : SCL.Formula ordVocab ℕ, ∃ Ψ : USO ordVocab,
  ∀ (A : Type) (r : A → A → Prop) (s : ℕ → A), Holds (ordInterp r) φ s ↔ Ψ.Sat (ordInterp r) s

/-- **Initial segments** (an instance of Lemma `ord:interpret`): for every formula `φ` there is a
formula saying that `φ` holds, under every assignment, on every proper initial segment
`{y | y < x}` of a non-empty well-order. An empty segment imposes nothing (it has no
assignments). -/
def SegmentTest : Prop := ∀ φ : SCL.Formula ordVocab ℕ, ∃ φ' : SCL.Formula ordVocab ℕ,
  ∀ (A : Type) [Nonempty A] (r : A → A → Prop) [IsWellOrder A r] (s : ℕ → A),
    Holds (ordInterp r) φ' s ↔
      ∀ (x : A) (s' : ℕ → {y // r y x}), Holds (ordInterp (Subrel r (r · x))) φ s'

/-- **Lemmas `ord:coding` and `ord:uso`**: there is a property `C` of order types such that
* the complement of `C` is SCL-definable on non-empty well-orders;
* `C` implies infinity;
* `C` holds at every `δ > ω` closed under ordinal addition and multiplication;
* on countably infinite well-orders satisfying `C`, every `∀SO` formula over `{<}` is equivalent to
  an SCL formula. -/
def CodingSim : Prop := ∃ C : Ordinal.{0} → Prop,
  (∃ φ : SCL.Formula ordVocab ℕ, ∀ (A : Type) [Nonempty A] (r : A → A → Prop) [IsWellOrder A r]
    (s : ℕ → A), Holds (ordInterp r) φ s ↔ ¬ C (Ordinal.type r)) ∧
  (∀ ξ, C ξ → ω ≤ ξ) ∧
  (∀ δ : Ordinal.{0}, ω < δ → (∀ a < δ, ∀ b < δ, a + b < δ ∧ a * b < δ) → C δ) ∧
  (∀ Ψ : USO ordVocab, ∃ G : SCL.Formula ordVocab ℕ, ∀ (A : Type) (r : A → A → Prop)
    [IsWellOrder A r] (s : ℕ → A), Countable A → Infinite A → C (Ordinal.type r) →
      (Holds (ordInterp r) G s ↔ Ψ.Sat (ordInterp r) s))

/-! ### Countable and infinite well-orders -/

theorem countable_of_type_lt {A : Type} (r : A → A → Prop) [IsWellOrder A r]
    (h : Ordinal.type r < ω₁) : Countable A := by
  rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.lt_aleph_one_iff, ← Ordinal.card_type r]
  rw [← Cardinal.ord_aleph] at h
  exact Cardinal.lt_ord.1 h

theorem infinite_of_omega_le {A : Type} (r : A → A → Prop) [IsWellOrder A r]
    (h : ω ≤ Ordinal.type r) : Infinite A := by
  rw [Cardinal.infinite_iff, ← Ordinal.card_type r, ← Ordinal.card_omega0]
  exact Ordinal.card_le_card h

/-! ### There is an undefinable countable cut -/

/-- Two non-zero cuts with the same defining formula are equal. -/
theorem cut_eq_of_def {a b : Ordinal.{0}} (ha : a ≠ 0) (hb : b ≠ 0) (φ : SCL.Formula ordVocab ℕ)
    (hφa : ∀ (A : Type) [Nonempty A] (r : A → A → Prop) [IsWellOrder A r] (s : ℕ → A),
      Holds (ordInterp r) φ s ↔ Ordinal.type r < a)
    (hφb : ∀ (A : Type) [Nonempty A] (r : A → A → Prop) [IsWellOrder A r] (s : ℕ → A),
      Holds (ordInterp r) φ s ↔ Ordinal.type r < b) : a = b := by
  by_contra hne
  wlog h : a < b generalizing a b
  · exact this hb ha hφb hφa (Ne.symm hne) ((lt_or_gt_of_ne hne).resolve_left h)
  have hn : Nonempty a.ToType := Ordinal.nonempty_toType_iff.2 ha
  have h1 := hφa a.ToType (· < ·) (fun _ => Classical.choice hn)
  have h2 := hφb a.ToType (· < ·) (fun _ => Classical.choice hn)
  rw [Ordinal.type_toType] at h1 h2
  exact (lt_irrefl a) (h1.1 (h2.2 h))

theorem succ_ne_zero' (o : Ordinal.{0}) : Order.succ o ≠ 0 :=
  (zero_le.trans_lt (Order.lt_succ o)).ne'

theorem exists_not_cutDef (hc : CountableFormulas) : ∃ α < ω₁, ¬ CutDefSCL α := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have hlim := Cardinal.isSuccLimit_omega 1
  choose f hf using fun x : (ω₁ : Ordinal.{0}).ToType =>
    hall (Order.succ (Ordinal.typein (α := (ω₁ : Ordinal.{0}).ToType) (· < ·) x))
      (hlim.succ_lt (Ordinal.typein_lt_self x))
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 := hf x
    rw [hxy] at h1
    have h2 := cut_eq_of_def (succ_ne_zero' _) (succ_ne_zero' _) (f y) h1 (hf y)
    exact Ordinal.typein_injective _ (Order.succ_injective h2)
  have : Countable (SCL.Formula ordVocab ℕ) := hc
  have hcnt : Countable (ω₁ : Ordinal.{0}).ToType := hinj.countable
  have h1 : Cardinal.mk (ω₁ : Ordinal.{0}).ToType = Cardinal.aleph 1 := by
    rw [Cardinal.mk_toType, Ordinal.card_omega]
  have h2 := Cardinal.mk_le_aleph0_iff.2 hcnt
  rw [h1] at h2
  exact absurd h2 (not_le.2 Cardinal.aleph0_lt_aleph_one)

/-! ### Part I from the nine lemmas -/

/-- **Manuscript 012, Part I, from the nine lemmas.** -/
theorem part1_of (hfin : FiniteCuts) (hsucc : SuccCut) (hcount : CountableFormulas)
    (hfwd : CutForward) (hbwd : CutBackward) (harith : CutArith) (huso : SCLtoUSO)
    (hseg : SegmentTest) (hcod : CodingSim) : Part1 := by
  obtain ⟨α₀, hα₀, hnot⟩ := exists_not_cutDef hcount
  have hne : ({α | ¬ CutDefSCL α} : Set Ordinal.{0}).Nonempty := ⟨α₀, hnot⟩
  set δ := sInf {α : Ordinal.{0} | ¬ CutDefSCL α} with hδdef
  have hδS : ¬ CutDefSCL δ := csInf_mem hne
  have hbelow : ∀ α < δ, CutDefSCL α := fun α hα => by
    by_contra h
    exact absurd (csInf_le' h) (not_le.2 hα)
  have hδ1 : δ < ω₁ := (csInf_le' hnot).trans_lt hα₀
  have hωδ : ω < δ := by
    by_contra h
    exact hδS (hfin δ (not_lt.1 h))
  have hlim : Order.IsSuccLimit δ := by
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨(Ordinal.omega0_pos.trans hωδ).ne', fun a ha => hδS ?_⟩
    rw [← ha.succ_eq]
    exact hsucc a (hbelow a ha.lt)
  have hclosed : ∀ a < δ, ∀ b < δ, a + b < δ ∧ a * b < δ := by
    intro a ha b hb
    have hda := hbelow a ha
    have hdb := hbelow b hb
    constructor
    · by_contra h
      have h' : δ ≤ a + b := not_lt.1 h
      have h1 : a + (δ - a) = δ := Ordinal.add_sub_cancel_of_le ha.le
      have h2 : δ - a ≤ b := Ordinal.sub_le.2 h'
      have h3 : CutDefSCL (δ - a) := hbelow _ (h2.trans_lt hb)
      apply hδS
      rw [← h1]
      exact (harith a (δ - a) hda h3).1
    · by_contra h
      have h' : δ ≤ a * b := not_lt.1 h
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_mul] at h'
        exact (Ordinal.omega0_pos.trans hωδ).ne' (le_antisymm h' zero_le)
      have h1 : a * (δ / a) + δ % a = δ := Ordinal.div_add_mod δ a
      have h2 : δ / a ≤ b := Ordinal.div_le_of_le_mul h'
      have h3 : δ % a < δ := (Ordinal.mod_lt δ ha0).trans ha
      have hq : CutDefSCL (δ / a) := hbelow _ (h2.trans_lt hb)
      have hr : CutDefSCL (δ % a) := hbelow _ h3
      have hm := (harith a (δ / a) hda hq).2
      apply hδS
      rw [← h1]
      exact (harith _ _ hm hr).1
  have hUSO : ¬ CutDefUSO δ := by
    rintro ⟨Ψ, hΨ⟩
    obtain ⟨C, ⟨φn, hφn⟩, hCinf, hCδ, hsim⟩ := hcod
    have hC : C δ := hCδ δ hωδ hclosed
    obtain ⟨G, hG⟩ := hsim Ψ
    have key : ∀ (B : Type) [Nonempty B] (r : B → B → Prop) [IsWellOrder B r] (s : ℕ → B),
        Ordinal.type r < ω₁ →
          (Holds (ordInterp r) (sclOr φn G) s ↔ (C (Ordinal.type r) → Ordinal.type r < δ)) := by
      intro B _ r _ s hB
      rw [holds_sclOr φn G, hφn B r s]
      by_cases hc : C (Ordinal.type r)
      · have hcnt := countable_of_type_lt r hB
        have hinf := infinite_of_omega_le r (hCinf _ hc)
        rw [hG B r s hcnt hinf hc, hΨ B r s]
        simp [hc]
      · simp [hc]
    obtain ⟨θ', hθ'⟩ := hseg (sclOr φn G)
    apply hδS
    refine ⟨sclAnd θ' (sclOr φn G), fun A _ r _ s => ?_⟩
    rw [holds_sclAnd θ' (sclOr φn G), hθ' A r s]
    constructor
    · rintro ⟨hsegs, hwhole⟩
      by_contra hge
      have hge' : δ ≤ Ordinal.type r := not_lt.1 hge
      rcases hge'.lt_or_eq with hlt | heq
      · have htx : Ordinal.typein r (Ordinal.enum r ⟨δ, hlt⟩) = δ := Ordinal.typein_enum r hlt
        generalize Ordinal.enum r ⟨δ, hlt⟩ = x at htx
        have h0 : (0 : Ordinal.{0}) < Ordinal.type r := (Ordinal.omega0_pos.trans hωδ).trans hlt
        have hty : Ordinal.typein r (Ordinal.enum r ⟨0, h0⟩) = 0 := Ordinal.typein_enum r h0
        generalize Ordinal.enum r ⟨0, h0⟩ = y at hty
        have hyx : r y x := by
          rw [← Ordinal.typein_lt_typein r, hty, htx]
          exact Ordinal.omega0_pos.trans hωδ
        have : Nonempty {z // r z x} := ⟨⟨y, hyx⟩⟩
        have hsx : Ordinal.type (Subrel r (r · x)) = δ := by
          rw [Ordinal.type_subrel, htx]
        have h := (key {z // r z x} (Subrel r (r · x)) (fun _ => ⟨y, hyx⟩)
          (hsx.trans_lt hδ1)).1 (hsegs x (fun _ => ⟨y, hyx⟩))
        rw [hsx] at h
        exact (lt_irrefl δ) (h hC)
      · have h := (key A r s (heq.symm.trans_lt hδ1)).1 hwhole
        rw [← heq] at h
        exact (lt_irrefl δ) (h hC)
    · intro hlt
      refine ⟨fun x s' => ?_, (key A r s (hlt.trans hδ1)).2 fun _ => hlt⟩
      have : Nonempty {y // r y x} := ⟨s' 0⟩
      have hx : Ordinal.type (Subrel r (r · x)) < Ordinal.type r := by
        rw [Ordinal.type_subrel]
        exact Ordinal.typein_lt_type r x
      exact (key {y // r y x} (Subrel r (r · x)) s' ((hx.trans hlt).trans hδ1)).2
        fun _ => hx.trans hlt
  refine ⟨δ, ⟨fun h => hδS (hbwd δ hlim h), fun α hα => ?_⟩, ⟨hδS, fun α hα => csInf_le' hα⟩,
    ⟨hUSO, fun α hα => ?_⟩, hδ1, hωδ, hlim⟩
  · by_contra h
    exact hα (hfwd α (hbelow α (not_le.1 h)))
  · by_contra h
    obtain ⟨φ, hφ⟩ := hbelow α (not_le.1 h)
    obtain ⟨Ψ, hΨ⟩ := huso φ
    exact hα ⟨Ψ, fun A _ r _ s => (hΨ A r s).symm.trans (hφ A r s)⟩

end Bounded

end Dissertation
