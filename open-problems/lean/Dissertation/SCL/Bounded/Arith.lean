import Dissertation.SCL.Bounded.Cuts
import Dissertation.SCL.Bounded.OrdCmp

/-!
# Lemma `ord:arithmetic`: definable cuts are closed under `+` and `·`

`cutArith` discharges `CutArith`.

* **Addition** (`cutDef_add`). For `b > 0`, `ξ < a + b` iff `ξ ≤ a`, or some `x` has at most `a`
  predecessors and the order from `x` on has type `< b`. The first disjunct is the split at the
  right endpoint. A minimal `x` is the split at the left endpoint. The tests use `B_{a+1}` (from
  `SuccCut`) and `B_b`, relativized to the segment below `x` and to the tail from `x`. The
  ordinal facts are `ξ = typein x + type(tail)` (`type_eq_typein_add`), `i + j ≤ a + j < a + b`
  and left cancellation.
* **Multiplication** (`cutDef_mul`). For `a, b > 0`, `ξ < a · b` iff `ξ < a`, or `ξ < b`, or
  there are initial segments `I`, `J` (the whole order included) with `type I ≤ a`,
  `type J ≤ b` and `ξ < type I · type J`. The segment `I` is `{u | u < x ∨ x = x'}` for
  parameters `x, x'`: below `x` if `x ≠ x'`, everything if `x = x'`. The product `I × J`,
  lexicographic with `J` major, is a two-dimensional interpretation (`prodT`) of type
  `type I · type J` (`Ordinal.type_prod_lex`). `ξ < type I · type J` is `ltF` of
  `SCL/Bounded/OrdCmp.lean`.

Reorganization: the manuscript compares the order types through Lemma `ord:compare` on the
abstract descent arenas of the two orders. Here the comparison is the back-and-forth fixed point of
`OrdCmp.lean`, which compares ranks directly. One-dimensional subsets of the order
(segments, tails, the intervals `I`, `J`, the whole order) share one template (`subT`).

**Not yet author-audited.**
-/

namespace Dissertation

namespace Bounded

open SCL PF PF.Fml Ordinal

/-! ### Order types -/

section Types

variable {A : Type} (r : A → A → Prop) [IsWellOrder A r]

theorem type_subrel_congr {p q : A → Prop} (h : ∀ a, p a ↔ q a) :
    type (Subrel r p) = type (Subrel r q) :=
  RelIso.ordinalType_congr ⟨Equiv.subtypeEquivRight h, Iff.rfl⟩

theorem type_subrel_of_forall {p : A → Prop} (h : ∀ a, p a) : type (Subrel r p) = type r :=
  RelIso.ordinalType_congr ⟨Equiv.subtypeUnivEquiv h, Iff.rfl⟩

/-- **Cutting a well-order at `x`**: its type is the type below `x` plus the type from `x` on. -/
theorem type_eq_typein_add (x : A) :
    type r = typein r x + type (Subrel r fun y => ¬ r y x) := by
  classical
  rw [← type_subrel r x, ← type_sum_lex]
  let e : {y // r y x} ⊕ {y // ¬ r y x} ≃ A := Equiv.sumCompl fun y => r y x
  have he : ∀ u v, r (e u) (e v) ↔
      Sum.Lex (Subrel r fun y => r y x) (Subrel r fun y => ¬ r y x) u v := by
    rintro (⟨u, hu⟩ | ⟨u, hu⟩) (⟨v, hv⟩ | ⟨v, hv⟩)
    · exact ⟨fun h => Sum.Lex.inl h, fun h => by cases h with | inl h => exact h⟩
    · refine iff_of_true ?_ (Sum.Lex.sep _ _)
      show r u v
      rcases trichotomous_of r v x with h | h | h
      · exact absurd h hv
      · rw [h]
        exact hu
      · exact trans_of r hu h
    · exact iff_of_false (fun h => hu (trans_of r (show r u v from h) hv)) Sum.lex_inr_inl
    · exact ⟨fun h => Sum.Lex.inr h, fun h => by cases h with | inr h => exact h⟩
  exact RelIso.ordinalType_congr (⟨e, he _ _⟩ : Sum.Lex _ _ ≃r r).symm

/-- `a ≠ 0` with `a ≤ type r` is the type of some `{u | u < x ∨ x = x'}`, which is non-empty. -/
theorem exists_iv [Nonempty A] {a : Ordinal.{0}} (ha0 : a ≠ 0) (hle : a ≤ type r) :
    ∃ x x' : A, (∃ u, r u x ∨ x = x') ∧ type (Subrel r fun u => r u x ∨ x = x') = a := by
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨x, hx⟩ := typein_surj r hlt
    obtain ⟨z, hz⟩ := typein_surj r ((pos_iff_ne_zero.2 ha0).trans hlt)
    have hzx : r z x := by
      rw [← typein_lt_typein r, hz, hx]
      exact pos_iff_ne_zero.2 ha0
    have hne : x ≠ z := fun h => irrefl_of r z (h ▸ hzx)
    refine ⟨x, z, ⟨z, Or.inl hzx⟩, ?_⟩
    rw [type_subrel_congr r (q := fun u => r u x) (fun u => by simp [hne]), type_subrel, hx]
  · obtain ⟨x⟩ := ‹Nonempty A›
    refine ⟨x, x, ⟨x, Or.inr rfl⟩, ?_⟩
    rw [type_subrel_of_forall r fun _ => Or.inr rfl, heq]

end Types

/-! ### One-dimensional subsets -/

/-- The subset defined by `dPf` (its complement by `dNf`), with the order and equality of the
ambient structure. -/
def subT (dPf dNf : ℕ → Fml ordVocab) : Tmpl ordVocab where
  k := 1
  dP as := dPf (as.getD 0 0)
  dN as := dNf (as.getD 0 0)
  eP as := .eq true (as.getD 0 0) (as.getD 1 0)
  eN as := .eq false (as.getD 0 0) (as.getD 1 0)
  lP as := .lit true () ![as.getD 0 0, as.getD 1 0]
  lN as := .lit false () ![as.getD 0 0, as.getD 1 0]

theorem subT_wf {dPf dNf : ℕ → Fml ordVocab} (h : ∀ v Γ, (dPf v).WF Γ ∧ (dNf v).WF Γ) :
    (subT dPf dNf).WFT :=
  fun _ Γ => ⟨fun _ => h _ Γ, fun _ => ⟨trivial, trivial, trivial, trivial⟩⟩

/-- `dPf`, `dNf` define `S` and its complement, at assignments that keep the parameters. -/
def Defines {A : Type} (r : A → A → Prop) (off : ℕ) (s₀ : ℕ → A) (dPf dNf : ℕ → Fml ordVocab)
    (S : A → Prop) : Prop :=
  ∀ (v : ℕ) (ρ : ℕ → List A → Prop) (s : ℕ → A), Tmpl.Good off s₀ s →
    ((dPf v).Sat (ordInterp r) ρ s ↔ S (s v)) ∧ ((dNf v).Sat (ordInterp r) ρ s ↔ ¬ S (s v))

open Classical in
/-- The projection onto a subset, with a default value. -/
noncomputable def subπ {A : Type} (S : A → Prop) (d : {y // S y}) (t : List A) : {y // S y} :=
  if h : S (t.headD d.1) then ⟨t.headD d.1, h⟩ else d

theorem subπ_cons {A : Type} {S : A → Prop} (d : {y // S y}) {a : A} (h : S a) (t : List A) :
    subπ S d (a :: t) = ⟨a, h⟩ := by
  simp [subπ, h]

theorem subValid {A : Type} (r : A → A → Prop) {S : A → Prop} (d : {y // S y}) {off : ℕ}
    {s₀ : ℕ → A} {dPf dNf : ℕ → Fml ordVocab} (hS : Defines r off s₀ dPf dNf S) :
    Tmpl.Valid (ordInterp r) (Subrel r S) (subT dPf dNf) off s₀
      (fun t => ∃ a, t = [a] ∧ S a) (subπ S d) where
  pos := Nat.one_pos
  surj b := ⟨[b.1], rfl, ⟨b.1, rfl, b.2⟩, subπ_cons d b.2 []⟩
  dP as ρ s hl hg := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    show (dPf a).Sat _ ρ s ↔ _
    rw [(hS a ρ s hg).1]
    simp
  dN as ρ s hl hg := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    show (dNf a).Sat _ ρ s ↔ _
    rw [(hS a ρ s hg).2]
    simp
  eP as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    obtain ⟨a', ha', hSa⟩ := hDa
    obtain ⟨b', hb', hSb⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha' hb'
    show (Fml.eq true a b : Fml ordVocab).Sat _ ρ s ↔ _
    rw [List.map_singleton, List.map_singleton, ha', hb', subπ_cons d hSa, subπ_cons d hSb]
    simp [Fml.Sat, ha', hb']
  eN as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    obtain ⟨a', ha', hSa⟩ := hDa
    obtain ⟨b', hb', hSb⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha' hb'
    show (Fml.eq false a b : Fml ordVocab).Sat _ ρ s ↔ _
    rw [List.map_singleton, List.map_singleton, ha', hb', subπ_cons d hSa, subπ_cons d hSb]
    simp [Fml.Sat, ha', hb']
  lP as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    obtain ⟨a', ha', hSa⟩ := hDa
    obtain ⟨b', hb', hSb⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha' hb'
    show (Fml.lit true () ![a, b] : Fml ordVocab).Sat _ ρ s ↔ _
    rw [List.map_singleton, List.map_singleton, ha', hb', subπ_cons d hSa, subπ_cons d hSb]
    simp [Fml.Sat, ordInterp, Subrel, ha', hb']
  lN as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    obtain ⟨a', ha', hSa⟩ := hDa
    obtain ⟨b', hb', hSb⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha' hb'
    show (Fml.lit false () ![a, b] : Fml ordVocab).Sat _ ρ s ↔ _
    rw [List.map_singleton, List.map_singleton, ha', hb', subπ_cons d hSa, subπ_cons d hSb]
    simp [Fml.Sat, ordInterp, Subrel, ha', hb']

/-! ### Products -/

/-- The product of two subsets `I`, `J`, ordered lexicographically with `J` major: the tuple
`[u, v]` stands for the pair `(v, u)`. -/
def prodT (dIf dINf dJf dJNf : ℕ → Fml ordVocab) : Tmpl ordVocab where
  k := 2
  dP as := .and (dIf (as.getD 0 0)) (dJf (as.getD 1 0))
  dN as := .or (dINf (as.getD 0 0)) (dJNf (as.getD 1 0))
  eP as := .and (.eq true (as.getD 0 0) (as.getD 2 0)) (.eq true (as.getD 1 0) (as.getD 3 0))
  eN as := .or (.eq false (as.getD 0 0) (as.getD 2 0)) (.eq false (as.getD 1 0) (as.getD 3 0))
  lP as := .or (.lit true () ![as.getD 1 0, as.getD 3 0])
    (.and (.eq true (as.getD 1 0) (as.getD 3 0)) (.lit true () ![as.getD 0 0, as.getD 2 0]))
  lN as := .and (.lit false () ![as.getD 1 0, as.getD 3 0])
    (.or (.eq false (as.getD 1 0) (as.getD 3 0)) (.lit false () ![as.getD 0 0, as.getD 2 0]))

theorem prodT_wf {dIf dINf dJf dJNf : ℕ → Fml ordVocab}
    (hI : ∀ v Γ, (dIf v).WF Γ ∧ (dINf v).WF Γ) (hJ : ∀ v Γ, (dJf v).WF Γ ∧ (dJNf v).WF Γ) :
    (prodT dIf dINf dJf dJNf).WFT :=
  fun _ Γ => ⟨fun _ => ⟨⟨(hI _ Γ).1, (hJ _ Γ).1⟩, ⟨(hI _ Γ).2, (hJ _ Γ).2⟩⟩,
    fun _ => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩,
      ⟨trivial, trivial, trivial⟩⟩⟩

/-- The projection onto `J × I`. -/
noncomputable def prodπ {A : Type} (SI SJ : A → Prop) (dI : {u // SI u}) (dJ : {v // SJ v})
    (t : List A) : {v // SJ v} × {u // SI u} :=
  (subπ SJ dJ t.tail, subπ SI dI t)

theorem prodπ_pair {A : Type} {SI SJ : A → Prop} (dI : {u // SI u}) (dJ : {v // SJ v}) {u v : A}
    (hu : SI u) (hv : SJ v) : prodπ SI SJ dI dJ [u, v] = (⟨v, hv⟩, ⟨u, hu⟩) := by
  rw [prodπ, List.tail_cons, subπ_cons dJ hv, subπ_cons dI hu]

theorem prodValid {A : Type} (r : A → A → Prop) {SI SJ : A → Prop} (dI : {u // SI u})
    (dJ : {v // SJ v}) {off : ℕ} {s₀ : ℕ → A} {dIf dINf dJf dJNf : ℕ → Fml ordVocab}
    (hI : Defines r off s₀ dIf dINf SI) (hJ : Defines r off s₀ dJf dJNf SJ) :
    Tmpl.Valid (ordInterp r) (Prod.Lex (Subrel r SJ) (Subrel r SI)) (prodT dIf dINf dJf dJNf) off
      s₀ (fun t => ∃ u v, t = [u, v] ∧ SI u ∧ SJ v) (prodπ SI SJ dI dJ) where
  pos := two_pos
  surj b := ⟨[b.2.1, b.1.1], rfl, ⟨b.2.1, b.1.1, rfl, b.2.2, b.1.2⟩, prodπ_pair dI dJ b.2.2 b.1.2⟩
  dP as ρ s hl hg := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
    show (dIf a).Sat _ ρ s ∧ (dJf b).Sat _ ρ s ↔ _
    rw [(hI a ρ s hg).1, (hJ b ρ s hg).1]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor
    · rintro ⟨hu, hv⟩
      exact ⟨_, _, ⟨rfl, rfl⟩, hu, hv⟩
    · rintro ⟨u, v, ⟨rfl, rfl⟩, hu, hv⟩
      exact ⟨hu, hv⟩
  dN as ρ s hl hg := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
    show (dINf a).Sat _ ρ s ∨ (dJNf b).Sat _ ρ s ↔ _
    rw [(hI a ρ s hg).2, (hJ b ρ s hg).2]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor
    · rintro (h | h) ⟨u, v, ⟨rfl, rfl⟩, hu, hv⟩
      · exact h hu
      · exact h hv
    · intro h
      by_cases hu : SI (s a)
      · exact Or.inr fun hv => h ⟨_, _, ⟨rfl, rfl⟩, hu, hv⟩
      · exact Or.inl hu
  eP as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ha
    obtain ⟨c, e, rfl⟩ := List.length_eq_two.1 hb
    obtain ⟨u, v, huv, hu, hv⟩ := hDa
    obtain ⟨u', v', huv', hu', hv'⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huv huv'
    obtain ⟨rfl, rfl⟩ := huv
    obtain ⟨rfl, rfl⟩ := huv'
    show (Fml.and (.eq true a c) (.eq true b e) : Fml ordVocab).Sat _ ρ s ↔ _
    simp only [List.map_cons, List.map_nil, prodπ_pair dI dJ hu hv, prodπ_pair dI dJ hu' hv']
    simp [Fml.Sat]
    tauto
  eN as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ha
    obtain ⟨c, e, rfl⟩ := List.length_eq_two.1 hb
    obtain ⟨u, v, huv, hu, hv⟩ := hDa
    obtain ⟨u', v', huv', hu', hv'⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huv huv'
    obtain ⟨rfl, rfl⟩ := huv
    obtain ⟨rfl, rfl⟩ := huv'
    show (Fml.or (.eq false a c) (.eq false b e) : Fml ordVocab).Sat _ ρ s ↔ _
    simp only [List.map_cons, List.map_nil, prodπ_pair dI dJ hu hv, prodπ_pair dI dJ hu' hv']
    simp [Fml.Sat]
    tauto
  lP as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ha
    obtain ⟨c, e, rfl⟩ := List.length_eq_two.1 hb
    obtain ⟨u, v, huv, hu, hv⟩ := hDa
    obtain ⟨u', v', huv', hu', hv'⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huv huv'
    obtain ⟨rfl, rfl⟩ := huv
    obtain ⟨rfl, rfl⟩ := huv'
    show (Fml.or (.lit true () ![b, e]) (.and (.eq true b e) (.lit true () ![a, c])) :
      Fml ordVocab).Sat _ ρ s ↔ _
    simp only [List.map_cons, List.map_nil, prodπ_pair dI dJ hu hv, prodπ_pair dI dJ hu' hv']
    simp [Fml.Sat, ordInterp, Prod.lex_def, Subrel]
  lN as bs ρ s ha hb _ hDa hDb := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ha
    obtain ⟨c, e, rfl⟩ := List.length_eq_two.1 hb
    obtain ⟨u, v, huv, hu, hv⟩ := hDa
    obtain ⟨u', v', huv', hu', hv'⟩ := hDb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huv huv'
    obtain ⟨rfl, rfl⟩ := huv
    obtain ⟨rfl, rfl⟩ := huv'
    show (Fml.and (.lit false () ![b, e]) (.or (.eq false b e) (.lit false () ![a, c])) :
      Fml ordVocab).Sat _ ρ s ↔ _
    simp only [List.map_cons, List.map_nil, prodπ_pair dI dJ hu hv, prodπ_pair dI dJ hu' hv']
    simp [Fml.Sat, ordInterp, Prod.lex_def, Subrel]
    tauto

/-! ### Domain formulas -/

/-- `v < p`. -/
def segD (p v : ℕ) : Fml ordVocab := .lit true () ![v, p]
/-- `¬ v < p`. -/
def segN (p v : ℕ) : Fml ordVocab := .lit false () ![v, p]
/-- `v < p ∨ p = q`. -/
def ivD (p q v : ℕ) : Fml ordVocab := .or (.lit true () ![v, p]) (.eq true p q)
/-- `¬ v < p ∧ p ≠ q`. -/
def ivN (p q v : ℕ) : Fml ordVocab := .and (.lit false () ![v, p]) (.eq false p q)

theorem Tmpl.Good.update {A : Type} {off : ℕ} {s₀ s : ℕ → A} (h : Tmpl.Good off s₀ s) {v : ℕ}
    (hv : off ≤ v) (a : A) : Tmpl.Good off s₀ (Function.update s v a) := fun p hp =>
  (Function.update_of_ne (by omega) _ _).trans (h p hp)

section Defs

variable {A : Type} (r : A → A → Prop) {off : ℕ} (s₀ : ℕ → A)

theorem defines_seg {p : ℕ} (hp : p < off) {x : A} (hx : s₀ p = x) :
    Defines r off s₀ (segD p) (segN p) (fun y => r y x) := fun v ρ s hg => by
  have h0 : s p = x := (hg p hp).trans hx
  simp [segD, segN, Fml.Sat, ordInterp, h0]

theorem defines_tail {p : ℕ} (hp : p < off) {x : A} (hx : s₀ p = x) :
    Defines r off s₀ (segN p) (segD p) (fun y => ¬ r y x) := fun v ρ s hg => by
  have h0 : s p = x := (hg p hp).trans hx
  simp [segD, segN, Fml.Sat, ordInterp, h0]

theorem defines_iv {p q : ℕ} (hp : p < off) (hq : q < off) {x x' : A} (hx : s₀ p = x)
    (hx' : s₀ q = x') : Defines r off s₀ (ivD p q) (ivN p q) (fun y => r y x ∨ x = x') :=
  fun v ρ s hg => by
    have h0 : s p = x := (hg p hp).trans hx
    have h1 : s q = x' := (hg q hq).trans hx'
    simp [ivD, ivN, Fml.Sat, ordInterp, h0, h1]

theorem defines_univ : Defines r off s₀ (fun _ => .tt) (fun _ => .ff) (fun _ => True) :=
  fun _ _ _ _ => ⟨iff_of_true trivial trivial, iff_of_false id fun h => h trivial⟩

end Defs

theorem segD_wf (p : ℕ) : ∀ v Γ, (segD p v).WF Γ ∧ (segN p v).WF Γ := fun _ _ => ⟨trivial, trivial⟩
theorem segN_wf (p : ℕ) : ∀ v Γ, (segN p v).WF Γ ∧ (segD p v).WF Γ := fun _ _ => ⟨trivial, trivial⟩
theorem ivD_wf (p q : ℕ) : ∀ v Γ, (ivD p q v).WF Γ ∧ (ivN p q v).WF Γ :=
  fun _ _ => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
theorem univ_wf : ∀ (v : ℕ) Γ, ((fun _ => .tt : ℕ → Fml ordVocab) v).WF Γ ∧
    ((fun _ => .ff : ℕ → Fml ordVocab) v).WF Γ := fun _ _ => ⟨trivial, trivial⟩

/-! ### Testing a definable cut on an interpreted order -/

/-- A definable cut, tested on a non-empty interpreted well-order. -/
theorem sat_cutTest {α : Ordinal.{0}} {φ : SCL.Formula ordVocab ℕ}
    (hφ : ∀ (A : Type) [Nonempty A] (r : A → A → Prop) [IsWellOrder A r] (s : ℕ → A),
      Holds (ordInterp r) φ s ↔ type r < α)
    {A B : Type} {r : A → A → Prop} {rB : B → B → Prop} [IsWellOrder B rB] (b : B)
    {T : Tmpl ordVocab} {off : ℕ} {s₀ : ℕ → A} {D : List A → Prop} {π : List A → B}
    (hv : Tmpl.Valid (ordInterp r) rB T off s₀ D π) (ρ : ℕ → List A → Prop) {s : ℕ → A}
    (hg : Tmpl.Good off s₀ s) :
    (T.interp off (closeAll (pfOf φ))).Sat (ordInterp r) ρ s ↔ type rB < α := by
  have : Nonempty B := ⟨b⟩
  rw [Tmpl.sat_interp_closed hv ((wf_closeAll _ _).2 (wf_pfOf φ)) (fv_closeAll _)
    (fun _ _ => False) (fun _ => b) ρ hg, sat_closeAll]
  constructor
  · intro h
    exact (hφ B rB (fun _ => b)).1 ((sat_pfOf φ _ _ _).1 (h _))
  · intro h s'
    exact (sat_pfOf φ _ _ _).2 ((hφ B rB s').2 h)

/-! ### Addition -/

/-- `x` has at most `a` predecessors (by `B_{a+1}` below `x`, or `x` is minimal), and the order
from `x` on is in `B_b`. The variable `0` is `x`. -/
noncomputable def addBody (φa1 φb : SCL.Formula ordVocab ℕ) : Fml ordVocab :=
  .and (.or (.all 1 (.lit false () ![1, 0]))
      ((subT (segD 0) (segN 0)).interp 1 (closeAll (pfOf φa1))))
    ((subT (segN 0) (segD 0)).interp 1 (closeAll (pfOf φb)))

/-- `B_{a+b}`, for `b > 0`. -/
noncomputable def addF (φa1 φb : SCL.Formula ordVocab ℕ) : Fml ordVocab :=
  .or (pfOf φa1) (.ex 0 (addBody φa1 φb))

theorem wf_addF (φa1 φb : SCL.Formula ordVocab ℕ) : (addF φa1 φb).WF (fun _ => none) :=
  ⟨wf_pfOf _, ⟨trivial, (subT (segD 0) (segN 0)).wf_interp 1 (subT_wf (segD_wf 0)) Nat.one_pos _ _
      ((wf_closeAll _ _).2 (wf_pfOf _))⟩,
    (subT (segN 0) (segD 0)).wf_interp 1 (subT_wf (segN_wf 0)) Nat.one_pos _ _
      ((wf_closeAll _ _).2 (wf_pfOf _))⟩

theorem sat_addBody {A : Type} (r : A → A → Prop) [IsWellOrder A r] {α β : Ordinal.{0}}
    {φa1 φb : SCL.Formula ordVocab ℕ}
    (hφa1 : ∀ (B : Type) [Nonempty B] (rB : B → B → Prop) [IsWellOrder B rB] (s : ℕ → B),
      Holds (ordInterp rB) φa1 s ↔ type rB < α)
    (hφb : ∀ (B : Type) [Nonempty B] (rB : B → B → Prop) [IsWellOrder B rB] (s : ℕ → B),
      Holds (ordInterp rB) φb s ↔ type rB < β)
    (hα : 0 < α) (ρ : ℕ → List A → Prop) {x : A} (s : ℕ → A) (hx : s 0 = x) :
    (addBody φa1 φb).Sat (ordInterp r) ρ s ↔
      typein r x < α ∧ type (Subrel r fun y => ¬ r y x) < β := by
  have hg : Tmpl.Good 1 s s := fun _ _ => rfl
  have hfst : (Fml.all 1 (.lit false () ![1, 0]) : Fml ordVocab).Sat (ordInterp r) ρ s ↔
      ∀ y, ¬ r y x := by
    simp [Fml.Sat, ordInterp, hx]
  show ((Fml.all 1 (.lit false () ![1, 0]) : Fml ordVocab).Sat _ ρ s ∨ _) ∧ _ ↔ _
  rw [hfst, sat_cutTest hφb (⟨x, irrefl_of r x⟩ : {y // ¬ r y x})
    (subValid r ⟨x, irrefl_of r x⟩ (defines_tail r s Nat.one_pos hx)) ρ hg]
  refine and_congr_left fun _ => ?_
  by_cases hne : ∃ y, r y x
  · obtain ⟨y, hy⟩ := hne
    rw [sat_cutTest hφa1 (⟨y, hy⟩ : {y // r y x})
      (subValid r ⟨y, hy⟩ (defines_seg r s Nat.one_pos hx)) ρ hg, type_subrel]
    exact or_iff_right fun h => h y hy
  · have hall : ∀ y, ¬ r y x := fun y hy => hne ⟨y, hy⟩
    refine iff_of_true (Or.inl hall) ?_
    have h0 : typein r x = 0 := by
      by_contra h0
      obtain ⟨y, hy⟩ := typein_surj r ((pos_iff_ne_zero.2 h0).trans (typein_lt_type r x))
      refine hall y ((typein_lt_typein r).1 ?_)
      rw [hy]
      exact pos_iff_ne_zero.2 h0
    rw [h0]
    exact hα

/-- **Closure under addition.** -/
theorem cutDef_add {a b : Ordinal.{0}} (ha : CutDefSCL a) (hb : CutDefSCL b) :
    CutDefSCL (a + b) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · rwa [add_zero]
  obtain ⟨φa1, hφa1⟩ := succCut a ha
  obtain ⟨φb, hφb⟩ := hb
  refine ⟨(addF φa1 φb).toSCL, fun A _ r _ s => ?_⟩
  rw [PF.holds_toSCL _ (wf_addF φa1 φb) (fun _ _ => False)]
  show (pfOf φa1).Sat _ _ s ∨ (∃ x, (addBody φa1 φb).Sat _ _ (Function.update s 0 x)) ↔ _
  have key : ∀ x : A, (addBody φa1 φb).Sat (ordInterp r) (fun _ _ => False)
      (Function.update s 0 x) ↔
        typein r x < Order.succ a ∧ type (Subrel r fun y => ¬ r y x) < b := fun x =>
    sat_addBody r hφa1 hφb (Order.lt_succ_iff.2 zero_le) _ _ (by simp)
  simp only [key]
  rw [sat_pfOf φa1, hφa1 A r s, Order.lt_succ_iff]
  simp only [Order.lt_succ_iff]
  constructor
  · rintro (h | ⟨x, hx, ht⟩)
    · exact h.trans_lt (lt_add_of_pos_right a (pos_iff_ne_zero.2 hb0))
    · rw [type_eq_typein_add r x]
      exact (add_le_add_left hx _).trans_lt (add_lt_add_right ht a)
  · intro h
    by_cases hle : type r ≤ a
    · exact Or.inl hle
    · right
      rw [not_le] at hle
      obtain ⟨x, hx⟩ := typein_surj r hle
      refine ⟨x, hx.le, ?_⟩
      rw [type_eq_typein_add r x, hx] at h
      exact lt_of_add_lt_add_left h

/-! ### Multiplication -/

/-- The intervals `I = {u | u < x ∨ x = x'}` and `J = {v | v < y ∨ y = y'}` are non-empty, pass
`B_{a+1}` and `B_{b+1}`, and the order is shorter than `I × J`. The variables `0, 1, 2, 3` are
`x, x', y, y'`. -/
noncomputable def mulBody (φa1 φb1 : SCL.Formula ordVocab ℕ) : Fml ordVocab :=
  .and (.ex 4 (ivD 0 1 4)) (.and (.ex 4 (ivD 2 3 4))
    (.and ((subT (ivD 0 1) (ivN 0 1)).interp 4 (closeAll (pfOf φa1)))
      (.and ((subT (ivD 2 3) (ivN 2 3)).interp 4 (closeAll (pfOf φb1)))
        (ltF (subT (fun _ => .tt) (fun _ => .ff)) (prodT (ivD 0 1) (ivN 0 1) (ivD 2 3) (ivN 2 3))
          4))))

/-- `B_{a·b}`, for `a, b > 0`. -/
noncomputable def mulF (φa φb φa1 φb1 : SCL.Formula ordVocab ℕ) : Fml ordVocab :=
  .or (pfOf φa) (.or (pfOf φb) (.ex 0 (.ex 1 (.ex 2 (.ex 3 (mulBody φa1 φb1))))))

theorem wf_mulBody (φa1 φb1 : SCL.Formula ordVocab ℕ) : (mulBody φa1 φb1).WF (fun _ => none) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
    (subT (ivD 0 1) (ivN 0 1)).wf_interp 4 (subT_wf (ivD_wf 0 1)) Nat.one_pos _ _
      ((wf_closeAll _ _).2 (wf_pfOf _)),
    (subT (ivD 2 3) (ivN 2 3)).wf_interp 4 (subT_wf (ivD_wf 2 3)) Nat.one_pos _ _
      ((wf_closeAll _ _).2 (wf_pfOf _)),
    wf_ltF 4 (subT_wf univ_wf) (prodT_wf (ivD_wf 0 1) (ivD_wf 2 3)) _⟩

theorem wf_mulF (φa φb φa1 φb1 : SCL.Formula ordVocab ℕ) :
    (mulF φa φb φa1 φb1).WF (fun _ => none) :=
  ⟨wf_pfOf _, wf_pfOf _, wf_mulBody φa1 φb1⟩

theorem sat_mulBody {A : Type} (r : A → A → Prop) [IsWellOrder A r] {α β : Ordinal.{0}}
    {φa1 φb1 : SCL.Formula ordVocab ℕ}
    (hφa1 : ∀ (B : Type) [Nonempty B] (rB : B → B → Prop) [IsWellOrder B rB] (s : ℕ → B),
      Holds (ordInterp rB) φa1 s ↔ type rB < α)
    (hφb1 : ∀ (B : Type) [Nonempty B] (rB : B → B → Prop) [IsWellOrder B rB] (s : ℕ → B),
      Holds (ordInterp rB) φb1 s ↔ type rB < β)
    (ρ : ℕ → List A → Prop) {x x' y y' : A} (s : ℕ → A) (h0 : s 0 = x) (h1 : s 1 = x')
    (h2 : s 2 = y) (h3 : s 3 = y') :
    (mulBody φa1 φb1).Sat (ordInterp r) ρ s ↔
      (∃ u, r u x ∨ x = x') ∧ (∃ v, r v y ∨ y = y') ∧
        type (Subrel r fun u => r u x ∨ x = x') < α ∧
        type (Subrel r fun v => r v y ∨ y = y') < β ∧
        type r < type (Subrel r fun u => r u x ∨ x = x') *
          type (Subrel r fun v => r v y ∨ y = y') := by
  have hg : Tmpl.Good 4 s s := fun _ _ => rfl
  have hI : Defines r 4 s (ivD 0 1) (ivN 0 1) (fun u => r u x ∨ x = x') :=
    defines_iv r s (by norm_num) (by norm_num) h0 h1
  have hJ : Defines r 4 s (ivD 2 3) (ivN 2 3) (fun v => r v y ∨ y = y') :=
    defines_iv r s (by norm_num) (by norm_num) h2 h3
  have hneI : (Fml.ex 4 (ivD 0 1 4) : Fml ordVocab).Sat (ordInterp r) ρ s ↔
      ∃ u, r u x ∨ x = x' :=
    exists_congr fun u => ((hI 4 ρ _ (hg.update le_rfl u)).1).trans (by simp)
  have hneJ : (Fml.ex 4 (ivD 2 3 4) : Fml ordVocab).Sat (ordInterp r) ρ s ↔
      ∃ v, r v y ∨ y = y' :=
    exists_congr fun v => ((hJ 4 ρ _ (hg.update le_rfl v)).1).trans (by simp)
  show (Fml.ex 4 (ivD 0 1 4)).Sat _ ρ s ∧ (Fml.ex 4 (ivD 2 3 4)).Sat _ ρ s ∧ _ ∧ _ ∧ _ ↔ _
  rw [hneI, hneJ]
  refine and_congr_right fun ⟨u, hu⟩ => and_congr_right fun ⟨v, hv⟩ => ?_
  rw [sat_cutTest hφa1 (⟨u, hu⟩ : {u // r u x ∨ x = x'}) (subValid r ⟨u, hu⟩ hI) ρ hg,
    sat_cutTest hφb1 (⟨v, hv⟩ : {v // r v y ∨ y = y'}) (subValid r ⟨v, hv⟩ hJ) ρ hg,
    sat_ltF (ordInterp r) (subValid r (⟨x, trivial⟩ : {_a : A // True}) (defines_univ r s))
      (prodValid r ⟨u, hu⟩ ⟨v, hv⟩ hI hJ) ρ hg,
    type_subrel_of_forall r (p := fun _ => True) fun _ => trivial, type_prod_lex]

/-- **Closure under multiplication.** -/
theorem cutDef_mul {a b : Ordinal.{0}} (ha : CutDefSCL a) (hb : CutDefSCL b) :
    CutDefSCL (a * b) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]
    exact cutDef_zero
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [mul_zero]
    exact cutDef_zero
  obtain ⟨φa1, hφa1⟩ := succCut a ha
  obtain ⟨φb1, hφb1⟩ := succCut b hb
  obtain ⟨φa, hφa⟩ := ha
  obtain ⟨φb, hφb⟩ := hb
  refine ⟨(mulF φa φb φa1 φb1).toSCL, fun A _ r _ s => ?_⟩
  rw [PF.holds_toSCL _ (wf_mulF φa φb φa1 φb1) (fun _ _ => False)]
  show (pfOf φa).Sat _ _ s ∨ (pfOf φb).Sat _ _ s ∨ (∃ x x' y y', (mulBody φa1 φb1).Sat _ _
    (Function.update (Function.update (Function.update (Function.update s 0 x) 1 x') 2 y) 3 y'))
    ↔ _
  have key : ∀ x x' y y' : A, (mulBody φa1 φb1).Sat (ordInterp r) (fun _ _ => False)
      (Function.update (Function.update (Function.update (Function.update s 0 x) 1 x') 2 y) 3 y')
      ↔ (∃ u, r u x ∨ x = x') ∧ (∃ v, r v y ∨ y = y') ∧
        type (Subrel r fun u => r u x ∨ x = x') < Order.succ a ∧
        type (Subrel r fun v => r v y ∨ y = y') < Order.succ b ∧
        type r < type (Subrel r fun u => r u x ∨ x = x') *
          type (Subrel r fun v => r v y ∨ y = y') := fun x x' y y' =>
    sat_mulBody r hφa1 hφb1 _ _ (by simp) (by simp) (by simp) (by simp)
  simp only [key]
  rw [sat_pfOf φa, sat_pfOf φb, hφa A r s, hφb A r s]
  simp only [Order.lt_succ_iff]
  have ha' : 0 < a := pos_iff_ne_zero.2 ha0
  have hb' : 0 < b := pos_iff_ne_zero.2 hb0
  constructor
  · rintro (h | h | ⟨x, x', y, y', -, -, hI, hJ, h⟩)
    · exact h.trans_le (le_mul_left a hb')
    · exact h.trans_le (le_mul_right b ha')
    · exact h.trans_le (mul_le_mul' hI hJ)
  · intro h
    by_cases h1 : type r < a
    · exact Or.inl h1
    by_cases h2 : type r < b
    · exact Or.inr (Or.inl h2)
    rw [not_lt] at h1 h2
    obtain ⟨x, x', hneI, htI⟩ := exists_iv r ha0 h1
    obtain ⟨y, y', hneJ, htJ⟩ := exists_iv r hb0 h2
    refine Or.inr (Or.inr ⟨x, x', y, y', hneI, hneJ, htI.le, htJ.le, ?_⟩)
    rw [htI, htJ]
    exact h

/-- **Lemma `ord:arithmetic`.** -/
theorem cutArith : CutArith := fun _ _ ha hb => ⟨cutDef_add ha hb, cutDef_mul ha hb⟩

end Bounded

end Dissertation
