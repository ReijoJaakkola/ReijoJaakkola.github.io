import OpenProblems.PBML.CountCert

/-!
# Soundness of the certificates for graded `PML(p, s, ¬)`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:count`, upper bound,
§"Why these checks suffice": a valid certificate (`Cert.Valid`, `CountCert.lean`) builds a model
of the input.

The domain consists of the distinguished elements and `mult p` copies of every profile `p`
(`Dom`); it is countable. Every relation used by `φ` is defined cell by cell:

* case 1 (no large position): the unique tuple has the sign `sgn0`;
* case 2 (one large position): the tuple through `v` at the large position has the sign of
  the bit of `v`;
* case 3 (two large positions, no bounded sign): two large positions are split into halves of
  at least `K` elements each, and the sign is the parity of the two halves;
* case 4 (a bounded sign, called red): the red tuples are the listed ones, or a set given by
  Lemma `mod:lem:marginal` (`Count.marginal`) with the prescribed red values.

`credit_le` shows that every credited contribution is at most the actual number of tuples, with
equality where the sign is bounded, and `sat_iff` derives the truth lemma from the truth checks
through `truth_of_counts`.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model)

namespace CountUp

open Count (H B)

variable {σ : Sig}

/-! ### Two counting tools -/

/-- The mass of a function factoring through a finite type. -/
theorem mass_factor {α β : Type*} [Fintype β] (f : α → β) (d : β → ℕ) :
    Count.mass (fun a => d (f a)) = ∑ b, {a | f a = b}.encard * (d b : ℕ∞) := by
  classical
  have hset : Count.stubs (fun a => d (f a)) =
      ⋃ b ∈ (Finset.univ : Finset β), {a | f a = b} ×ˢ Set.Iio (d b) := by
    ext ⟨a, k⟩
    simp [Count.stubs]
  rw [Count.mass, hset, encard_biUnion_finset]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Set.encard_prod, Count.encard_Iio]
  · intro b _ b' _ hbb'
    rw [Set.disjoint_left]
    rintro ⟨a, k⟩ ⟨ha, -⟩ ⟨ha', -⟩
    exact hbb' (ha.symm.trans ha')

section Bridge

variable {W P : Type*} (part : W → P) {m : ℕ} (Q : Fin m → P)

/-- A tuple of the cell `Q` as a dependent tuple of elements of the parts. -/
def toDep (b : Fin m → W) (hb : part ∘ b = Q) : ∀ i, {x // part x = Q i} :=
  fun i => ⟨b i, congrFun hb i⟩

/-- Tuples of a cell correspond to dependent tuples of elements of its parts. -/
theorem encard_bridge (Pd : (∀ i, {x // part x = Q i}) → Prop) :
    {b : Fin m → W | ∃ hb : part ∘ b = Q, Pd (toDep part Q b hb)}.encard =
      {t | Pd t}.encard := by
  have hinj : Function.Injective (fun t : ∀ i, {x // part x = Q i} => fun i => (t i).1) := by
    intro t t' h
    funext i
    exact Subtype.ext (congrFun h i)
  rw [← hinj.encard_image]
  congr 1
  ext b
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨hb, hP⟩
    exact ⟨toDep part Q b hb, hP, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨funext fun i => (t i).2, ?_⟩
    have : toDep part Q (fun i => (t i).1) (funext fun i => (t i).2) = t :=
      funext fun i => Subtype.ext rfl
    rw [this]
    exact ht

end Bridge

/-- Changing one coordinate of a base tuple injects a set of elements into a set of tuples. -/
theorem encard_le_of_update {W : Type*} {m : ℕ} (b₀ : Fin m → W) (j : Fin m) (A : Set W)
    (S : Set (Fin m → W)) (hS : ∀ y ∈ A, Function.update b₀ j y ∈ S) : A.encard ≤ S.encard := by
  classical
  refine Set.encard_le_encard_of_injOn (f := fun y => Function.update b₀ j y) hS ?_
  intro y _ y' _ h
  have := congrFun h j
  simpa using this

namespace Sound

variable {φ : GFml σ} (C : Cert φ)

/-! ### The domain -/

/-- The domain: the distinguished elements and `mult p` copies of every profile `p`. -/
abbrev Dom := Fin C.dn ⊕ Σ p : Profile φ, {k : ℕ // (k : ℕ∞) < C.mult p}

/-- The descriptor of an element. -/
def elt : Dom C → C.Elt
  | .inl d => .inl d
  | .inr q => .inr q.1

/-- The part of an element. -/
def part (x : Dom C) : Part φ := (C.prof (elt C x)).part

theorem encard_elt (e : C.Elt) : {x : Dom C | elt C x = e}.encard = C.wt e := by
  cases e with
  | inl d =>
    have : {x : Dom C | elt C x = .inl d} = {.inl d} := by
      ext x
      cases x with
      | inl d' => simp [elt]
      | inr q => simp [elt]
    rw [this, Set.encard_singleton]
    rfl
  | inr p =>
    have hset : {x : Dom C | elt C x = .inr p} =
        Sum.inr '' (Sigma.mk p '' (Set.univ : Set {k : ℕ // (k : ℕ∞) < C.mult p})) := by
      ext x
      constructor
      · intro hx
        cases x with
        | inl d => simp [elt] at hx
        | inr q =>
          obtain ⟨p', k⟩ := q
          simp only [Set.mem_setOf_eq, elt, Sum.inr.injEq] at hx
          subst hx
          exact ⟨⟨p', k⟩, ⟨k, trivial, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, -, rfl⟩, rfl⟩
        rfl
    rw [hset, Sum.inr_injective.encard_image, sigma_mk_injective.encard_image,
      Set.encard_univ]
    exact Count.encard_setOf_lt (C.mult p)

open Classical in
theorem encard_pred (f : C.Elt → Prop) :
    {x : Dom C | f (elt C x)}.encard = ∑ e, if f e then C.wt e else 0 := by
  rw [encard_eq_sum_fibers (elt C)]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : f e
  · have : {x : Dom C | f (elt C x)} ∩ {x | elt C x = e} = {x | elt C x = e} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_iff_right_iff_imp]
      intro hx
      rw [hx]
      exact he
    rw [this, encard_elt, ite_eq_left he]
  · have : {x : Dom C | f (elt C x)} ∩ {x | elt C x = e} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx hx'
      rw [hx'] at hx
      exact he hx
    rw [this, Set.encard_empty, ite_eq_right he]

open Classical in
theorem encard_prof (Pp : Profile φ → Prop) :
    {x : Dom C | Pp (C.prof (elt C x))}.encard = C.esum fun p => if Pp p then 1 else 0 := by
  rw [encard_pred C (fun e => Pp (C.prof e)), Cert.esum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

open Classical in
theorem pop_eq (X : Part φ) : C.pop X = {x : Dom C | part C x = X}.encard := by
  unfold Cert.pop
  convert (encard_prof C (fun p => p.part = X)).symm
  rfl

open Classical in
theorem popSign_eq (c : Cell φ) (s : Bool) (X : Part φ) :
    C.popSign c s X = {x : Dom C | part C x = X ∧ (C.prof (elt C x)).bit c = s}.encard := by
  unfold Cert.popSign
  convert (encard_prof C (fun p => p.part = X ∧ p.bit c = s)).symm
  rfl

open Classical in
theorem mass_eq (X : Part φ) (g : Profile φ → ℕ) :
    Count.mass (fun v : {x : Dom C // part C x = X} => g (C.prof (elt C v.1))) =
      C.esum fun p => if p.part = X then g p else 0 := by
  rw [mass_factor (fun v : {x : Dom C // part C x = X} => elt C v.1) (fun e => g (C.prof e)),
    Cert.esum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have himg : Subtype.val '' {v : {x : Dom C // part C x = X} | elt C v.1 = e} =
      {x | part C x = X ∧ elt C x = e} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, hv⟩
    · rintro ⟨hx, he⟩
      exact ⟨⟨x, hx⟩, he, rfl⟩
  rw [← Subtype.val_injective.encard_image, himg]
  by_cases hX : (C.prof e).part = X
  · have : {x : Dom C | part C x = X ∧ elt C x = e} = {x | elt C x = e} := by
      ext x
      simp only [Set.mem_setOf_eq, and_iff_right_iff_imp]
      intro hx
      rw [← hX]
      simp only [part, hx]
    rw [this, encard_elt, ite_eq_left hX, mul_comm]
  · have : {x : Dom C | part C x = X ∧ elt C x = e} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx he
      apply hX
      rw [← hx]
      simp only [part, he]
    rw [this, Set.encard_empty, ite_eq_right hX]
    simp

/-! ### Parts in a valid certificate -/

variable {C}

theorem kind_part (hV : C.Valid) (x : Dom C) : C.kind (part C x) ≠ .none := by
  intro h
  cases x with
  | inl d =>
    have hpos : 0 < C.dcount (part C (.inl d)) := Cert.dcount_pos d
    rw [hV.none_d _ h] at hpos
    exact lt_irrefl 0 hpos
  | inr q =>
    obtain ⟨p, k, hk⟩ := q
    have hm : C.mult p ≠ 0 := by
      intro h0
      rw [h0] at hk
      exact absurd hk (by simp)
    have h' : C.kind p.part = .none := h
    rw [hV.supp p hm] at h'
    cases h'

theorem exists_of_kind (hV : C.Valid) {X : Part φ} (hX : C.kind X ≠ .none) :
    ∃ x, part C x = X := by
  cases hk : C.kind X with
  | none => exact absurd hk hX
  | one =>
    obtain ⟨d, hd⟩ := Cert.dcount_eq_one (hV.one_d X hk)
    exact ⟨.inl d, (hd d).2 rfl⟩
  | many =>
    have := hV.many X hk
    rw [pop_eq] at this
    exact Set.nonempty_of_encard_ne_zero (pos_of_gt this).ne'

theorem unique_of_one (hV : C.Valid) {X : Part φ} (hX : C.kind X = .one) :
    ∃ v, ∀ y, part C y = X ↔ y = v := by
  obtain ⟨d, hd⟩ := Cert.dcount_eq_one (hV.one_d X hX)
  refine ⟨.inl d, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · cases y with
    | inl d' =>
      rw [(hd d').1 hy]
    | inr q =>
      obtain ⟨p, k, hk⟩ := q
      have hm : C.mult p ≠ 0 := by
        intro h0
        rw [h0] at hk
        exact absurd hk (by simp)
      have h' : C.kind p.part = .one := by
        have : p.part = X := hy
        rw [this]
        exact hX
      rw [hV.supp p hm] at h'
      cases h'
  · subst hy
    exact (hd d).2 rfl

theorem encard_one (hV : C.Valid) {X : Part φ} (hX : C.kind X = .one) :
    {y : Dom C | part C y = X}.encard = 1 := by
  obtain ⟨v, hv⟩ := unique_of_one hV hX
  rw [Set.encard_eq_one]
  exact ⟨v, Set.ext fun y => hv y⟩

theorem live_elt (x : Dom C) : C.Live (elt C x) := by
  cases x with
  | inl d => trivial
  | inr q =>
    obtain ⟨p, k, hk⟩ := q
    intro h0
    show False
    have : C.mult p = 0 := h0
    rw [this] at hk
    exact absurd hk (by simp)

/-! ### Halves of large parts (case 3) -/

theorem exists_half (hV : C.Valid) {X : Part φ} (hX : C.kind X = .many) :
    ∃ S : Set (Dom C), S ⊆ {y | part C y = X} ∧ (cutK φ : ℕ∞) ≤ S.encard ∧
      (cutK φ : ℕ∞) ≤ ({y | part C y = X} \ S).encard := by
  have hpop := hV.many X hX
  rw [pop_eq] at hpop
  have hKH : cutK φ + cutK φ ≤ H (cutK φ) := Count.K_add_K_le_H _
  have hK : (cutK φ : ℕ∞) ≤ {y | part C y = X}.encard :=
    le_trans (by exact_mod_cast (show cutK φ ≤ H (cutK φ) by omega)) hpop.le
  obtain ⟨S, hS, hSc⟩ := Set.exists_subset_encard_eq hK
  refine ⟨S, hS, hSc.ge, ?_⟩
  have hsum := Set.encard_sdiff_add_encard_of_subset hS
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hn] at hlt hsum
  rw [← hsum, hSc] at hpop
  have h1 : n < cutK φ := by exact_mod_cast hlt
  have h2 : H (cutK φ) < n + cutK φ := by exact_mod_cast hpop
  omega

variable (C)

open Classical in
/-- A half of a large part. -/
noncomputable def half (X : Part φ) : Set (Dom C) :=
  if h : C.Valid ∧ C.kind X = .many then (exists_half h.1 h.2).choose else ∅

open Classical in
/-- The colour of an element: whether it lies in the half of its part. -/
noncomputable def col (y : Dom C) : Bool := decide (y ∈ half C (part C y))

variable {C}

theorem col_spec (hV : C.Valid) {X : Part φ} (hX : C.kind X = .many) (t : Bool) :
    (cutK φ : ℕ∞) ≤ {y | part C y = X ∧ col C y = t}.encard := by
  classical
  have hh : half C X = (exists_half hV hX).choose := by
    unfold half
    rw [dif_pos ⟨hV, hX⟩]
  obtain ⟨hS, h1, h2⟩ := (exists_half hV hX).choose_spec
  cases t with
  | true =>
    refine h1.trans (Set.encard_le_encard fun y hy => ⟨hS hy, ?_⟩)
    simp only [col, decide_eq_true_eq]
    rw [show part C y = X from hS hy, hh]
    exact hy
  | false =>
    refine h2.trans (Set.encard_le_encard fun y hy => ⟨hy.1, ?_⟩)
    simp only [col, decide_eq_false_iff_not]
    rw [show part C y = X from hy.1, hh]
    exact hy.2

/-! ### The relations -/

variable (C)

open Classical in
/-- Two distinct large positions of a cell, when there are two. -/
noncomputable def pos2 (c : Cell φ) : Fin (σ.nargs c.1.1 + 2) × Fin (σ.nargs c.1.1 + 2) :=
  if h : ∃ a ∈ C.largePos c.2, ∃ b ∈ C.largePos c.2, a ≠ b then
    (h.choose, h.choose_spec.2.choose)
  else (0, 0)

variable {C} in
theorem pos2_spec {c : Cell φ} (h2 : 2 ≤ (C.largePos c.2).card) :
    (pos2 C c).1 ∈ C.largePos c.2 ∧ (pos2 C c).2 ∈ C.largePos c.2 ∧
      (pos2 C c).1 ≠ (pos2 C c).2 := by
  classical
  have h : ∃ a ∈ C.largePos c.2, ∃ b ∈ C.largePos c.2, a ≠ b := Finset.one_lt_card.1 h2
  unfold pos2
  rw [dif_pos h]
  exact ⟨h.choose_spec.1, h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2⟩

/-- The hypotheses of Lemma `mod:lem:marginal` for a cell. -/
def MargOK (c : Cell φ) : Prop :=
  C.Valid ∧ C.realized c.2 ∧ 2 ≤ (C.largePos c.2).card ∧ bndSome c (redSign c) ∧
    C.small c = false

/-- The prescribed red values at a position of a cell. -/
def evAt (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) (v : {x : Dom C // part C x = c.2 i}) : ℕ :=
  ((C.prof (elt C v.1)).ev c i : ℕ)

variable {C} in
open Classical in
theorem exists_red {c : Cell φ} (h : MargOK C c) :
    ∃ Red : Set (∀ i, {x : Dom C // part C x = c.2 i}),
      (∀ i, bnd c (redSign c) i → ∀ v, Count.rdeg Red i v = evAt C c i v) ∧
      (∀ i v, (evAt C c i v : ℕ∞) ≤ Count.rdeg Red i v) ∧
      (∀ i v, (cutK φ : ℕ∞) ≤ Count.rdeg Redᶜ i v) := by
  obtain ⟨hV, hr, h2, hb, hsm⟩ := h
  have : ∀ i, Nonempty {x : Dom C // part C x = c.2 i} := fun i => by
    obtain ⟨x, hx⟩ := exists_of_kind hV (hr i)
    exact ⟨⟨x, hx⟩⟩
  have hcard : ∀ i, ENat.card {x : Dom C // part C x = c.2 i} = C.pop (c.2 i) :=
    fun i => (pop_eq C (c.2 i)).symm
  have hX : ∀ i, ENat.card {x : Dom C // part C x = c.2 i} = 1 ∨
      ((H (cutK φ) : ℕ) : ℕ∞) < ENat.card {x : Dom C // part C x = c.2 i} := by
    intro i
    cases hk : C.kind (c.2 i) with
    | none => exact absurd hk (hr i)
    | one => exact Or.inl (encard_one hV hk)
    | many => exact Or.inr (by rw [hcard]; exact hV.many _ hk)
  obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.1 h2
  have hlarge : ∀ i ∈ C.largePos c.2,
      ((H (cutK φ) : ℕ) : ℕ∞) < ENat.card {x : Dom C // part C x = c.2 i} := by
    intro i hi
    rw [hcard]
    exact hV.many _ (Cert.mem_largePos.1 hi)
  set F : Finset (Fin (σ.nargs c.1.1 + 2)) := Finset.univ.filter fun i => bnd c (redSign c) i
    with hF
  have hFne : F.Nonempty := by
    obtain ⟨i, hi⟩ := hb
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hmass : ∀ i, Count.mass (evAt C c i) = C.massSum c i := by
    intro i
    exact mass_eq C (c.2 i) (fun p => (p.ev c i : ℕ))
  obtain ⟨hM, hmi⟩ := hV.mass c hr h2 hb hsm
  obtain ⟨Red, -, hRF, hRO, hRc⟩ := Count.marginal (cutK φ) hX h12 (hlarge i₁ hi₁)
    (hlarge i₂ hi₂) F hFne (evAt C c) (fun i v => Fin.is_le _) (C.MQ c) hM
    (fun i hi => by rw [hmass]; exact (hmi i).2 (Finset.mem_filter.1 hi).2)
    (fun i _ => by rw [hmass]; exact (hmi i).1)
  refine ⟨Red, fun i hi v => hRF i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) v,
    fun i v => ?_, hRc⟩
  by_cases hi : i ∈ F
  · exact (hRF i hi v).ge
  · exact hRO i hi v

open Classical in
/-- The red tuples of a cell given by Lemma `mod:lem:marginal`. -/
noncomputable def RedM (c : Cell φ) : Set (∀ i, {x : Dom C // part C x = c.2 i}) :=
  if h : MargOK C c then (exists_red h).choose else ∅

/-- The red tuples of a cell of case 4. -/
def redSet (c : Cell φ) : Set (Fin (σ.nargs c.1.1 + 2) → Dom C) :=
  if C.small c = true then {b | ∃ t ∈ C.lst c, b = fun i => Sum.inl (t i)}
  else {b | ∃ hb : part C ∘ b = c.2, toDep (part C) c.2 b hb ∈ RedM C c}

open Classical in
/-- Membership of a tuple of the cell `c` in the relation. -/
noncomputable def InRel (c : Cell φ) (b : Fin (σ.nargs c.1.1 + 2) → Dom C) : Prop :=
  if (C.largePos c.2).card = 0 then C.sgn0 c = true
  else if (C.largePos c.2).card = 1 then
    ∀ j ∈ C.largePos c.2, (C.prof (elt C (b j))).bit c = true
  else if bndSome c (redSign c) then (b ∈ redSet C c ↔ redSign c = true)
  else xor (col C (b (pos2 C c).1)) (col C (b (pos2 C c).2)) = true

open Classical in
/-- The model of a certificate. Relation symbols not used by `φ` are empty. -/
noncomputable def model : Model σ (Dom C) where
  rel R := if hR : ∃ (h : ℕ) (ws : List PML.Op) (args : Fin (σ.nargs R + 1) → GFml σ),
      GFml.gdia h R ws args ∈ gsubs φ then {b | InRel C ⟨⟨R, hR⟩, part C ∘ b⟩ b} else ∅
  val P := {x | holds φ (part C x).1 (.prop P)}

variable {C}

theorem mem_rel (c : Cell φ) {b : Fin (σ.nargs c.1.1 + 2) → Dom C} (hb : part C ∘ b = c.2) :
    b ∈ (model C).rel c.1.1 ↔ InRel C c b := by
  have h1 : b ∈ (model C).rel c.1.1 ↔ InRel C ⟨c.1, part C ∘ b⟩ b := by
    simp only [model, c.1.2, dite_true, Set.mem_setOf_eq]
    exact Iff.rfl
  rw [h1, hb]

/-! ### The degrees in every case -/

/-- The tuples of the cell `c` with `x` at position `i` and membership `s`. -/
noncomputable abbrev Dg (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) (s : Bool) (x : Dom C) :
    Set (Fin (σ.nargs c.1.1 + 2) → Dom C) :=
  cellDeg (model C) (part C) c.1.1 c.2 i s x

section Degrees

variable (hV : C.Valid) {c : Cell φ} (hr : C.realized c.2)

include hV hr in
theorem eq_of_one {j : Fin (σ.nargs c.1.1 + 2)} (hj : j ∉ C.largePos c.2)
    {y y' : Dom C} (hy : part C y = c.2 j) (hy' : part C y' = c.2 j) : y = y' := by
  classical
  have hk : C.kind (c.2 j) = .one := by
    rw [Cert.mem_largePos] at hj
    cases hk : C.kind (c.2 j) with
    | none => exact absurd hk (hr j)
    | one => rfl
    | many => exact absurd hk hj
  obtain ⟨v, hv⟩ := unique_of_one hV hk
  rw [(hv y).1 hy, (hv y').1 hy']

include hV hr in
/-- Case 1: the unique tuple. -/
theorem deg_zero (h0 : (C.largePos c.2).card = 0) {i : Fin (σ.nargs c.1.1 + 2)} (s : Bool)
    {x : Dom C} (hx : part C x = c.2 i) :
    (Dg c i s x).encard = if C.sgn0 c = s then 1 else 0 := by
  classical
  have hno : ∀ j, j ∉ C.largePos c.2 := by
    intro j
    rw [Finset.card_eq_zero.1 h0]
    exact Finset.notMem_empty j
  have hpick : ∀ j, ∃ y, part C y = c.2 j := fun j => exists_of_kind hV (hr j)
  choose v hv using hpick
  have hcell : ∀ b : Fin (σ.nargs c.1.1 + 2) → Dom C, part C ∘ b = c.2 → b = v :=
    fun b hb => funext fun j => eq_of_one hV hr (hno j) (congrFun hb j) (hv j)
  have hvc : part C ∘ v = c.2 := funext hv
  have hxv : x = v i := eq_of_one hV hr (hno i) hx (hv i)
  have hrel : InRel C c v ↔ C.sgn0 c = true := by
    simp only [InRel, h0, ite_true]
  by_cases hs : C.sgn0 c = s
  · rw [ite_eq_left hs, Set.encard_eq_one]
    refine ⟨v, Set.ext fun b => ⟨fun hb => hcell b hb.1, ?_⟩⟩
    rintro rfl
    refine ⟨hvc, hxv.symm, ?_⟩
    rw [mem_rel c hvc, hrel, hs]
  · rw [ite_eq_right hs, Set.encard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun b hb => ?_
    obtain ⟨hb1, -, hb3⟩ := hb
    have := hcell b hb1
    subst this
    rw [mem_rel c hvc, hrel] at hb3
    exact hs (Bool.eq_iff_iff.2 hb3)

include hV hr in
/-- Case 2 at the large position: the tuple through `x`. -/
theorem deg_one_large (h1 : (C.largePos c.2).card = 1) {i : Fin (σ.nargs c.1.1 + 2)}
    (hi : i ∈ C.largePos c.2) (s : Bool) {x : Dom C} (hx : part C x = c.2 i) :
    (Dg c i s x).encard = if (C.prof (elt C x)).bit c = s then 1 else 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 h1
  have hii : i = i₀ := Finset.mem_singleton.1 (hi₀ ▸ hi)
  subst hii
  have hno : ∀ j, j ≠ i → j ∉ C.largePos c.2 := by
    intro j hj
    rw [hi₀]
    simpa using hj
  have hpick : ∀ j, ∃ y, part C y = c.2 j := fun j => exists_of_kind hV (hr j)
  choose v hv using hpick
  set b₀ := Function.update v i x with hb₀
  have hb₀c : part C ∘ b₀ = c.2 := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hb₀, hx]
    · simp [hb₀, hj, hv j]
  have hcell : ∀ b : Fin (σ.nargs c.1.1 + 2) → Dom C, part C ∘ b = c.2 → b i = x → b = b₀ := by
    intro b hb hbi
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hb₀, hbi]
    · rw [hb₀, Function.update_of_ne hj]
      exact eq_of_one hV hr (hno j hj) (congrFun hb j) (hv j)
  have hrel : InRel C c b₀ ↔ (C.prof (elt C x)).bit c = true := by
    simp only [InRel, hi₀, Finset.mem_singleton, forall_eq]
    simp [hb₀]
  by_cases hs : (C.prof (elt C x)).bit c = s
  · rw [ite_eq_left hs, Set.encard_eq_one]
    refine ⟨b₀, Set.ext fun b => ⟨fun hb => hcell b hb.1 hb.2.1, ?_⟩⟩
    rintro rfl
    refine ⟨hb₀c, by simp [hb₀], ?_⟩
    rw [mem_rel c hb₀c, hrel, hs]
  · rw [ite_eq_right hs, Set.encard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun b hb => ?_
    obtain ⟨hb1, hb2, hb3⟩ := hb
    have := hcell b hb1 hb2
    subst this
    rw [mem_rel c hb₀c, hrel] at hb3
    exact hs (Bool.eq_iff_iff.2 hb3)

include hV hr in
/-- Case 2 at a singleton position: the population choosing the sign. -/
theorem deg_one_single (h1 : (C.largePos c.2).card = 1) {i : Fin (σ.nargs c.1.1 + 2)}
    (hi : i ∉ C.largePos c.2) (s : Bool) {x : Dom C} (hx : part C x = c.2 i) :
    (Dg c i s x).encard = ∑ j ∈ C.largePos c.2, C.popSign c s (c.2 j) := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 h1
  rw [hi₀, Finset.sum_singleton, popSign_eq]
  have hne : i ≠ i₀ := by
    intro h
    subst h
    exact hi (by rw [hi₀]; exact Finset.mem_singleton_self _)
  have hno : ∀ j, j ≠ i₀ → j ∉ C.largePos c.2 := by
    intro j hj
    rw [hi₀]
    simpa using hj
  have hpick : ∀ j, ∃ y, part C y = c.2 j := fun j => exists_of_kind hV (hr j)
  choose v hv using hpick
  have hxv : x = v i := eq_of_one hV hr (hno i hne) hx (hv i)
  have hupd : ∀ y, part C y = c.2 i₀ → part C ∘ Function.update v i₀ y = c.2 := by
    intro y hy
    funext j
    by_cases hj : j = i₀
    · subst hj
      simp [hy]
    · simp [hj, hv j]
  have hrel : ∀ y, part C y = c.2 i₀ →
      (InRel C c (Function.update v i₀ y) ↔ (C.prof (elt C y)).bit c = true) := by
    intro y _
    simp only [InRel, hi₀, Finset.mem_singleton, forall_eq]
    simp
  have hset : Dg c i s x = (fun y => Function.update v i₀ y) ''
      {y | part C y = c.2 i₀ ∧ (C.prof (elt C y)).bit c = s} := by
    ext b
    constructor
    · rintro ⟨hb1, hb2, hb3⟩
      have hb : b = Function.update v i₀ (b i₀) := by
        funext j
        by_cases hj : j = i₀
        · subst hj
          simp
        · rw [Function.update_of_ne hj]
          exact eq_of_one hV hr (hno j hj) (congrFun hb1 j) (hv j)
      refine ⟨b i₀, ⟨congrFun hb1 i₀, ?_⟩, hb.symm⟩
      have h3 := hb3
      rw [mem_rel c hb1] at h3
      rw [hb] at h3
      rw [hrel _ (congrFun hb1 i₀)] at h3
      exact Bool.eq_iff_iff.2 h3
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨hupd y hy1, ?_, ?_⟩
      · show Function.update v i₀ y i = x
        rw [Function.update_of_ne hne, hxv]
      · rw [mem_rel c (hupd y hy1), hrel y hy1, hy2]
  rw [hset, Set.InjOn.encard_image]
  intro y _ y' _ h
  have := congrFun h i₀
  simpa using this

/-- The fibre of a cell at `x`. -/
theorem fiber_big (hV : C.Valid) {c : Cell φ} (hr : C.realized c.2)
    (h2 : 2 ≤ (C.largePos c.2).card) {i : Fin (σ.nargs c.1.1 + 2)} {x : Dom C}
    (hx : part C x = c.2 i) (t : Bool) :
    ∃ j, j ≠ i ∧ C.kind (c.2 j) = .many ∧ ∃ b₀ : Fin (σ.nargs c.1.1 + 2) → Dom C,
      part C ∘ b₀ = c.2 ∧ b₀ i = x ∧ (cutK φ : ℕ∞) ≤ {y | part C y = c.2 j ∧ col C y = t}.encard
        ∧ ((H (cutK φ) : ℕ) : ℕ∞) < {y | part C y = c.2 j}.encard := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have : ∃ j ∈ C.largePos c.2, j ≠ i := by
    by_cases hai : a = i
    · exact ⟨b, hb, fun h => hab (hai.trans h.symm)⟩
    · exact ⟨a, ha, hai⟩
  obtain ⟨j, hj, hji⟩ := this
  have hjm : C.kind (c.2 j) = .many := Cert.mem_largePos.1 hj
  have hpick : ∀ k, ∃ y, part C y = c.2 k := fun k => exists_of_kind hV (hr k)
  choose v hv using hpick
  refine ⟨j, hji, hjm, Function.update v i x, ?_, by simp, col_spec hV hjm t, ?_⟩
  · funext k
    by_cases hk : k = i
    · subst hk
      simp [hx]
    · simp [hk, hv k]
  · rw [← pop_eq]
    exact hV.many _ hjm

theorem iff_iff_self (P : Prop) (r : Bool) : ((P ↔ r = true) ↔ r = true) ↔ P := by
  cases r <;> simp

theorem iff_iff_not (P : Prop) (r : Bool) : ((P ↔ r = true) ↔ (!r) = true) ↔ ¬ P := by
  cases r <;> simp

theorem inRel_red {c : Cell φ} (h2 : 2 ≤ (C.largePos c.2).card) (hred : bndSome c (redSign c))
    (b : Fin (σ.nargs c.1.1 + 2) → Dom C) : InRel C c b ↔ (b ∈ redSet C c ↔ redSign c = true) := by
  classical
  have h0 : (C.largePos c.2).card ≠ 0 := by omega
  have h1 : (C.largePos c.2).card ≠ 1 := by omega
  simp only [InRel, h0, h1, hred, ite_false, ite_true]

theorem inRel_par {c : Cell φ} (h2 : 2 ≤ (C.largePos c.2).card) (hno : ¬ bndSome c (redSign c))
    (b : Fin (σ.nargs c.1.1 + 2) → Dom C) :
    InRel C c b ↔ xor (col C (b (pos2 C c).1)) (col C (b (pos2 C c).2)) = true := by
  classical
  have h0 : (C.largePos c.2).card ≠ 0 := by omega
  have h1 : (C.largePos c.2).card ≠ 1 := by omega
  simp only [InRel, h0, h1, hno, ite_false]

theorem dg_red {c : Cell φ} (h2 : 2 ≤ (C.largePos c.2).card) (hred : bndSome c (redSign c))
    (i : Fin (σ.nargs c.1.1 + 2)) (x : Dom C) :
    Dg c i (redSign c) x = {b | part C ∘ b = c.2 ∧ b i = x ∧ b ∈ redSet C c} := by
  ext b
  simp only [Dg, cellDeg, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hb1, hb2, hb3⟩
    rw [mem_rel c hb1, inRel_red h2 hred, iff_iff_self] at hb3
    exact ⟨hb1, hb2, hb3⟩
  · rintro ⟨hb1, hb2, hb3⟩
    refine ⟨hb1, hb2, ?_⟩
    rw [mem_rel c hb1, inRel_red h2 hred, iff_iff_self]
    exact hb3

theorem dg_blue {c : Cell φ} (h2 : 2 ≤ (C.largePos c.2).card) (hred : bndSome c (redSign c))
    (i : Fin (σ.nargs c.1.1 + 2)) (x : Dom C) :
    Dg c i (!redSign c) x = {b | part C ∘ b = c.2 ∧ b i = x ∧ b ∉ redSet C c} := by
  ext b
  simp only [Dg, cellDeg, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hb1, hb2, hb3⟩
    rw [mem_rel c hb1, inRel_red h2 hred, iff_iff_not] at hb3
    exact ⟨hb1, hb2, hb3⟩
  · rintro ⟨hb1, hb2, hb3⟩
    refine ⟨hb1, hb2, ?_⟩
    rw [mem_rel c hb1, inRel_red h2 hred, iff_iff_not]
    exact hb3

include hV in
/-- Case 4, listed red tuples: the red degree is the number of listed tuples. -/
theorem deg_red_small {c : Cell φ} (h2 : 2 ≤ (C.largePos c.2).card)
    (hred : bndSome c (redSign c)) (hsm : C.small c = true) (i : Fin (σ.nargs c.1.1 + 2))
    (x : Dom C) : (Dg c i (redSign c) x).encard = C.lcount c i (elt C x) := by
  classical
  rw [dg_red h2 hred]
  have hset : {b | part C ∘ b = c.2 ∧ b i = x ∧ b ∈ redSet C c} =
      (fun (t : Fin (σ.nargs c.1.1 + 2) → Fin C.dn) (j : Fin (σ.nargs c.1.1 + 2)) =>
        (Sum.inl (t j) : Dom C)) ''
        (↑((C.lst c).filter fun t => (Sum.inl (t i) : Dom C) = x) :
          Set (Fin (σ.nargs c.1.1 + 2) → Fin C.dn)) := by
    ext b
    simp only [redSet, hsm, ite_true, Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter]
    constructor
    · rintro ⟨-, hbi, t, ht, rfl⟩
      exact ⟨t, ⟨ht, hbi⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hti⟩, rfl⟩
      exact ⟨funext fun j => hV.lst_part c t ht j, hti, t, ht, rfl⟩
  have hinj : Set.InjOn (fun (t : Fin (σ.nargs c.1.1 + 2) → Fin C.dn)
      (j : Fin (σ.nargs c.1.1 + 2)) => (Sum.inl (t j) : Dom C))
      (↑((C.lst c).filter fun t => (Sum.inl (t i) : Dom C) = x) :
        Set (Fin (σ.nargs c.1.1 + 2) → Fin C.dn)) := by
    intro t _ t' _ h
    funext j
    exact Sum.inl_injective (congrFun h j)
  rw [hset, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
  cases x with
  | inl d =>
    simp only [elt, Cert.lcount, Sum.inl.injEq]
  | inr q =>
    simp [elt, Cert.lcount]

theorem dg_red_large {c : Cell φ} (h2 : 2 ≤ (C.largePos c.2).card)
    (hred : bndSome c (redSign c)) (hsm : C.small c = false) (i : Fin (σ.nargs c.1.1 + 2))
    {x : Dom C} (hx : part C x = c.2 i) :
    (Dg c i (redSign c) x).encard = Count.rdeg (RedM C c) i ⟨x, hx⟩ := by
  rw [dg_red h2 hred, Count.rdeg, ← encard_bridge (part C) c.2
    (fun t => t ∈ RedM C c ∧ t i = ⟨x, hx⟩)]
  congr 1
  ext b
  simp only [redSet, hsm, Bool.false_eq_true, ite_false, Set.mem_setOf_eq]
  constructor
  · rintro ⟨-, hbi, hb, hR⟩
    exact ⟨hb, hR, Subtype.ext hbi⟩
  · rintro ⟨hb, hR, hbi⟩
    exact ⟨hb, congrArg Subtype.val hbi, hb, hR⟩

theorem dg_blue_large {c : Cell φ} (h2 : 2 ≤ (C.largePos c.2).card)
    (hred : bndSome c (redSign c)) (hsm : C.small c = false) (i : Fin (σ.nargs c.1.1 + 2))
    {x : Dom C} (hx : part C x = c.2 i) :
    (Dg c i (!redSign c) x).encard = Count.rdeg (RedM C c)ᶜ i ⟨x, hx⟩ := by
  rw [dg_blue h2 hred, Count.rdeg, ← encard_bridge (part C) c.2
    (fun t => t ∈ (RedM C c)ᶜ ∧ t i = ⟨x, hx⟩)]
  congr 1
  ext b
  simp only [redSet, hsm, Bool.false_eq_true, ite_false, Set.mem_setOf_eq, Set.mem_compl_iff,
    not_exists]
  constructor
  · rintro ⟨hb, hbi, hR⟩
    exact ⟨hb, hR hb, Subtype.ext hbi⟩
  · rintro ⟨hb, hR, hbi⟩
    exact ⟨hb, congrArg Subtype.val hbi, fun _ => hR⟩

include hV in
theorem margOK {c : Cell φ} (hr : C.realized c.2) (h2 : 2 ≤ (C.largePos c.2).card)
    (hred : bndSome c (redSign c)) (hsm : C.small c = false) : MargOK C c :=
  ⟨hV, hr, h2, hred, hsm⟩

theorem redM_eq {c : Cell φ} (h : MargOK C c) : RedM C c = (exists_red h).choose := by
  classical
  unfold RedM
  rw [dif_pos h]

include hV in
/-- Case 4, large red total: the red degree is the prescribed value at bounded positions and at
least that value elsewhere. -/
theorem deg_red_large {c : Cell φ} (hr : C.realized c.2) (h2 : 2 ≤ (C.largePos c.2).card)
    (hred : bndSome c (redSign c)) (hsm : C.small c = false) (i : Fin (σ.nargs c.1.1 + 2))
    {x : Dom C} (hx : part C x = c.2 i) :
    (((C.prof (elt C x)).ev c i : ℕ) : ℕ∞) ≤ (Dg c i (redSign c) x).encard ∧
      (bnd c (redSign c) i →
        (((C.prof (elt C x)).ev c i : ℕ) : ℕ∞) = (Dg c i (redSign c) x).encard) := by
  have hM := margOK hV hr h2 hred hsm
  obtain ⟨hF, hO, -⟩ := (exists_red hM).choose_spec
  rw [dg_red_large h2 hred hsm i hx, redM_eq hM]
  exact ⟨hO i ⟨x, hx⟩, fun hb => (hF i hb ⟨x, hx⟩).symm⟩

include hV in
/-- Case 4, large red total: every blue degree is at least `K`. -/
theorem deg_blue_large {c : Cell φ} (hr : C.realized c.2) (h2 : 2 ≤ (C.largePos c.2).card)
    (hred : bndSome c (redSign c)) (hsm : C.small c = false) (i : Fin (σ.nargs c.1.1 + 2))
    {x : Dom C} (hx : part C x = c.2 i) :
    (cutK φ : ℕ∞) ≤ (Dg c i (!redSign c) x).encard := by
  have hM := margOK hV hr h2 hred hsm
  obtain ⟨-, -, hc⟩ := (exists_red hM).choose_spec
  rw [dg_blue_large h2 hred hsm i hx, redM_eq hM]
  exact hc i ⟨x, hx⟩

include hV in
/-- Case 4, listed red tuples: every blue degree is at least `K`. -/
theorem deg_blue_small {c : Cell φ} (hr : C.realized c.2) (h2 : 2 ≤ (C.largePos c.2).card)
    (hred : bndSome c (redSign c)) (hsm : C.small c = true) (i : Fin (σ.nargs c.1.1 + 2))
    {x : Dom C} (hx : part C x = c.2 i) :
    (cutK φ : ℕ∞) ≤ (Dg c i (!redSign c) x).encard := by
  classical
  rw [dg_blue h2 hred]
  obtain ⟨j, hji, -, b₀, hb₀, hb₀i, -, hbig⟩ := fiber_big hV hr h2 hx true
  set Fb := {b : Fin (σ.nargs c.1.1 + 2) → Dom C | part C ∘ b = c.2 ∧ b i = x} with hFb
  have hFbig : ((H (cutK φ) : ℕ) : ℕ∞) < Fb.encard := by
    refine hbig.trans_le (encard_le_of_update b₀ j _ Fb fun y hy => ⟨?_, ?_⟩)
    · funext k
      by_cases hk : k = j
      · subst hk
        simpa using hy
      · simpa [hk] using congrFun hb₀ k
    · rw [Function.update_of_ne (Ne.symm hji)]
      exact hb₀i
  have hred' : (redSet C c).encard ≤ B (cutK φ) := by
    have : redSet C c = (fun (t : Fin (σ.nargs c.1.1 + 2) → Fin C.dn)
        (j : Fin (σ.nargs c.1.1 + 2)) => (Sum.inl (t j) : Dom C)) ''
        (↑(C.lst c) : Set (Fin (σ.nargs c.1.1 + 2) → Fin C.dn)) := by
      ext b
      simp only [redSet, hsm, ite_true, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, rfl⟩
    rw [this]
    refine (Set.encard_image_le _ _).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hV.lst_card c
  have hsplit := Set.encard_le_encard_sdiff_add_encard Fb (redSet C c)
  have hDF : Fb \ redSet C c = {b | part C ∘ b = c.2 ∧ b i = x ∧ b ∉ redSet C c} := by
    ext b
    simp only [hFb, Set.mem_sdiff, Set.mem_setOf_eq, and_assoc]
  rw [hDF] at hsplit
  by_contra hlt
  push_neg at hlt
  have hKB : cutK φ + B (cutK φ) ≤ H (cutK φ) := by
    unfold Count.B Count.H
    nlinarith
  have : Fb.encard < ((H (cutK φ) : ℕ) : ℕ∞) := by
    calc Fb.encard ≤ _ := hsplit
      _ < (cutK φ : ℕ∞) + (B (cutK φ) : ℕ∞) := by
          exact ENat.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hred')
            hlt hred'
      _ ≤ ((H (cutK φ) : ℕ) : ℕ∞) := by exact_mod_cast hKB
  exact absurd hFbig (not_lt.2 this.le)

include hV in
/-- Case 3: both degrees are at least `K`. -/
theorem deg_par {c : Cell φ} (hr : C.realized c.2) (h2 : 2 ≤ (C.largePos c.2).card)
    (hno : ¬ bndSome c (redSign c)) (i : Fin (σ.nargs c.1.1 + 2)) (s : Bool) {x : Dom C}
    (hx : part C x = c.2 i) : (cutK φ : ℕ∞) ≤ (Dg c i s x).encard := by
  classical
  obtain ⟨hp1, hp2, hp12⟩ := pos2_spec (C := C) h2
  have hpick : ∀ k, ∃ y, part C y = c.2 k := fun k => exists_of_kind hV (hr k)
  choose v hv using hpick
  set b₀ := Function.update v i x with hb₀
  have hb₀c : ∀ (j : Fin (σ.nargs c.1.1 + 2)) (y : Dom C), part C y = c.2 j →
      part C ∘ Function.update b₀ j y = c.2 := by
    intro j y hy
    funext k
    by_cases hk : k = j
    · subst hk
      simpa using hy
    · simp only [Function.comp_apply, Function.update_of_ne hk, hb₀]
      by_cases hki : k = i
      · subst hki
        simpa using hx
      · simpa [hki] using hv k
  have hgen : ∀ j, j ≠ i → j ∈ C.largePos c.2 → ∀ t : Bool,
      (∀ y, col C y = t → xor (col C (Function.update b₀ j y (pos2 C c).1))
        (col C (Function.update b₀ j y (pos2 C c).2)) = s) →
      (cutK φ : ℕ∞) ≤ (Dg c i s x).encard := by
    intro j hji hj t ht
    refine (col_spec hV (Cert.mem_largePos.1 hj) t).trans
      (encard_le_of_update b₀ j _ _ fun y hy => ⟨hb₀c j y hy.1, ?_, ?_⟩)
    · rw [Function.update_of_ne (Ne.symm hji), hb₀]
      simp
    · rw [mem_rel c (hb₀c j y hy.1), inRel_par h2 hno, ht y hy.2]
  by_cases hi1 : (pos2 C c).1 = i
  · refine hgen (pos2 C c).2 (fun h => hp12 (hi1.trans h.symm)) hp2
      (xor (col C (b₀ (pos2 C c).1)) s) fun y hy => ?_
    rw [Function.update_of_ne hp12, Function.update_self, hy]
    cases col C (b₀ (pos2 C c).1) <;> cases s <;> rfl
  · refine hgen (pos2 C c).1 hi1 hp1 (xor s (col C (b₀ (pos2 C c).2))) fun y hy => ?_
    rw [Function.update_self, Function.update_of_ne (Ne.symm hp12), hy]
    cases col C (b₀ (pos2 C c).2) <;> cases s <;> rfl

end Degrees

/-! ### Credits against degrees -/

/-- Every credit is at most the actual number of tuples, with equality where the sign is
bounded. -/
theorem credit_le (hV : C.Valid) (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) (s : Bool)
    (x : Dom C) (hx : part C x = c.2 i) :
    C.credit c i s (elt C x) ≤ (Dg c i s x).encard ∧
      (bnd c s i → C.credit c i s (elt C x) = (Dg c i s x).encard) := by
  by_cases hr : C.realized c.2
  swap
  · have hD : Dg c i s x = ∅ := by
      ext b
      simp only [Dg, cellDeg, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hb
      exact absurd (fun j => by rw [← congrFun hb j]; exact kind_part hV (b j)) hr
    rw [hD, Set.encard_empty, Cert.credit_unreal hr]
    exact ⟨le_rfl, fun _ => rfl⟩
  by_cases h0 : (C.largePos c.2).card = 0
  · rw [Cert.credit_zero hr h0, deg_zero hV hr h0 s hx]
    exact ⟨le_rfl, fun _ => rfl⟩
  by_cases h1 : (C.largePos c.2).card = 1
  · by_cases hi : i ∈ C.largePos c.2
    · rw [Cert.credit_one_large hr h1 hi, deg_one_large hV hr h1 hi s hx]
      exact ⟨le_rfl, fun _ => rfl⟩
    · rw [Cert.credit_one_single hr h1 hi, deg_one_single hV hr h1 hi s hx]
      exact ⟨le_rfl, fun _ => rfl⟩
  have h2 : 2 ≤ (C.largePos c.2).card := by omega
  by_cases hs : s = redSign c ∧ bndSome c s
  · obtain ⟨rfl, hb⟩ := hs
    cases hsm : C.small c with
    | false =>
      rw [Cert.credit_red_large hr h2 ⟨rfl, hb⟩ hsm]
      exact deg_red_large hV hr h2 hb hsm i hx
    | true =>
      rw [Cert.credit_red_small hr h2 ⟨rfl, hb⟩ hsm, deg_red_small hV h2 hb hsm i x]
      exact ⟨le_rfl, fun _ => rfl⟩
  · rw [Cert.credit_blue hr h2 hs]
    refine ⟨?_, fun hb => absurd (red_of_bnd hb (hV.polar c hr h2)) hs⟩
    by_cases hred : bndSome c (redSign c)
    · have hs' : s = !redSign c := by
        cases s <;> cases h : redSign c <;> simp_all
      subst hs'
      cases hsm : C.small c with
      | false => exact deg_blue_large hV hr h2 hred hsm i hx
      | true => exact deg_blue_small hV hr h2 hred hsm i hx
    · exact deg_par hV hr h2 hred i s hx

/-! ### The truth lemma and soundness -/

/-- **Truth lemma.** In the model of a valid certificate every element satisfies exactly the
listed subformulas of the type of its part. -/
theorem sat_iff (hV : C.Valid) :
    ∀ ψ ∈ gsubs φ, ∀ x, ψ.Sat (model C) x ↔ holds φ (part C x).1 ψ := by
  refine truth_of_counts (model C) (part C) Prod.fst (fun x => hV.cons _ (kind_part hV x))
    (fun P x _ => Iff.rfl) ?_
  intro h R ws args hm x
  obtain ⟨htrue, hfalse⟩ := hV.truth (elt C x) (live_elt x) h R ws args hm
  have key : ∀ Q ∈ matching Prod.fst R ws args (part C x),
      C.credit ⟨⟨R, h, ws, args, hm⟩, Q⟩ ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) (elt C x) ≤
        (cellDeg (model C) (part C) R Q ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) x).encard ∧
      (bnd (⟨⟨R, h, ws, args, hm⟩, Q⟩ : Cell φ) (!wneg ws) ((wperm (σ.nargs R) ws).symm 0) →
        C.credit ⟨⟨R, h, ws, args, hm⟩, Q⟩ ((wperm (σ.nargs R) ws).symm 0) (!wneg ws)
          (elt C x) =
        (cellDeg (model C) (part C) R Q ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) x).encard) := by
    intro Q hQ
    have hQ0 : Q ((wperm (σ.nargs R) ws).symm 0) = part C x := by
      simp only [matching, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      exact hQ.1
    exact credit_le hV ⟨⟨R, h, ws, args, hm⟩, Q⟩ _ _ x hQ0.symm
  constructor
  · intro hh
    exact (htrue hh).trans (Finset.sum_le_sum fun Q hQ => (key Q hQ).1)
  · intro hle
    by_contra hh
    have heq : C.csum (elt C x) h R ws args hm = ∑ Q ∈ matching Prod.fst R ws args (part C x),
        (cellDeg (model C) (part C) R Q ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) x).encard :=
      Finset.sum_congr rfl fun Q hQ => (key Q hQ).2 (bnd_of_false hm hh hQ)
    have := hfalse hh
    rw [heq] at this
    exact absurd hle (not_le.2 this)

/-- **Soundness.** A formula with a valid certificate is satisfiable. -/
theorem sound (hV : C.Valid) : GSatisfiable.{u} φ := by
  obtain ⟨X, hX, hφ⟩ := hV.root
  obtain ⟨x, hx⟩ := exists_of_kind hV hX
  have : Nonempty (Dom C) := ⟨x⟩
  refine gsat_ulift (model C) φ x ((sat_iff hV φ (self_mem_gsubs φ) x).2 ?_)
  rw [hx]
  exact hφ

end Sound

end CountUp

end PBML

end OpenProblems