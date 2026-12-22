import OpenProblems.PBML.CountSound

/-!
# Completeness of the certificates for graded `PML(p, s, ¬)`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:count`, upper bound,
§"Why these checks suffice", completeness: from a model of the input we read off a valid
certificate (`Cert.Valid`, `CountCert.lean`).

The model is arbitrary (any cardinality): all counts are cardinals in `ℕ ∪ {∞}` (`Set.encard`),
so no Löwenheim–Skolem step is needed.

* A Boolean type with at most `H` elements is split into singleton parts (an injection into the
  indices `< H + 1`), a larger type forms one part.
* The distinguished elements are the elements of the singleton parts and the endpoints of the red
  tuples of every case-4 cell with at most `B` red tuples.
* The profile of an element records its part, its case-2 bits (the sign of the tuple through it
  at the large position) and its red degrees truncated at `K`.
* The multiplicity of a profile is the number of undistinguished elements with that profile.

The rejection of cells with two bounded signs is Lemma `mod:lem:polar` (`Count.polar_H`). The
mass relation `(mod:eq:mass)` holds because red degrees at bounded positions are below `K`, so
the truncation is exact there (`encard_eq_mass`). Credits are at least the actual degrees
truncated at `K` and exact where the sign is bounded (`credit_ge`), which gives the truth checks.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model)

namespace CountUp

open Count (H B)

variable {σ : Sig}

/-! ### Counting tools -/

namespace Cert

variable {φ : GFml σ} {C : Cert φ}

theorem dcount_eq_zero_of {X : Part φ} (h : ∀ d, (C.dprof d).part ≠ X) : C.dcount X = 0 := by
  classical
  unfold Cert.dcount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d _
  exact h d

theorem dcount_eq_one_of {X : Part φ} (d₀ : Fin C.dn)
    (h : ∀ d, (C.dprof d).part = X ↔ d = d₀) : C.dcount X = 1 := by
  classical
  unfold Cert.dcount
  rw [Finset.card_eq_one]
  refine ⟨d₀, ?_⟩
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact h d

end Cert

section Fibers

variable {φ : GFml σ} (C : Cert φ) {W : Type*} (desc : W → C.Elt)
  (hfib : ∀ e, {x | desc x = e}.encard = C.wt e)
include hfib

open Classical in
theorem fib_pred (f : C.Elt → Prop) :
    {x | f (desc x)}.encard = ∑ e, if f e then C.wt e else 0 := by
  rw [encard_eq_sum_fibers desc]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : f e
  · have : {x | f (desc x)} ∩ {x | desc x = e} = {x | desc x = e} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_iff_right_iff_imp]
      intro hx
      rw [hx]
      exact he
    rw [this, hfib, ite_eq_left he]
  · have : {x | f (desc x)} ∩ {x | desc x = e} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx hx'
      rw [hx'] at hx
      exact he hx
    rw [this, Set.encard_empty, ite_eq_right he]

open Classical in
theorem fib_prof (Pp : Profile φ → Prop) :
    {x | Pp (C.prof (desc x))}.encard = C.esum fun p => if Pp p then 1 else 0 := by
  rw [fib_pred C desc hfib (fun e => Pp (C.prof e)), Cert.esum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

open Classical in
theorem fib_mass (X : Part φ) (g : Profile φ → ℕ) :
    Count.mass (fun x => if (C.prof (desc x)).part = X then g (C.prof (desc x)) else 0) =
      C.esum fun p => if p.part = X then g p else 0 := by
  rw [mass_factor desc (fun e => if (C.prof e).part = X then g (C.prof e) else 0), Cert.esum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hfib, mul_comm]

end Fibers

/-- **Handshake.** If every fibre of `f` on `S` is finite with `n v` elements, then `S` has
`∑ᵥ n v` elements. -/
theorem encard_eq_mass {α β : Type*} (S : Set α) (f : α → β) (n : β → ℕ)
    (hn : ∀ v, {a | a ∈ S ∧ f a = v}.encard = n v) : S.encard = Count.mass n := by
  have e1 : S ≃ Σ v : β, {a // a ∈ S ∧ f a = v} :=
    { toFun := fun a => ⟨f a.1, a.1, a.2, rfl⟩
      invFun := fun q => ⟨q.2.1, q.2.2.1⟩
      left_inv := fun a => rfl
      right_inv := by
        rintro ⟨v, a, ha, rfl⟩
        rfl }
  have e2 : ∀ v, {a // a ∈ S ∧ f a = v} ≃ Fin (n v) := by
    intro v
    have hfin : {a | a ∈ S ∧ f a = v}.Finite := Set.finite_of_encard_eq_coe (hn v)
    have : Finite {a // a ∈ S ∧ f a = v} := hfin.to_subtype
    refine Finite.equivFinOfCardEq ?_
    have h1 : (Nat.card {a // a ∈ S ∧ f a = v} : ℕ∞) = n v := by
      rw [← hn v, ← ENat.card_eq_coe_natCard]
      rfl
    exact_mod_cast h1
  have e3 : Count.stubs n ≃ Σ v : β, Fin (n v) :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun q => ⟨(q.1, q.2), q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  rw [Count.mass, Set.encard, Set.encard]
  exact ENat.card_congr (e1.trans ((Equiv.sigmaCongrRight e2).trans e3.symm))

/-- Truncation at `K` commutes with finite sums from below. -/
theorem min_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℕ∞) (K : ℕ∞) :
    min K (∑ i ∈ s, a i) ≤ ∑ i ∈ s, min K (a i) := by
  by_cases h : ∃ i ∈ s, K ≤ a i
  · obtain ⟨i, hi, hK⟩ := h
    calc min K (∑ i ∈ s, a i) ≤ K := min_le_left _ _
      _ = min K (a i) := (min_eq_left hK).symm
      _ ≤ ∑ i ∈ s, min K (a i) :=
        Finset.single_le_sum (f := fun i => min K (a i)) (fun _ _ => zero_le) hi
  · push_neg at h
    calc min K (∑ i ∈ s, a i) ≤ ∑ i ∈ s, a i := min_le_right _ _
      _ = ∑ i ∈ s, min K (a i) :=
        Finset.sum_congr rfl fun i hi => (min_eq_right (h i hi).le).symm

/-- Truncation of a cardinal at `K`. -/
noncomputable def tr (K : ℕ) (a : ℕ∞) : Fin (K + 1) :=
  ⟨if (K : ℕ∞) ≤ a then K else a.toNat, by
    split_ifs with h
    · omega
    · exact Nat.lt_succ_of_le (ENat.toNat_le_of_le_natCast (not_le.1 h).le)⟩

theorem tr_spec (K : ℕ) (a : ℕ∞) : (((tr K a : ℕ) : ℕ∞)) = min (K : ℕ∞) a := by
  unfold tr
  split_ifs with h
  · exact (min_eq_left h).symm
  · have hlt := not_le.1 h
    rw [min_eq_right hlt.le]
    exact ENat.natCast_toNat (ne_top_of_lt hlt)

namespace Complete

variable (φ : GFml σ) {W : Type u} (M : Model σ W)

/-! ### Parts -/

/-- The elements of a Boolean type. -/
def cls (t : GType φ) : Set W := {x | gtp φ M x = t}

/-- A Boolean type with more than `H` elements. -/
def big (t : GType φ) : Prop := ((H (cutK φ) : ℕ) : ℕ∞) < (cls φ M t).encard

theorem exists_inj (t : GType φ) :
    ∃ f : W → Fin (H (cutK φ) + 1), ¬ big φ M t → Set.InjOn f (cls φ M t) := by
  classical
  by_cases hb : big φ M t
  · exact ⟨fun _ => 0, fun h => absurd hb h⟩
  · have hle : (cls φ M t).encard ≤ H (cutK φ) := not_lt.1 hb
    have hfin : (cls φ M t).Finite := Set.finite_of_encard_le_coe hle
    have hcard : hfin.toFinset.card ≤ H (cutK φ) := by
      rw [hfin.encard_eq_coe_toFinset_card] at hle
      exact_mod_cast hle
    refine ⟨fun x => if hx : x ∈ hfin.toFinset then
      Fin.castLE (by omega) (hfin.toFinset.equivFin ⟨x, hx⟩) else 0, fun _ => ?_⟩
    intro x hx y hy hxy
    have hx' : x ∈ hfin.toFinset := hfin.mem_toFinset.2 hx
    have hy' : y ∈ hfin.toFinset := hfin.mem_toFinset.2 hy
    simp only [hx', hy', dite_true] at hxy
    have := hfin.toFinset.equivFin.injective (Fin.castLE_injective _ hxy)
    exact congrArg Subtype.val this

/-- An injection of each small type into the indices. -/
noncomputable def inj (t : GType φ) : W → Fin (H (cutK φ) + 1) := (exists_inj φ M t).choose

open Classical in
/-- The index of an element within its part. -/
noncomputable def idx (x : W) : Fin (H (cutK φ) + 1) :=
  if big φ M (gtp φ M x) then 0 else inj φ M (gtp φ M x) x

/-- The part of an element. -/
noncomputable def part (x : W) : Part φ := (gtp φ M x, idx φ M x)

theorem eq_of_part {x y : W} (h : part φ M x = part φ M y) (hs : ¬ big φ M (gtp φ M x)) :
    x = y := by
  classical
  have h1 : gtp φ M x = gtp φ M y := congrArg Prod.fst h
  have h2 : idx φ M x = idx φ M y := congrArg Prod.snd h
  have hs' : ¬ big φ M (gtp φ M y) := h1 ▸ hs
  simp only [idx, hs, hs', ite_false] at h2
  rw [← h1] at h2
  exact (exists_inj φ M (gtp φ M x)).choose_spec hs rfl (show gtp φ M y = gtp φ M x from h1.symm)
    h2

theorem part_eq_iff_of_big {x y : W} (hb : big φ M (gtp φ M x)) :
    part φ M y = part φ M x ↔ gtp φ M y = gtp φ M x := by
  classical
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    have hb' : big φ M (gtp φ M y) := h ▸ hb
    simp only [part, idx, hb, hb', ite_true, h]

theorem encard_part_of_big {x : W} (hb : big φ M (gtp φ M x)) :
    {y | part φ M y = part φ M x}.encard = (cls φ M (gtp φ M x)).encard := by
  congr 1
  ext y
  exact part_eq_iff_of_big φ M hb

open Classical in
/-- The kind of a part. -/
noncomputable def kindOf (X : Part φ) : Kind :=
  if ∃ x, part φ M x = X then (if big φ M X.1 then .many else .one) else .none

theorem kindOf_none {X : Part φ} : kindOf φ M X = .none ↔ ∀ x, part φ M x ≠ X := by
  classical
  unfold kindOf
  by_cases h : ∃ x, part φ M x = X
  · rw [ite_eq_left h]
    obtain ⟨x, hx⟩ := h
    constructor
    · intro h'
      split_ifs at h'
    · intro h'
      exact absurd hx (h' x)
  · rw [ite_eq_right h]
    push_neg at h
    exact ⟨fun _ => h, fun _ => rfl⟩

theorem kindOf_many {X : Part φ} :
    kindOf φ M X = .many ↔ ∃ x, part φ M x = X ∧ big φ M (gtp φ M x) := by
  classical
  unfold kindOf
  constructor
  · intro h
    by_cases hx : ∃ x, part φ M x = X
    · rw [ite_eq_left hx] at h
      obtain ⟨x, rfl⟩ := hx
      by_cases hb : big φ M (part φ M x).1
      · exact ⟨x, rfl, hb⟩
      · rw [ite_eq_right hb] at h
        cases h
    · rw [ite_eq_right hx] at h
      cases h
  · rintro ⟨x, rfl, hb⟩
    rw [ite_eq_left ⟨x, rfl⟩]
    exact ite_eq_left hb

theorem kindOf_one {X : Part φ} :
    kindOf φ M X = .one ↔ ∃ x, part φ M x = X ∧ ¬ big φ M (gtp φ M x) := by
  classical
  unfold kindOf
  constructor
  · intro h
    by_cases hx : ∃ x, part φ M x = X
    · rw [ite_eq_left hx] at h
      obtain ⟨x, rfl⟩ := hx
      by_cases hb : big φ M (part φ M x).1
      · rw [ite_eq_left hb] at h
        cases h
      · exact ⟨x, rfl, hb⟩
    · rw [ite_eq_right hx] at h
      cases h
  · rintro ⟨x, rfl, hb⟩
    rw [ite_eq_left ⟨x, rfl⟩]
    exact ite_eq_right hb

theorem kindOf_part (x : W) : kindOf φ M (part φ M x) ≠ .none := by
  rw [Ne, kindOf_none]
  push_neg
  exact ⟨x, rfl⟩

open Classical in
/-- A representative of a part (any element if the part is unused). -/
noncomputable def rep (w : W) (X : Part φ) : W :=
  if h : ∃ x, part φ M x = X then h.choose else w

theorem part_rep (w : W) {X : Part φ} (h : ∃ x, part φ M x = X) :
    part φ M (rep φ M w X) = X := by
  classical
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

theorem eq_rep (w : W) {x : W} {X : Part φ} (hx : part φ M x = X)
    (hs : ¬ big φ M (gtp φ M x)) : x = rep φ M w X :=
  eq_of_part φ M (hx.trans (part_rep φ M w ⟨x, hx⟩).symm) hs

/-! ### Cells and red tuples -/

/-- The kinds as a certificate skeleton. -/
noncomputable def skel : Cert φ where
  dn := 0
  dprof := Fin.elim0
  kind := kindOf φ M
  sgn0 _ := false
  small _ := false
  lst _ := ∅
  MQ _ := 0
  mult _ := 0

/-- The red tuples of a cell in the model. -/
def redSet (c : Cell φ) : Set (Fin (σ.nargs c.1.1 + 2) → W) :=
  {b | part φ M ∘ b = c.2 ∧ (b ∈ M.rel c.1.1 ↔ redSign c = true)}

/-- A cell of case 4 with at most `B` red tuples. -/
def isSmall (c : Cell φ) : Prop :=
  (skel φ M).realized c.2 ∧ 2 ≤ ((skel φ M).largePos c.2).card ∧ bndSome c (redSign c) ∧
    (redSet φ M c).encard ≤ B (cutK φ)

theorem finite_red {c : Cell φ} (h : isSmall φ M c) : (redSet φ M c).Finite :=
  Set.finite_of_encard_le_coe h.2.2.2

theorem finite_small {t : GType φ} (h : ¬ big φ M t) : (cls φ M t).Finite :=
  Set.finite_of_encard_le_coe (not_lt.1 h)

open Classical in
/-- The elements of singleton parts. -/
noncomputable def smallFin : Finset W :=
  Finset.univ.biUnion fun t : GType φ => if h : big φ M t then ∅ else (finite_small φ M h).toFinset

open Classical in
/-- The endpoints of listed red tuples. -/
noncomputable def endFin : Finset W :=
  Finset.univ.biUnion fun c : Cell φ =>
    if h : isSmall φ M c then (finite_red φ M h).toFinset.biUnion fun b => Finset.univ.image b
    else ∅

open Classical in
/-- The distinguished elements. -/
noncomputable def Dfin : Finset W := smallFin φ M ∪ endFin φ M

theorem mem_Dfin_of_small {x : W} (h : ¬ big φ M (gtp φ M x)) : x ∈ Dfin φ M := by
  classical
  unfold Dfin smallFin
  refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨gtp φ M x, Finset.mem_univ _, ?_⟩)
  rw [dif_neg h]
  exact (finite_small φ M h).mem_toFinset.2 rfl

theorem mem_Dfin_of_end {c : Cell φ} (hc : isSmall φ M c) {b : Fin (σ.nargs c.1.1 + 2) → W}
    (hb : b ∈ redSet φ M c) (k : Fin (σ.nargs c.1.1 + 2)) : b k ∈ Dfin φ M := by
  classical
  unfold Dfin endFin
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, ?_⟩)
  rw [dif_pos hc]
  exact Finset.mem_biUnion.2 ⟨b, (finite_red φ M hc).mem_toFinset.2 hb,
    Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩⟩

theorem big_of_not_mem {x : W} (h : x ∉ Dfin φ M) : big φ M (gtp φ M x) := by
  by_contra hb
  exact h (mem_Dfin_of_small φ M hb)

/-- The distinguished elements, enumerated. -/
noncomputable def en (d : Fin (Dfin φ M).card) : W := ((Dfin φ M).equivFin.symm d).1

theorem en_mem (d : Fin (Dfin φ M).card) : en φ M d ∈ Dfin φ M :=
  ((Dfin φ M).equivFin.symm d).2

theorem en_injective : Function.Injective (en φ M) := by
  intro d d' h
  exact (Dfin φ M).equivFin.symm.injective (Subtype.ext h)

theorem en_equivFin {x : W} (hx : x ∈ Dfin φ M) : en φ M ((Dfin φ M).equivFin ⟨x, hx⟩) = x := by
  simp [en]

/-! ### Profiles and the certificate -/

variable (w : W)

open Classical in
/-- The case-2 bit of an element: the sign of the tuple through it at the large position. -/
noncomputable def bitOf (x : W) (c : Cell φ) : Bool :=
  decide (∀ j ∈ (skel φ M).largePos c.2,
    Function.update (fun k => rep φ M w (c.2 k)) j x ∈ M.rel c.1.1)

/-- The red degree of `x` at position `i` of the cell `c`. -/
noncomputable def rdegM (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) (x : W) : ℕ∞ :=
  {b | b ∈ redSet φ M c ∧ b i = x}.encard

/-- The profile of an element. -/
noncomputable def prof (x : W) : Profile φ where
  part := part φ M x
  bit := bitOf φ M w x
  ev c i := tr (cutK φ) (rdegM φ M c i x)

open Classical in
/-- The certificate read off the model. -/
noncomputable def cert : Cert φ where
  dn := (Dfin φ M).card
  dprof d := prof φ M w (en φ M d)
  kind := kindOf φ M
  sgn0 c := decide ((fun k => rep φ M w (c.2 k)) ∈ M.rel c.1.1)
  small c := decide (isSmall φ M c)
  lst c := if isSmall φ M c then
      Finset.univ.filter fun t => (fun k => en φ M (t k)) ∈ redSet φ M c
    else ∅
  MQ c := (redSet φ M c).encard
  mult p := {x | x ∉ Dfin φ M ∧ prof φ M w x = p}.encard

open Classical in
/-- The descriptor of an element. -/
noncomputable def desc (x : W) : (cert φ M w).Elt :=
  if hx : x ∈ Dfin φ M then .inl ((Dfin φ M).equivFin ⟨x, hx⟩) else .inr (prof φ M w x)

theorem prof_desc (x : W) : (cert φ M w).prof (desc φ M w x) = prof φ M w x := by
  classical
  unfold desc
  split_ifs with hx
  · show prof φ M w (en φ M _) = prof φ M w x
    rw [en_equivFin φ M hx]
  · rfl

theorem part_desc (x : W) : ((cert φ M w).prof (desc φ M w x)).part = part φ M x := by
  rw [prof_desc]
  rfl

theorem desc_en (d : Fin (Dfin φ M).card) : desc φ M w (en φ M d) = .inl d := by
  classical
  unfold desc
  rw [dif_pos (en_mem φ M d)]
  congr 1
  apply (Dfin φ M).equivFin.symm.injective
  simp [en]

theorem fib_desc (e : (cert φ M w).Elt) :
    {x | desc φ M w x = e}.encard = (cert φ M w).wt e := by
  classical
  cases e with
  | inl d =>
    have : {x | desc φ M w x = .inl d} = {en φ M d} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        unfold desc at h
        split_ifs at h with hx
        · cases h
          exact (en_equivFin φ M hx).symm
      · rintro rfl
        exact desc_en φ M w d
    rw [this, Set.encard_singleton]
    rfl
  | inr p =>
    have : {x | desc φ M w x = .inr p} = {x | x ∉ Dfin φ M ∧ prof φ M w x = p} := by
      ext x
      simp only [Set.mem_setOf_eq]
      unfold desc
      split_ifs with hx
      · simp [hx]
      · simp [hx]
    rw [this]
    rfl

/-! ### Counting in the model -/

theorem pop_eq (X : Part φ) : (cert φ M w).pop X = {x | part φ M x = X}.encard := by
  classical
  have h := fib_prof (cert φ M w) (desc φ M w) (fib_desc φ M w) (fun p => p.part = X)
  simp only [part_desc] at h
  rw [h]
  unfold Cert.pop
  congr 1
  funext p
  split_ifs <;> rfl

theorem popSign_eq (c : Cell φ) (s : Bool) (X : Part φ) :
    (cert φ M w).popSign c s X = {x | part φ M x = X ∧ bitOf φ M w x c = s}.encard := by
  classical
  have h := fib_prof (cert φ M w) (desc φ M w) (fib_desc φ M w) (fun p => p.part = X ∧ p.bit c = s)
  simp only [prof_desc] at h
  rw [show {x | part φ M x = X ∧ bitOf φ M w x c = s} =
    {x | (prof φ M w x).part = X ∧ (prof φ M w x).bit c = s} from rfl, h]
  unfold Cert.popSign
  congr 1
  funext p
  split_ifs <;> rfl

theorem rdegM_eq (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) (v : W) :
    rdegM φ M c i v = (cellDeg M (part φ M) c.1.1 c.2 i (redSign c) v).encard := by
  unfold rdegM
  congr 1
  ext b
  simp only [redSet, cellDeg, Set.mem_setOf_eq]
  tauto

theorem rdegM_off {c : Cell φ} {i : Fin (σ.nargs c.1.1 + 2)} {v : W} (hv : part φ M v ≠ c.2 i) :
    rdegM φ M c i v = 0 := by
  unfold rdegM
  rw [Set.encard_eq_zero]
  refine Set.eq_empty_of_forall_notMem fun b hb => hv ?_
  rw [← hb.2]
  exact congrFun hb.1.1 i

theorem tr_zero (K : ℕ) : (tr K 0 : ℕ) = 0 := by
  have := tr_spec K 0
  rw [min_eq_right zero_le] at this
  exact_mod_cast this

theorem massSum_eq (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) :
    (cert φ M w).massSum c i = Count.mass (fun x => (tr (cutK φ) (rdegM φ M c i x) : ℕ)) := by
  classical
  unfold Cert.massSum
  rw [← fib_mass (cert φ M w) (desc φ M w) (fib_desc φ M w) (c.2 i) (fun p => (p.ev c i : ℕ))]
  congr 1
  funext x
  rw [prof_desc]
  by_cases hx : part φ M x = c.2 i
  · have hx' : (prof φ M w x).part = c.2 i := hx
    rw [ite_eq_left hx']
    rfl
  · have hx' : ¬ (prof φ M w x).part = c.2 i := hx
    rw [ite_eq_right hx', rdegM_off φ M hx, tr_zero]

/-- The count of a listed diamond in the model is the sum over the matching cells. -/
theorem count_eq {h : ℕ} {R : σ.Sym} {ws : List PML.Op} {args : Fin (σ.nargs R + 1) → GFml σ}
    (hm : GFml.gdia h R ws args ∈ gsubs φ) (x : W) :
    (GFml.gdia h R ws args).Sat M x ↔ (h : ℕ∞) ≤
      ∑ Q ∈ matching Prod.fst R ws args (part φ M x),
        (cellDeg M (part φ M) R Q ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) x).encard := by
  show (h : ℕ∞) ≤ _ ↔ _
  rw [count_cells M (part φ M) Prod.fst R ws args x
    (fun j y => (holds_gtp M y (mem_gsubs_arg hm j)).symm)]

/-- A bounded sign has degree below `K` at every element of the bounded position. -/
theorem deg_lt_of_bnd {c : Cell φ} {s : Bool} {i : Fin (σ.nargs c.1.1 + 2)} (hb : bnd c s i)
    {v : W} (hv : part φ M v = c.2 i) :
    (cellDeg M (part φ M) c.1.1 c.2 i s v).encard < cutK φ := by
  obtain ⟨h, ws, args, hm, hs, hi, hQ, hf⟩ := hb
  subst hs
  subst hi
  have hnot : ¬ (GFml.gdia h c.1.1 ws args).Sat M v := by
    rw [← holds_gtp M v hm]
    have : gtp φ M v = (c.2 ((wperm (σ.nargs c.1.1) ws).symm 0)).1 := congrArg Prod.fst hv
    rw [this]
    exact hf
  rw [count_eq φ M hm v, not_le] at hnot
  have hQ' : c.2 ∈ matching Prod.fst c.1.1 ws args (part φ M v) := by
    rw [hv]
    exact hQ
  calc (cellDeg M (part φ M) c.1.1 c.2 ((wperm (σ.nargs c.1.1) ws).symm 0) (!wneg ws) v).encard
      ≤ ∑ Q ∈ matching Prod.fst c.1.1 ws args (part φ M v),
          (cellDeg M (part φ M) c.1.1 Q ((wperm (σ.nargs c.1.1) ws).symm 0) (!wneg ws) v).encard :=
        Finset.single_le_sum (f := fun Q => (cellDeg M (part φ M) c.1.1 Q
          ((wperm (σ.nargs c.1.1) ws).symm 0) (!wneg ws) v).encard) (fun _ _ => zero_le) hQ'
    _ < h := hnot
    _ ≤ cutK φ := by exact_mod_cast thr_le_cutK hm

/-! ### Validity -/

theorem kind_ne_none {X : Part φ} (h : (cert φ M w).kind X ≠ .none) : ∃ x, part φ M x = X := by
  have h' : kindOf φ M X ≠ .none := h
  rw [Ne, kindOf_none] at h'
  push_neg at h'
  exact h'

theorem one_unique {X : Part φ} (hk : kindOf φ M X = .one) {y : W} (hy : part φ M y = X) :
    y = rep φ M w X := by
  obtain ⟨z, hz, hbz⟩ := (kindOf_one φ M).1 hk
  have : gtp φ M y = gtp φ M z := (congrArg Prod.fst hy).trans (congrArg Prod.fst hz).symm
  exact eq_rep φ M w hy (this ▸ hbz)

theorem polar_ok {c : Cell φ} (hr : (cert φ M w).realized c.2)
    (h2 : 2 ≤ ((cert φ M w).largePos c.2).card) : ¬ (bndSome c true ∧ bndSome c false) := by
  classical
  rintro ⟨⟨i₁, hb₁⟩, ⟨i₂, hb₂⟩⟩
  have hne : ∀ i, Nonempty {x : W // part φ M x = c.2 i} := fun i => by
    obtain ⟨x, hx⟩ := kind_ne_none φ M w (hr i)
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have hbigpos : ∀ i ∈ (cert φ M w).largePos c.2,
      ((H (cutK φ) : ℕ) : ℕ∞) < ENat.card {x : W // part φ M x = c.2 i} := by
    intro i hi
    obtain ⟨x, hx, hbx⟩ := (kindOf_many φ M).1 (Cert.mem_largePos.1 hi)
    have : ENat.card {y : W // part φ M y = c.2 i} = {y | part φ M y = part φ M x}.encard := by
      rw [hx]
      rfl
    rw [this, encard_part_of_big φ M hbx]
    exact hbx
  let col : (∀ i, {x : W // part φ M x = c.2 i}) → Bool :=
    fun t => decide ((fun i => (t i).1) ∈ M.rel c.1.1)
  have hdeg : ∀ s i, bnd c s i → Count.BoundedAt col (cutK φ) s i := by
    intro s i hbi v
    unfold Count.deg
    have : {t : ∀ i, {x : W // part φ M x = c.2 i} | t i = v ∧ col t = s}.encard =
        (cellDeg M (part φ M) c.1.1 c.2 i s v.1).encard := by
      rw [← encard_bridge (part φ M) c.2 (fun t => t i = v ∧ col t = s)]
      congr 1
      ext b
      simp only [cellDeg, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hb, hbi, hcol⟩
        refine ⟨hb, congrArg Subtype.val hbi, ?_⟩
        have hc : decide (b ∈ M.rel c.1.1) = s := hcol
        cases s <;> simpa using hc
      · rintro ⟨hb, hbi, hrel⟩
        refine ⟨hb, Subtype.ext hbi, ?_⟩
        show decide (b ∈ M.rel c.1.1) = s
        cases s <;> simpa using hrel
    rw [this]
    exact deg_lt_of_bnd φ M hbi v.2
  rcases Count.polar_H col (cutK φ) hab (hbigpos a ha) (hbigpos b hb) with h | h
  · exact h i₁ (hdeg true i₁ hb₁)
  · exact h i₂ (hdeg false i₂ hb₂)

theorem mass_le (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) :
    (cert φ M w).massSum c i ≤ (redSet φ M c).encard := by
  rw [massSum_eq]
  by_cases hfin : (redSet φ M c).Finite
  · have hfin' : ∀ v, rdegM φ M c i v ≠ ⊤ := fun v =>
      ne_top_of_le_ne_top hfin.encard_lt_top.ne (Set.encard_le_encard fun b hb => hb.1)
    have hn : ∀ v, {b | b ∈ redSet φ M c ∧ b i = v}.encard = ((rdegM φ M c i v).toNat : ℕ∞) :=
      fun v => (ENat.natCast_toNat (hfin' v)).symm
    rw [encard_eq_mass (redSet φ M c) (fun b => b i) (fun v => (rdegM φ M c i v).toNat) hn]
    refine Count.mass_mono fun v => ?_
    have h1 := tr_spec (cutK φ) (rdegM φ M c i v)
    have h2 : ((tr (cutK φ) (rdegM φ M c i v) : ℕ) : ℕ∞) ≤ ((rdegM φ M c i v).toNat : ℕ∞) := by
      rw [h1, ENat.natCast_toNat (hfin' v)]
      exact min_le_right _ _
    exact_mod_cast h2
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top

theorem mass_eq_of_bnd (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) (hb : bnd c (redSign c) i) :
    (cert φ M w).massSum c i = (redSet φ M c).encard := by
  rw [massSum_eq]
  have hlt : ∀ v, rdegM φ M c i v < cutK φ := by
    intro v
    by_cases hv : part φ M v = c.2 i
    · rw [rdegM_eq]
      exact deg_lt_of_bnd φ M hb hv
    · rw [rdegM_off φ M hv]
      exact_mod_cast one_le_cutK φ
  have hn : ∀ v, {b | b ∈ redSet φ M c ∧ b i = v}.encard = ((rdegM φ M c i v).toNat : ℕ∞) :=
    fun v => (ENat.natCast_toNat (ne_top_of_lt (hlt v))).symm
  rw [encard_eq_mass (redSet φ M c) (fun b => b i) (fun v => (rdegM φ M c i v).toNat) hn]
  congr 1
  funext v
  have h1 := tr_spec (cutK φ) (rdegM φ M c i v)
  rw [min_eq_right (hlt v).le] at h1
  have h3 : ((rdegM φ M c i v).toNat : ℕ∞) = rdegM φ M c i v :=
    ENat.natCast_toNat (ne_top_of_lt (hlt v))
  exact_mod_cast h1.trans h3.symm

theorem lst_mem {c : Cell φ} {t : Fin (σ.nargs c.1.1 + 2) → Fin (cert φ M w).dn} :
    t ∈ (cert φ M w).lst c ↔ isSmall φ M c ∧ (fun k => en φ M (t k)) ∈ redSet φ M c := by
  classical
  show t ∈ (if isSmall φ M c then
      Finset.univ.filter fun t => (fun k => en φ M (t k)) ∈ redSet φ M c else ∅) ↔ _
  by_cases hs : isSmall φ M c
  · rw [ite_eq_left hs]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩
  · rw [ite_eq_right hs]
    simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun h => absurd h hs

theorem valid_none (X : Part φ) (h : (cert φ M w).kind X = .none) : (cert φ M w).dcount X = 0 := by
  have h' : kindOf φ M X = .none := h
  rw [kindOf_none] at h'
  exact Cert.dcount_eq_zero_of fun d => h' (en φ M d)

theorem valid_one (X : Part φ) (h : (cert φ M w).kind X = .one) : (cert φ M w).dcount X = 1 := by
  have h' : kindOf φ M X = .one := h
  obtain ⟨x, hx, hbx⟩ := (kindOf_one φ M).1 h'
  have hxD := mem_Dfin_of_small φ M hbx
  refine Cert.dcount_eq_one_of ((Dfin φ M).equivFin ⟨x, hxD⟩) fun d => ?_
  show part φ M (en φ M d) = X ↔ _
  constructor
  · intro hd
    have : en φ M d = x := by
      have hg : gtp φ M (en φ M d) = gtp φ M x :=
        (congrArg Prod.fst hd).trans (congrArg Prod.fst hx).symm
      exact eq_of_part φ M (hd.trans hx.symm) (hg ▸ hbx)
    apply en_injective φ M
    rw [this, en_equivFin φ M hxD]
  · rintro rfl
    rw [en_equivFin φ M hxD]
    exact hx

theorem valid_supp (p : Profile φ) (h : (cert φ M w).mult p ≠ 0) :
    (cert φ M w).kind p.part = .many := by
  have h' : {x | x ∉ Dfin φ M ∧ prof φ M w x = p}.encard ≠ 0 := h
  obtain ⟨x, hxD, rfl⟩ := Set.nonempty_of_encard_ne_zero h'
  exact (kindOf_many φ M).2 ⟨x, rfl, big_of_not_mem φ M hxD⟩

theorem valid_many (X : Part φ) (h : (cert φ M w).kind X = .many) :
    ((H (cutK φ) : ℕ) : ℕ∞) < (cert φ M w).pop X := by
  have h' : kindOf φ M X = .many := h
  obtain ⟨x, rfl, hbx⟩ := (kindOf_many φ M).1 h'
  rw [pop_eq, encard_part_of_big φ M hbx]
  exact hbx

theorem valid_lst_card (c : Cell φ) : ((cert φ M w).lst c).card ≤ B (cutK φ) := by
  classical
  by_cases hs : isSmall φ M c
  · have hinj : Set.InjOn (fun (t : Fin (σ.nargs c.1.1 + 2) → Fin (cert φ M w).dn) k =>
        en φ M (t k)) ↑((cert φ M w).lst c) := by
      intro t _ t' _ htt
      funext k
      exact en_injective φ M (congrFun htt k)
    have h1 : (((cert φ M w).lst c).card : ℕ∞) ≤ (redSet φ M c).encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← hinj.encard_image]
      refine Set.encard_le_encard ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ((lst_mem φ M w).1 ht).2
    have h2 := h1.trans hs.2.2.2
    exact_mod_cast h2
  · have : (cert φ M w).lst c = ∅ := by
      ext t
      rw [lst_mem]
      simp only [Finset.notMem_empty, iff_false, not_and]
      exact fun h => absurd h hs
    rw [this, Finset.card_empty]
    exact Nat.zero_le _

theorem valid_lst_part (c : Cell φ) (t : Fin (σ.nargs c.1.1 + 2) → Fin (cert φ M w).dn)
    (ht : t ∈ (cert φ M w).lst c) (i : Fin (σ.nargs c.1.1 + 2)) :
    ((cert φ M w).dprof (t i)).part = c.2 i :=
  congrFun ((lst_mem φ M w).1 ht).2.1 i

theorem valid_mass (c : Cell φ) (hr : (cert φ M w).realized c.2)
    (h2 : 2 ≤ ((cert φ M w).largePos c.2).card) (hred : bndSome c (redSign c))
    (hsm : (cert φ M w).small c = false) :
    ((B (cutK φ) : ℕ) : ℕ∞) < (cert φ M w).MQ c ∧
      ∀ i, (cert φ M w).massSum c i ≤ (cert φ M w).MQ c ∧
        (bnd c (redSign c) i → (cert φ M w).massSum c i = (cert φ M w).MQ c) := by
  classical
  have hns : ¬ isSmall φ M c := by
    intro hs
    have : (cert φ M w).small c = true := decide_eq_true hs
    rw [hsm] at this
    cases this
  refine ⟨?_, fun i => ⟨mass_le φ M w c i, mass_eq_of_bnd φ M w c i⟩⟩
  by_contra hle
  exact hns ⟨hr, h2, hred, not_lt.1 hle⟩

/-! ### Credits against the actual degrees -/

/-- The cell of a tuple of all representatives, possibly updated at one position. -/
theorem cell_unique {c : Cell φ} (hr : (cert φ M w).realized c.2) {j : Fin (σ.nargs c.1.1 + 2)}
    (hj : ∀ k, k ≠ j → k ∉ (cert φ M w).largePos c.2) {b : Fin (σ.nargs c.1.1 + 2) → W}
    (hb : part φ M ∘ b = c.2) : b = Function.update (fun k => rep φ M w (c.2 k)) j (b j) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp
  · rw [Function.update_of_ne hk]
    have hk1 : kindOf φ M (c.2 k) = .one := by
      have h1 := hr k
      have h2 := hj k hk
      rw [Cert.mem_largePos] at h2
      change kindOf φ M (c.2 k) ≠ .none at h1
      change kindOf φ M (c.2 k) ≠ .many at h2
      cases hh : kindOf φ M (c.2 k) with
      | none => exact absurd hh h1
      | one => rfl
      | many => exact absurd hh h2
    exact one_unique φ M w hk1 (congrFun hb k)

theorem cell_update {c : Cell φ} (hr : (cert φ M w).realized c.2) (j : Fin (σ.nargs c.1.1 + 2))
    {y : W} (hy : part φ M y = c.2 j) :
    part φ M ∘ Function.update (fun k => rep φ M w (c.2 k)) j y = c.2 := by
  funext k
  by_cases hk : k = j
  · subst hk
    simpa using hy
  · simp only [Function.comp_apply, Function.update_of_ne hk]
    exact part_rep φ M w (kind_ne_none φ M w (hr k))

/-- Credits are at least the truncated actual degrees, and exact where the sign is bounded. -/
theorem credit_ge (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) (s : Bool) (x : W)
    (hx : part φ M x = c.2 i) :
    min (cutK φ : ℕ∞) (cellDeg M (part φ M) c.1.1 c.2 i s x).encard ≤
        (cert φ M w).credit c i s (desc φ M w x) ∧
      (bnd c s i → (cert φ M w).credit c i s (desc φ M w x) =
        (cellDeg M (part φ M) c.1.1 c.2 i s x).encard) := by
  classical
  set C := cert φ M w with hC
  suffices h : (cellDeg M (part φ M) c.1.1 c.2 i s x).encard = C.credit c i s (desc φ M w x) ∨
      ((cutK φ : ℕ∞) ≤ C.credit c i s (desc φ M w x) ∧ ¬ bnd c s i) ∨
      (C.credit c i s (desc φ M w x) =
          min (cutK φ : ℕ∞) (cellDeg M (part φ M) c.1.1 c.2 i s x).encard ∧
        (bnd c s i → (cellDeg M (part φ M) c.1.1 c.2 i s x).encard < cutK φ)) by
    rcases h with h | ⟨h, hn⟩ | ⟨h, hb⟩
    · exact ⟨h ▸ min_le_right _ _, fun _ => h.symm⟩
    · exact ⟨(min_le_left _ _).trans h, fun hb => absurd hb hn⟩
    · refine ⟨h.ge, fun hbi => ?_⟩
      rw [h, min_eq_right (hb hbi).le]
  by_cases hr : C.realized c.2
  swap
  · left
    rw [Cert.credit_unreal hr, Set.encard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun b hb => hr fun j => ?_
    show kindOf φ M (c.2 j) ≠ .none
    rw [← congrFun hb.1 j]
    exact kindOf_part φ M (b j)
  by_cases h0 : (C.largePos c.2).card = 0
  · left
    rw [Cert.credit_zero hr h0]
    have hno : ∀ k, k ≠ i → k ∉ C.largePos c.2 := fun k _ => by
      rw [Finset.card_eq_zero.1 h0]
      exact Finset.notMem_empty k
    have hxr : x = rep φ M w (c.2 i) := by
      have hno' : i ∉ C.largePos c.2 := by
        rw [Finset.card_eq_zero.1 h0]
        exact Finset.notMem_empty i
      have := cell_unique φ M w hr (j := i) (fun k _ => by
        rw [Finset.card_eq_zero.1 h0]; exact Finset.notMem_empty k)
        (b := Function.update (fun k => rep φ M w (c.2 k)) i x) (cell_update φ M w hr i hx)
      have hk1 : kindOf φ M (c.2 i) = .one := by
        have h1 := hr i
        rw [Cert.mem_largePos] at hno'
        change kindOf φ M (c.2 i) ≠ .none at h1
        change kindOf φ M (c.2 i) ≠ .many at hno'
        cases hh : kindOf φ M (c.2 i) with
        | none => exact absurd hh h1
        | one => rfl
        | many => exact absurd hh hno'
      exact one_unique φ M w hk1 hx
    have hcell : ∀ b : Fin (σ.nargs c.1.1 + 2) → W, part φ M ∘ b = c.2 →
        b = fun k => rep φ M w (c.2 k) := by
      intro b hb
      have := cell_unique φ M w hr hno hb
      rw [this]
      funext k
      by_cases hk : k = i
      · subst hk
        have hk1 : kindOf φ M (c.2 k) = .one := by
          have h1 := hr k
          have h2 : k ∉ C.largePos c.2 := by
            rw [Finset.card_eq_zero.1 h0]
            exact Finset.notMem_empty k
          rw [Cert.mem_largePos] at h2
          change kindOf φ M (c.2 k) ≠ .none at h1
          change kindOf φ M (c.2 k) ≠ .many at h2
          cases hh : kindOf φ M (c.2 k) with
          | none => exact absurd hh h1
          | one => rfl
          | many => exact absurd hh h2
        simp only [Function.update_self]
        exact one_unique φ M w hk1 (congrFun hb k)
      · simp [hk]
    have hrc : part φ M ∘ (fun k => rep φ M w (c.2 k)) = c.2 := by
      funext k
      exact part_rep φ M w (kind_ne_none φ M w (hr k))
    by_cases hs : C.sgn0 c = s
    · rw [ite_eq_left hs, Set.encard_eq_one]
      refine ⟨fun k => rep φ M w (c.2 k), Set.ext fun b => ⟨fun hb => hcell b hb.1, ?_⟩⟩
      rintro rfl
      refine ⟨hrc, hxr.symm, ?_⟩
      have : C.sgn0 c = decide ((fun k => rep φ M w (c.2 k)) ∈ M.rel c.1.1) := rfl
      rw [← hs, this]
      simp
    · rw [ite_eq_right hs, Set.encard_eq_zero]
      refine Set.eq_empty_of_forall_notMem fun b hb => hs ?_
      obtain ⟨hb1, -, hb3⟩ := hb
      have := hcell b hb1
      subst this
      have : C.sgn0 c = decide ((fun k => rep φ M w (c.2 k)) ∈ M.rel c.1.1) := rfl
      rw [this]
      cases s <;> simpa using hb3
  by_cases h1 : (C.largePos c.2).card = 1
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 h1
    have hno : ∀ k, k ≠ i₀ → k ∉ C.largePos c.2 := by
      intro k hk
      rw [hi₀]
      simpa using hk
    have hbit : ∀ y, bitOf φ M w y c =
        decide (Function.update (fun k => rep φ M w (c.2 k)) i₀ y ∈ M.rel c.1.1) := by
      intro y
      have hl : (skel φ M).largePos c.2 = {i₀} := hi₀
      simp only [bitOf, hl, Finset.mem_singleton, forall_eq]
    left
    by_cases hi : i ∈ C.largePos c.2
    · have hii : i = i₀ := Finset.mem_singleton.1 (hi₀ ▸ hi)
      subst hii
      rw [Cert.credit_one_large hr h1 hi, prof_desc]
      show _ = if bitOf φ M w x c = s then 1 else 0
      rw [hbit x]
      set a := Function.update (fun k => rep φ M w (c.2 k)) i x with ha
      have hac : part φ M ∘ a = c.2 := cell_update φ M w hr i hx
      by_cases hs : decide (a ∈ M.rel c.1.1) = s
      · rw [ite_eq_left hs, Set.encard_eq_one]
        refine ⟨a, Set.ext fun b => ⟨fun hb => ?_, ?_⟩⟩
        · have := cell_unique φ M w hr hno hb.1
          rw [this, hb.2.1]
          exact ha.symm
        · rintro rfl
          refine ⟨hac, by simp [ha], ?_⟩
          rw [← hs]
          simp
      · rw [ite_eq_right hs, Set.encard_eq_zero]
        refine Set.eq_empty_of_forall_notMem fun b hb => hs ?_
        have := cell_unique φ M w hr hno hb.1
        rw [hb.2.1] at this
        have h3 := hb.2.2
        rw [this] at h3
        cases s <;> simpa using h3
    · rw [Cert.credit_one_single hr h1 hi, hi₀, Finset.sum_singleton, popSign_eq]
      have hne : i ≠ i₀ := fun h => hi (by rw [hi₀, h]; exact Finset.mem_singleton_self _)
      have hk1 : kindOf φ M (c.2 i) = .one := by
        have h1' := hr i
        have h2' := hno i hne
        rw [Cert.mem_largePos] at h2'
        change kindOf φ M (c.2 i) ≠ .none at h1'
        change kindOf φ M (c.2 i) ≠ .many at h2'
        cases hh : kindOf φ M (c.2 i) with
        | none => exact absurd hh h1'
        | one => rfl
        | many => exact absurd hh h2'
      have hxr : x = rep φ M w (c.2 i) := one_unique φ M w hk1 hx
      have hset : cellDeg M (part φ M) c.1.1 c.2 i s x =
          (fun y => Function.update (fun k => rep φ M w (c.2 k)) i₀ y) ''
            {y | part φ M y = c.2 i₀ ∧ bitOf φ M w y c = s} := by
        ext b
        constructor
        · rintro ⟨hb1, hb2, hb3⟩
          have hb := cell_unique φ M w hr hno hb1
          refine ⟨b i₀, ⟨congrFun hb1 i₀, ?_⟩, hb.symm⟩
          rw [hbit, ← hb]
          cases s <;> simpa using hb3
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          refine ⟨cell_update φ M w hr i₀ hy1, ?_, ?_⟩
          · show Function.update (fun k => rep φ M w (c.2 k)) i₀ y i = x
            rw [Function.update_of_ne hne, hxr]
          · rw [hbit] at hy2
            rw [← hy2]
            simp
      rw [hset, Set.InjOn.encard_image]
      intro y _ y' _ h
      have := congrFun h i₀
      simpa using this
  have h2 : 2 ≤ (C.largePos c.2).card := by omega
  by_cases hs : s = redSign c ∧ bndSome c s
  · obtain ⟨rfl, hb⟩ := hs
    by_cases hsm : isSmall φ M c
    · left
      have hsm' : C.small c = true := decide_eq_true hsm
      rw [Cert.credit_red_small hr h2 ⟨rfl, hb⟩ hsm', ← rdegM_eq]
      unfold rdegM
      by_cases hxD : x ∈ Dfin φ M
      · have hd : desc φ M w x = .inl ((Dfin φ M).equivFin ⟨x, hxD⟩) := by
          unfold desc
          rw [dif_pos hxD]
        rw [hd]
        set d := (Dfin φ M).equivFin ⟨x, hxD⟩ with hdd
        show _ = ((((C.lst c).filter fun t => t i = d).card : ℕ) : ℕ∞)
        rw [← Set.encard_coe_eq_coe_finsetCard]
        have hinj : Set.InjOn (fun (t : Fin (σ.nargs c.1.1 + 2) → Fin C.dn) k => en φ M (t k))
            ↑((C.lst c).filter fun t => t i = d) := by
          intro t _ t' _ htt
          funext k
          exact en_injective φ M (congrFun htt k)
        rw [← hinj.encard_image]
        congr 1
        ext b
        simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter]
        constructor
        · rintro ⟨hbR, hbi⟩
          refine ⟨fun k => (Dfin φ M).equivFin ⟨b k, mem_Dfin_of_end φ M hsm hbR k⟩, ⟨?_, ?_⟩, ?_⟩
          · refine (lst_mem φ M w).2 ⟨hsm, ?_⟩
            have : (fun k => en φ M ((Dfin φ M).equivFin ⟨b k, mem_Dfin_of_end φ M hsm hbR k⟩)) =
                b := funext fun k => en_equivFin φ M _
            rw [this]
            exact hbR
          · show (Dfin φ M).equivFin ⟨b i, mem_Dfin_of_end φ M hsm hbR i⟩ = d
            rw [hdd]
            exact congrArg (Dfin φ M).equivFin (Subtype.ext hbi)
          · funext k
            exact en_equivFin φ M _
        · rintro ⟨t, ⟨ht, hti⟩, rfl⟩
          refine ⟨((lst_mem φ M w).1 ht).2, ?_⟩
          show en φ M (t i) = x
          rw [hti, hdd, en_equivFin]
      · have hd : desc φ M w x = .inr (prof φ M w x) := by
          unfold desc
          rw [dif_neg hxD]
        rw [hd]
        show _ = ((0 : ℕ) : ℕ∞)
        rw [Nat.cast_zero, Set.encard_eq_zero]
        refine Set.eq_empty_of_forall_notMem fun b hb => hxD ?_
        rw [← hb.2]
        exact mem_Dfin_of_end φ M hsm hb.1 i
    · right
      right
      have hsm' : C.small c = false := decide_eq_false hsm
      rw [Cert.credit_red_large hr h2 ⟨rfl, hb⟩ hsm', prof_desc]
      refine ⟨?_, fun hbi => deg_lt_of_bnd φ M hbi hx⟩
      show (((tr (cutK φ) (rdegM φ M c i x) : ℕ) : ℕ∞)) = _
      rw [tr_spec, rdegM_eq]
  · right
    left
    rw [Cert.credit_blue hr h2 hs]
    exact ⟨le_rfl, fun hb => hs (red_of_bnd hb (polar_ok φ M w hr h2))⟩

/-- The truth checks hold in the certificate read off the model. -/
theorem valid_truth (e : (cert φ M w).Elt) (he : (cert φ M w).Live e) (h : ℕ) (R : σ.Sym)
    (ws : List PML.Op) (args : Fin (σ.nargs R + 1) → GFml σ)
    (hm : GFml.gdia h R ws args ∈ gsubs φ) :
    (holds φ ((cert φ M w).prof e).part.1 (.gdia h R ws args) →
        (h : ℕ∞) ≤ (cert φ M w).csum e h R ws args hm) ∧
      (¬ holds φ ((cert φ M w).prof e).part.1 (.gdia h R ws args) →
        (cert φ M w).csum e h R ws args hm < h) := by
  classical
  obtain ⟨x, rfl⟩ : ∃ x, desc φ M w x = e := by
    cases e with
    | inl d => exact ⟨en φ M d, desc_en φ M w d⟩
    | inr p =>
      have he' : {x | x ∉ Dfin φ M ∧ prof φ M w x = p}.encard ≠ 0 := he
      obtain ⟨x, hxD, rfl⟩ := Set.nonempty_of_encard_ne_zero he'
      refine ⟨x, ?_⟩
      unfold desc
      rw [dif_neg hxD]
  rw [part_desc]
  have hcs : (cert φ M w).csum (desc φ M w x) h R ws args hm =
      ∑ Q ∈ matching Prod.fst R ws args (part φ M x),
        (cert φ M w).credit ⟨⟨R, h, ws, args, hm⟩, Q⟩ ((wperm (σ.nargs R) ws).symm 0) (!wneg ws)
          (desc φ M w x) := by
    unfold Cert.csum
    rw [part_desc]
  rw [hcs]
  have key : ∀ Q ∈ matching Prod.fst R ws args (part φ M x),
      min (cutK φ : ℕ∞)
          (cellDeg M (part φ M) R Q ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) x).encard ≤
        (cert φ M w).credit ⟨⟨R, h, ws, args, hm⟩, Q⟩ ((wperm (σ.nargs R) ws).symm 0)
          (!wneg ws) (desc φ M w x) ∧
      (bnd (⟨⟨R, h, ws, args, hm⟩, Q⟩ : Cell φ) (!wneg ws) ((wperm (σ.nargs R) ws).symm 0) →
        (cert φ M w).credit ⟨⟨R, h, ws, args, hm⟩, Q⟩ ((wperm (σ.nargs R) ws).symm 0)
          (!wneg ws) (desc φ M w x) =
        (cellDeg M (part φ M) R Q ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) x).encard) := by
    intro Q hQ
    have hQ0 : Q ((wperm (σ.nargs R) ws).symm 0) = part φ M x := by
      simp only [matching, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      exact hQ.1
    exact credit_ge φ M w ⟨⟨R, h, ws, args, hm⟩, Q⟩ _ _ x hQ0.symm
  have hsat : holds φ (part φ M x).1 (.gdia h R ws args) ↔ (GFml.gdia h R ws args).Sat M x :=
    holds_gtp M x hm
  rw [hsat, count_eq φ M hm x]
  constructor
  · intro hle
    have hK : (h : ℕ∞) ≤ cutK φ := by exact_mod_cast thr_le_cutK hm
    calc (h : ℕ∞) = min (cutK φ : ℕ∞) h := (min_eq_right hK).symm
      _ ≤ min (cutK φ : ℕ∞) (∑ Q ∈ matching Prod.fst R ws args (part φ M x),
            (cellDeg M (part φ M) R Q ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) x).encard) :=
          min_le_min le_rfl hle
      _ ≤ _ := min_sum_le _ _ _
      _ ≤ _ := Finset.sum_le_sum fun Q hQ => (key Q hQ).1
  · intro hlt
    rw [not_le] at hlt
    have hX : ¬ holds φ (part φ M x).1 (.gdia h R ws args) := by
      rw [hsat, count_eq φ M hm x, not_le]
      exact hlt
    rw [Finset.sum_congr rfl fun Q hQ => (key Q hQ).2 (bnd_of_false hm hX hQ)]
    exact hlt

/-- The certificate read off a model is valid. -/
theorem valid (hw : φ.Sat M w) : (cert φ M w).Valid where
  cons X hX := by
    obtain ⟨x, rfl⟩ := kind_ne_none φ M w hX
    exact consistent_gtp M x
  root := ⟨part φ M w, kindOf_part φ M w, (holds_gtp M w (self_mem_gsubs φ)).2 hw⟩
  none_d := valid_none φ M w
  one_d := valid_one φ M w
  supp := valid_supp φ M w
  many := valid_many φ M w
  polar c hr h2 := polar_ok φ M w hr h2
  lst_card := valid_lst_card φ M w
  lst_part := valid_lst_part φ M w
  mass := valid_mass φ M w
  truth := valid_truth φ M w

/-- The number of distinguished elements. -/
theorem dn_le : (Dfin φ M).card ≤
    Fintype.card (Part φ) + Fintype.card (Cell φ) * (B (cutK φ) * φ.size) := by
  classical
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (Finset.card_biUnion_le).trans ?_
    have h1 : ∀ t : GType φ, (if h : big φ M t then ∅ else (finite_small φ M h).toFinset).card ≤
        H (cutK φ) := by
      intro t
      split_ifs with h
      · simp
      · have := (finite_small φ M h).encard_eq_coe_toFinset_card
        have h2 : (cls φ M t).encard ≤ H (cutK φ) := not_lt.1 h
        rw [this] at h2
        exact_mod_cast h2
    calc ∑ t : GType φ, (if h : big φ M t then ∅ else (finite_small φ M h).toFinset).card
        ≤ ∑ _t : GType φ, H (cutK φ) := Finset.sum_le_sum fun t _ => h1 t
      _ = Fintype.card (GType φ) * H (cutK φ) := by simp
      _ ≤ Fintype.card (GType φ) * (H (cutK φ) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = Fintype.card (Part φ) := by simp [Part, Fintype.card_prod]
  · refine (Finset.card_biUnion_le).trans ?_
    have h1 : ∀ c : Cell φ, (if h : isSmall φ M c then
        (finite_red φ M h).toFinset.biUnion fun b => Finset.univ.image b else ∅).card ≤
        B (cutK φ) * φ.size := by
      intro c
      split_ifs with h
      · refine (Finset.card_biUnion_le).trans ?_
        have hb : ∀ b ∈ (finite_red φ M h).toFinset, (Finset.univ.image b).card ≤ φ.size :=
          fun b _ => (Finset.card_image_le).trans (by simpa using ORel.arity_le c.1)
        refine (Finset.sum_le_sum hb).trans ?_
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ?_
        have := (finite_red φ M h).encard_eq_coe_toFinset_card
        have h2 := h.2.2.2
        rw [this] at h2
        exact_mod_cast h2
      · simp
    calc ∑ c : Cell φ, (if h : isSmall φ M c then
          (finite_red φ M h).toFinset.biUnion fun b => Finset.univ.image b else ∅).card
        ≤ ∑ _c : Cell φ, B (cutK φ) * φ.size := Finset.sum_le_sum fun c _ => h1 c
      _ = Fintype.card (Cell φ) * (B (cutK φ) * φ.size) := by simp

end Complete

/-- **Completeness.** A satisfiable formula has a valid certificate with at most
`|Part| + |Cell| · B · |φ|` distinguished elements. -/
theorem complete {φ : GFml σ} (h : GSatisfiable.{u} φ) :
    ∃ C : Cert φ, C.Valid ∧
      C.dn ≤ Fintype.card (Part φ) + Fintype.card (Cell φ) * (B (cutK φ) * φ.size) := by
  obtain ⟨W, -, M, w, hw⟩ := h
  exact ⟨Complete.cert φ M w, Complete.valid φ M w hw, Complete.dn_le φ M⟩

end CountUp

end PBML

end OpenProblems