import OpenProblems.AlgUpper.Glue
import Mathlib.Data.ENat.BigOperators

/-!
# 001, upper bound: realizing a certificate node

Subsection `alg:quant:cert`, the paragraph beginning "Conversely, from any certificate passing these
tests": a node passing the local checks is realized by a countable structure for the symbols of
arity at most two, in which every core vertex has the computed profile `profH`, every tail vertex
has the computed profile `profR` of its record, an individual record has one vertex and an
infinite-multiplicity record has countably many.

The manuscript completes the tail by fair scheduling. Here the tail is completed by an unravelling,
which gives the same counts:
* the roots are the individual records and countably many copies of every infinite record;
* every vertex has one child for each of its slots in a bank of infinite total, except a slot used
  by the edge to its parent, and countably many children for each unbounded type of its class,
  in the designated destination class;
* every child carries an infinite record of its class which has a free slot for the reverse type
  towards the class of the parent when that type is fixed;
* the finite partial edge diagram of the certificate is placed between the individual roots;
* every other pair gets the default type of its classes, oriented by an injection into `ℕ`.
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

variable {S : Sys}

/-! ## Structures from type assignments -/

section FromTypes

variable {A : Type*} (ut : A → UT S) (tt : A → A → Ty S) (ν : ℕ → Bool)

/-- The structure with prescribed nullary values, unary types and 2-types. -/
def realM (p : ℕ) : List A → Prop
  | [] => ν p = true
  | [a] => (ut a).u p = true
  | [a, b] => (tt a b).r12 p = true
  | _ :: _ :: _ :: _ => False

variable {ut tt}

/-- A coherent assignment of unary types and 2-types. -/
structure Coh (ut : A → UT S) (tt : A → A → Ty S) : Prop where
  diag : ∀ a, tt a a = Ty.diag (ut a)
  rev : ∀ a b, tt b a = (tt a b).rev
  src : ∀ a b, (tt a b).s = ut a
  off : ∀ a b, a ≠ b → (tt a b).dia = false

theorem utOf_realM (h : Coh ut tt) (a : A) : utOf S (realM ut tt ν) a = ut a := by
  refine UT.ext ?_ ?_
  · funext p
    simp [utOf, realM, UT.u, p.2]
  · funext p
    simp [utOf, realM, h.diag, Ty.r12, Ty.diag, p.2]

theorem tpOf_realM (h : Coh ut tt) (a b : A) : tpOf S (realM ut tt ν) a b = tt a b := by
  have ht : (tt a b).t = ut b := by
    calc (tt a b).t = (tt a b).rev.s := rfl
      _ = (tt b a).s := by rw [h.rev a b]
      _ = ut b := h.src b a
  refine Ty.ext ?_ ?_ ?_ ?_ ?_
  · simp only [tpOf]
    by_cases hab : a = b
    · subst hab
      simp [h.diag, Ty.diag]
    · simp [hab, h.off a b hab]
  · simp [tpOf, utOf_realM ν h, h.src]
  · simp [tpOf, utOf_realM ν h, ht]
  · funext p
    simp [tpOf, realM, Ty.r12, p.2]
  · funext p
    simp [tpOf, realM, h.rev a b, Ty.r12, Ty.rev, p.2]

theorem prof_realM (h : Coh ut tt) (a : A) (τ : Ty S) :
    prof S (realM ut tt ν) a τ = {b | tt a b = τ}.encard := by
  simp only [prof, tpOf_realM ν h]

theorem nulvOf_realM : nulvOf (realM ut tt ν) = ν := by
  funext p
  simp only [nulvOf, realM]
  by_cases h : ν p = true <;> simp [h]

end FromTypes

/-! ## Counting helpers -/

theorem encard_sum_set {α β : Type*} (P : α ⊕ β → Prop) :
    {x | P x}.encard = {a | P (Sum.inl a)}.encard + {b | P (Sum.inr b)}.encard := by
  have : {x | P x} = Sum.inl '' {a | P (Sum.inl a)} ∪ Sum.inr '' {b | P (Sum.inr b)} := by
    ext x
    cases x <;> simp
  rw [this, Set.encard_union_eq, Sum.inl_injective.encard_image, Sum.inr_injective.encard_image]
  rw [Set.disjoint_left]
  rintro x ⟨a, -, rfl⟩ ⟨b, -, h⟩
  cases h

theorem encard_fin_filter {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    {h : Fin m | P h}.encard = ((Finset.univ.filter P).card : ℕ∞) := by
  rw [← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext h
  simp

theorem encard_lt_sub (e N : ℕ) : {j : ℕ | j + e < N}.encard = ((N - e : ℕ) : ℕ∞) := by
  have : {j : ℕ | j + e < N} = ↑(Finset.range (N - e)) := by
    ext j
    simp only [Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio]
    omega
  rw [this, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

theorem encard_preimage_finset' {α β : Type*} (s : Set α) (f : α → β) (F : Finset β) :
    {a | a ∈ s ∧ f a ∈ F}.encard = ∑ b ∈ F, {a | a ∈ s ∧ f a = b}.encard := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert b F hb ih =>
    rw [Finset.sum_insert hb, ← ih]
    have : {a | a ∈ s ∧ f a ∈ insert b F} = {a | a ∈ s ∧ f a = b} ∪ {a | a ∈ s ∧ f a ∈ F} := by
      ext a
      simp only [Finset.mem_insert, Set.mem_setOf_eq, Set.mem_union]
      tauto
    rw [this, Set.encard_union_eq]
    rw [Set.disjoint_left]
    intro a h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    exact hb (h1.2 ▸ h2.2)

theorem encard_eq_sum_fibers {α β : Type*} [Fintype β] (f : α → β) (s : Set α) :
    s.encard = ∑ b, {a | a ∈ s ∧ f a = b}.encard := by
  rw [← encard_preimage_finset' s f Finset.univ]
  congr 1
  ext a
  simp

/-! ## The unravelling of a node -/

section Forest

variable (n : Node S)

/-- A step of the unravelling: a type, the class of the new vertex, and an index. -/
abbrev Step := Ty S × Fin n.nC × ℕ

/-- A vertex: its root record, its copy index and its path (most recent step first). -/
abbrev Raw := Fin n.nR × ℕ × List (Step n)

theorem exists_childRec (hOK : n.OK) (q : Fin n.nC) (τ : Ty S) (r : Fin n.nC) :
    ∃ ρ, n.rcl ρ = r ∧ n.rinf ρ = true ∧
      (τ.rev ∈ n.cmask r → n.total r τ.rev q = ⊤ → 0 < n.rslot ρ τ.rev q) := by
  by_cases hc : τ.rev ∈ n.cmask r ∧ n.total r τ.rev q = ⊤
  · obtain ⟨-, ht⟩ := hc
    unfold Node.total at ht
    obtain ⟨ρ, hρ, hρt⟩ := ENat.sum_eq_top.mp ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    have hinf : n.rinf ρ = true := by
      by_contra hf
      simp [Node.mult, hf] at hρt
    have hpos : 0 < n.rslot ρ τ.rev q := by
      rcases Nat.eq_zero_or_pos (n.rslot ρ τ.rev q) with h0 | h0
      · simp [h0] at hρt
      · exact h0
    exact ⟨ρ, hρ, hinf, fun _ _ => hpos⟩
  · obtain ⟨ρ, hρ, hinf⟩ := hOK.cls_inf r
    exact ⟨ρ, hρ, hinf, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩

/-- The record of a child: an infinite record of the class `r` with a free slot for the reverse
type towards `q` if that type is fixed with an infinite bank. -/
def childRec (hOK : n.OK) (q : Fin n.nC) (τ : Ty S) (r : Fin n.nC) : Fin n.nR :=
  Classical.choose (exists_childRec n hOK q τ r)

theorem childRec_spec (hOK : n.OK) (q : Fin n.nC) (τ : Ty S) (r : Fin n.nC) :
    n.rcl (childRec n hOK q τ r) = r ∧ n.rinf (childRec n hOK q τ r) = true ∧
      (τ.rev ∈ n.cmask r → n.total r τ.rev q = ⊤ → 0 < n.rslot (childRec n hOK q τ r) τ.rev q) :=
  Classical.choose_spec (exists_childRec n hOK q τ r)

variable (hOK : n.OK)

/-- The record of the vertex with root record `x` and path `l`. -/
def recOf (x : Fin n.nR) : List (Step n) → Fin n.nR
  | [] => x
  | s :: l => childRec n hOK (n.rcl (recOf x l)) s.1 s.2.1

/-- The slot used by the edge to the parent: the reverse of the step type, towards the class of
the parent, if that type is fixed. -/
def consOf (x : Fin n.nR) : List (Step n) → Option (Ty S × Fin n.nC)
  | [] => none
  | s :: l => if s.1.rev ∈ n.cmask s.2.1 then some (s.1.rev, n.rcl (recOf n hOK x l)) else none

/-- `1` for the slot used by the edge to the parent. -/
def cdec (c : Option (Ty S × Fin n.nC)) (τ : Ty S) (r : Fin n.nC) : ℕ :=
  if c = some (τ, r) then 1 else 0

/-- The admissible steps from a vertex with record `ρ` and used slot `c`: a free slot in a bank of
infinite total, or a request for an unbounded type towards the designated destination class. -/
def StepOK (ρ : Fin n.nR) (c : Option (Ty S × Fin n.nC)) (s : Step n) : Prop :=
  if s.1 ∈ n.cmask (n.rcl ρ) then
    n.total (n.rcl ρ) s.1 s.2.1 = ⊤ ∧ s.2.2 + cdec n c s.1 s.2.1 < n.rslot ρ s.1 s.2.1
  else s.2.1 = n.dest (n.rcl ρ) s.1

/-- Admissible paths. -/
def PathOK (x : Fin n.nR) : List (Step n) → Prop
  | [] => True
  | s :: l => PathOK x l ∧ StepOK n (recOf n hOK x l) (consOf n hOK x l) s

/-- The vertices of the unravelling. -/
def VOK (v : Raw n) : Prop := (n.rinf v.1 = true ∨ v.2.1 = 0) ∧ PathOK n hOK v.1 v.2.2

/-- The tail of the realization. -/
abbrev TV : Type := {v : Raw n // VOK n hOK v}

/-- A fixed injection of the vertices into `ℕ`. -/
def ιr : Raw n → ℕ := Classical.choose (Countable.exists_injective_nat (Raw n))

theorem ιr_inj : Function.Injective (ιr n) :=
  Classical.choose_spec (Countable.exists_injective_nat (Raw n))

/-- An arbitrary 2-type. -/
def tyz : Ty S := Ty.diag ⟨fun _ => false, fun _ => false⟩

/-- `w` is a child of `v`. -/
def IsChild (v w : Raw n) : Prop :=
  w.1 = v.1 ∧ w.2.1 = v.2.1 ∧ w.2.2.tail = v.2.2 ∧ w.2.2 ≠ []

/-- The type of the last step. -/
def headTy : List (Step n) → Ty S
  | [] => tyz
  | s :: _ => s.1

/-- The class of a vertex. -/
def rcls (v : Raw n) : Fin n.nC := n.rcl (recOf n hOK v.1 v.2.2)

/-- The default type, oriented by the injection into `ℕ`. -/
def dfo (v w : Raw n) : Ty S :=
  if ιr n v < ιr n w then n.dflt (rcls n hOK v) (rcls n hOK w)
  else (n.dflt (rcls n hOK w) (rcls n hOK v)).rev

/-- The 2-type of a pair of tail vertices. -/
def ttR (v w : Raw n) : Ty S :=
  if v = w then Ty.diag (n.cut (rcls n hOK v))
  else if IsChild n v w then headTy n w.2.2
  else if IsChild n w v then (headTy n v.2.2).rev
  else if v.2.2 = [] ∧ w.2.2 = [] ∧ (n.ediag v.1 w.1).isSome then (n.ediag v.1 w.1).getD (tyz)
  else dfo n hOK v w

/-! ### Basic facts -/

theorem rcl_recOf_cons (x : Fin n.nR) (s : Step n) (l : List (Step n)) :
    n.rcl (recOf n hOK x (s :: l)) = s.2.1 :=
  (childRec_spec n hOK _ _ _).1

theorem rinf_recOf_cons (x : Fin n.nR) (s : Step n) (l : List (Step n)) :
    n.rinf (recOf n hOK x (s :: l)) = true :=
  (childRec_spec n hOK _ _ _).2.1

theorem isChild_iff {v w : Raw n} : IsChild n v w ↔ ∃ s, w = (v.1, v.2.1, s :: v.2.2) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨s, t, ht⟩ := List.exists_cons_of_ne_nil h4
    refine ⟨s, ?_⟩
    rw [ht] at h3
    simp only [List.tail_cons] at h3
    obtain ⟨w1, w2, w3⟩ := w
    simp only at h1 h2 ht
    subst h1 h2 ht h3
    rfl
  · rintro ⟨s, rfl⟩
    simp [IsChild]

theorem isChild_len {v w : Raw n} (h : IsChild n v w) : w.2.2.length = v.2.2.length + 1 := by
  obtain ⟨s, rfl⟩ := (isChild_iff n).mp h
  simp

theorem not_isChild_both {v w : Raw n} (h : IsChild n v w) : ¬ IsChild n w v := fun h' => by
  have := isChild_len n h
  have := isChild_len n h'
  omega

theorem isChild_ne {v w : Raw n} (h : IsChild n v w) : v ≠ w := by
  rintro rfl
  have := isChild_len n h
  omega

include hOK in
theorem stepOK_compat {ρ : Fin n.nR} {c : Option (Ty S × Fin n.nC)} {s : Step n}
    (h : StepOK n ρ c s) : n.compat (n.rcl ρ) s.1 s.2.1 := by
  unfold StepOK at h
  split_ifs at h with hm
  · exact (hOK.slot_ok ρ s.1 s.2.1 (by omega)).2
  · rw [h]
    exact (hOK.dest_ok _ _ hm).1

theorem ttR_self (v : Raw n) : ttR n hOK v v = Ty.diag (n.cut (rcls n hOK v)) := by
  simp [ttR]

theorem ttR_rev (v w : Raw n) : ttR n hOK w v = (ttR n hOK v w).rev := by
  by_cases hvw : v = w
  · subst hvw
    simp [ttR, Ty.rev_diag]
  have hwv : w ≠ v := Ne.symm hvw
  by_cases h1 : IsChild n v w
  · have h2 : ¬ IsChild n w v := not_isChild_both n h1
    simp [ttR, hvw, hwv, h1, h2, Ty.rev_rev]
  by_cases h2 : IsChild n w v
  · simp [ttR, hvw, hwv, h1, h2, Ty.rev_rev]
  by_cases h3 : v.2.2 = [] ∧ w.2.2 = [] ∧ (n.ediag v.1 w.1).isSome
  · obtain ⟨hv, hw, hs⟩ := h3
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    have hτ' := hOK.ediag_rev _ _ _ hτ
    simp [ttR, hvw, hwv, h1, h2, hv, hw, hτ, hτ']
  · have h4 : ¬ (w.2.2 = [] ∧ v.2.2 = [] ∧ (n.ediag w.1 v.1).isSome) := by
      rintro ⟨hw, hv, hs⟩
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
      exact h3 ⟨hv, hw, by rw [hOK.ediag_rev _ _ _ hτ]; rfl⟩
    have hι : ιr n v ≠ ιr n w := fun h => hvw (ιr_inj n h)
    simp only [ttR, hvw, hwv, h1, h2, h3, h4, if_false]
    unfold dfo
    rcases lt_or_gt_of_ne hι with h | h
    · simp [h, not_lt.mpr h.le, Ty.rev_rev]
    · simp [h, not_lt.mpr h.le, Ty.rev_rev]

theorem pathOK_of_isChild {v w : Raw n} (hw : VOK n hOK w) (h : IsChild n v w) :
    VOK n hOK v ∧ ∃ s, w = (v.1, v.2.1, s :: v.2.2) ∧
      StepOK n (recOf n hOK v.1 v.2.2) (consOf n hOK v.1 v.2.2) s := by
  obtain ⟨s, rfl⟩ := (isChild_iff n).mp h
  exact ⟨⟨hw.1, hw.2.1⟩, s, rfl, hw.2.2⟩

theorem rcls_child (v : Raw n) (s : Step n) : rcls n hOK (v.1, v.2.1, s :: v.2.2) = s.2.1 :=
  rcl_recOf_cons n hOK _ _ _

theorem ttR_compat {v w : Raw n} (hv : VOK n hOK v) (hw : VOK n hOK w) (hvw : v ≠ w) :
    n.compat (rcls n hOK v) (ttR n hOK v w) (rcls n hOK w) ∨
      (ttR n hOK v w).rev = n.dflt (rcls n hOK w) (rcls n hOK v) ∨
      ttR n hOK v w = n.dflt (rcls n hOK v) (rcls n hOK w) := by
  by_cases h1 : IsChild n v w
  · obtain ⟨-, s, rfl, hs⟩ := pathOK_of_isChild n hOK hw h1
    left
    simp only [ttR, hvw, h1, if_false, if_true, headTy]
    rw [rcls_child]
    exact stepOK_compat n hOK hs
  by_cases h2 : IsChild n w v
  · obtain ⟨-, s, rfl, hs⟩ := pathOK_of_isChild n hOK hv h2
    left
    simp only [ttR, hvw, h1, h2, if_false, if_true, headTy]
    rw [rcls_child]
    have := stepOK_compat n hOK hs
    exact ⟨this.1, this.2.2.1, this.2.1, this.2.2.2.2, this.2.2.2.1⟩
  by_cases h3 : v.2.2 = [] ∧ w.2.2 = [] ∧ (n.ediag v.1 w.1).isSome
  · obtain ⟨hv', hw', hs⟩ := h3
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    left
    simp only [ttR, hvw, h1, h2, hv', hw', hτ, if_false, Option.isSome_some, and_self, if_true,
      Option.getD_some]
    have := hOK.ediag_compat _ _ _ hτ
    simpa [rcls, recOf, hv', hw'] using this
  · simp only [ttR, hvw, h1, h2, h3, if_false]
    unfold dfo
    split_ifs
    · right; right; rfl
    · right; left; rw [Ty.rev_rev]

include hOK in
theorem compat_of_dflt {q r : Fin n.nC} : n.compat q (n.dflt q r) r := (hOK.dflt_ok q r).1

theorem ttR_src {v w : Raw n} (hv : VOK n hOK v) (hw : VOK n hOK w) :
    (ttR n hOK v w).s = n.cut (rcls n hOK v) := by
  by_cases hvw : v = w
  · subst hvw
    rw [ttR_self]
    rfl
  rcases ttR_compat n hOK hv hw hvw with h | h | h
  · exact h.2.1
  · have := (compat_of_dflt n hOK (q := rcls n hOK w) (r := rcls n hOK v)).2.2.1
    rw [← h] at this
    exact this
  · rw [h]
    exact (compat_of_dflt n hOK).2.1

theorem ttR_dia {v w : Raw n} (hv : VOK n hOK v) (hw : VOK n hOK w) (hvw : v ≠ w) :
    (ttR n hOK v w).dia = false := by
  rcases ttR_compat n hOK hv hw hvw with h | h | h
  · exact h.1
  · have := (compat_of_dflt n hOK (q := rcls n hOK w) (r := rcls n hOK v)).1
    rw [← h] at this
    exact this
  · rw [h]
    exact (compat_of_dflt n hOK).1

/-- The default branch never produces a fixed type at either end. -/
theorem ttR_dfo_not_mem {v w : Raw n} (hvw : v ≠ w) (h1 : ¬ IsChild n v w)
    (h2 : ¬ IsChild n w v) (h3 : ¬ (v.2.2 = [] ∧ w.2.2 = [] ∧ (n.ediag v.1 w.1).isSome)) :
    ttR n hOK v w ∉ n.cmask (rcls n hOK v) := by
  simp only [ttR, hvw, h1, h2, h3, if_false]
  unfold dfo
  split_ifs
  · exact (hOK.dflt_ok _ _).2.1
  · exact (hOK.dflt_ok _ _).2.2

/-! ### Counting the neighbours of a tail vertex -/

theorem encard_TV (P : Raw n → Prop) :
    {w : TV n hOK | P w.1}.encard = {x : Raw n | VOK n hOK x ∧ P x}.encard := by
  rw [← (Subtype.val_injective).encard_image]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨hx, hp⟩
    exact ⟨⟨x, hx⟩, hp, rfl⟩

theorem rslot_zero_of_inf {ρ : Fin n.nR} (h : n.rinf ρ = true) {τ : Ty S} {r : Fin n.nC}
    (ht : n.total (n.rcl ρ) τ r ≠ ⊤) : n.rslot ρ τ r = 0 := by
  by_contra h0
  apply ht
  unfold Node.total
  refine ENat.sum_eq_top.mpr ⟨ρ, by simp, ?_⟩
  simp [Node.mult, h, h0]

theorem cons_spec {v : Raw n} (hv : VOK n hOK v) {τ : Ty S} {r : Fin n.nC}
    (hc : consOf n hOK v.1 v.2.2 = some (τ, r)) :
    τ ∈ n.cmask (rcls n hOK v) ∧ n.total (rcls n hOK v) τ r = ⊤ ∧
      0 < n.rslot (recOf n hOK v.1 v.2.2) τ r := by
  obtain ⟨x, k, l⟩ := v
  cases l with
  | nil => simp [consOf] at hc
  | cons s l =>
    simp only [consOf] at hc
    split_ifs at hc with hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc).symm
    simp only [rcls, rcl_recOf_cons]
    have hstep : StepOK n (recOf n hOK x l) (consOf n hOK x l) s := hv.2.2
    have htot : n.total s.2.1 s.1.rev (n.rcl (recOf n hOK x l)) = ⊤ := by
      unfold StepOK at hstep
      split_ifs at hstep with hs
      · rw [← hOK.banks _ _ _ hs hm]
        exact hstep.1
      · rcases (hOK.dest_ok _ _ hs).2 with h' | h'
        · rw [← hstep] at h'
          exact absurd hm h'
        · rw [← hstep] at h'
          exact h'
    exact ⟨hm, htot, (childRec_spec n hOK _ _ _).2.2 hm htot⟩

theorem rinf_of_ne_nil {v : Raw n} (h : v.2.2 ≠ []) :
    n.rinf (recOf n hOK v.1 v.2.2) = true := by
  obtain ⟨x, k, l⟩ := v
  cases l with
  | nil => exact absurd rfl h
  | cons s l => exact rinf_recOf_cons n hOK _ _ _

/-- The four kinds of neighbours of `v` of a fixed type. -/
theorem nbr_eq {v : Raw n} (hv : VOK n hOK v) {τ : Ty S} (hτ : τ ∈ n.cmask (rcls n hOK v)) :
    {x : Raw n | VOK n hOK x ∧ ttR n hOK v x = τ} =
      (({x | x = v ∧ τ = Ty.diag (n.cut (rcls n hOK v))} ∪
        {x | VOK n hOK x ∧ IsChild n v x ∧ headTy n x.2.2 = τ}) ∪
        {x | VOK n hOK x ∧ IsChild n x v ∧ (headTy n v.2.2).rev = τ}) ∪
        {x | VOK n hOK x ∧ v.2.2 = [] ∧ x.2.2 = [] ∧ n.ediag v.1 x.1 = some τ} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨hx, h⟩
    by_cases h0 : v = x
    · subst h0
      left; left; left
      rw [ttR_self] at h
      exact ⟨rfl, h.symm⟩
    by_cases h1 : IsChild n v x
    · simp only [ttR, h0, h1, if_false, if_true] at h
      left; left; right
      exact ⟨hx, h1, h⟩
    by_cases h2 : IsChild n x v
    · simp only [ttR, h0, h1, h2, if_false, if_true] at h
      left; right
      exact ⟨hx, h2, h⟩
    by_cases h3 : v.2.2 = [] ∧ x.2.2 = [] ∧ (n.ediag v.1 x.1).isSome
    · obtain ⟨hv', hx', hs⟩ := h3
      obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hs
      simp only [ttR, h0, h1, h2, hv', hx', hσ, if_false, Option.isSome_some, and_self,
        if_true, Option.getD_some] at h
      right
      exact ⟨hx, hv', hx', h ▸ hσ⟩
    · exact absurd (h ▸ hτ) (ttR_dfo_not_mem n hOK h0 h1 h2 h3)
  · rintro (((⟨rfl, h⟩ | ⟨hx, h1, h⟩) | ⟨hx, h2, h⟩) | ⟨hx, hv', hx', hσ⟩)
    · exact ⟨hv, by rw [ttR_self, h]⟩
    · refine ⟨hx, ?_⟩
      simp only [ttR, isChild_ne n h1, h1, if_false, if_true]
      exact h
    · refine ⟨hx, ?_⟩
      have h0 : v ≠ x := (isChild_ne n h2).symm
      simp only [ttR, h0, not_isChild_both n h2, h2, if_false, if_true]
      exact h
    · refine ⟨hx, ?_⟩
      have h0 : v ≠ x := by
        rintro rfl
        exact (hOK.ediag_ind _ _ _ hσ).2.2 rfl
      have h1 : ¬ IsChild n v x := fun h => h.2.2.2 hx'
      have h2 : ¬ IsChild n x v := fun h => h.2.2.2 hv'
      simp [ttR, h0, h1, h2, hv', hx', hσ]

theorem encard_children {v : Raw n} (hv : VOK n hOK v) {τ : Ty S}
    (hτ : τ ∈ n.cmask (rcls n hOK v)) :
    {x | VOK n hOK x ∧ IsChild n v x ∧ headTy n x.2.2 = τ}.encard =
      ((∑ r, if n.total (rcls n hOK v) τ r = ⊤ then
        n.rslot (recOf n hOK v.1 v.2.2) τ r - cdec n (consOf n hOK v.1 v.2.2) τ r else 0 : ℕ) :
        ℕ∞) := by
  set ρ := recOf n hOK v.1 v.2.2
  set c := consOf n hOK v.1 v.2.2
  set q := rcls n hOK v
  let g : Fin n.nC × ℕ → Raw n := fun x => (v.1, v.2.1, (τ, x.1, x.2) :: v.2.2)
  have hg : Function.Injective g := by
    intro a b hab
    have h1 := (List.cons.inj (Prod.mk.inj (Prod.mk.inj hab).2).2).1
    exact (Prod.mk.inj h1).2
  have hset : {x | VOK n hOK x ∧ IsChild n v x ∧ headTy n x.2.2 = τ} =
      g '' {x | n.total q τ x.1 = ⊤ ∧ x.2 + cdec n c τ x.1 < n.rslot ρ τ x.1} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hx, h1, h⟩
      obtain ⟨-, s, rfl, hs⟩ := pathOK_of_isChild n hOK hx h1
      simp only [headTy] at h
      subst h
      unfold StepOK at hs
      split_ifs at hs with hm
      · exact ⟨(s.2.1, s.2.2), hs, rfl⟩
      · exact absurd hτ hm
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨hv.1, hv.2, ?_⟩, (isChild_iff n).mpr ⟨_, rfl⟩, rfl⟩
      show StepOK n ρ c (τ, y.1, y.2)
      unfold StepOK
      split_ifs with hm
      · exact hy
      · exact absurd hτ hm
  rw [hset, hg.encard_image, encard_eq_sum_fibers Prod.fst, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have : {x : Fin n.nC × ℕ | x ∈ {x | n.total q τ x.1 = ⊤ ∧ x.2 + cdec n c τ x.1 <
      n.rslot ρ τ x.1} ∧ x.1 = r} =
      (fun j => (r, j)) '' {j | n.total q τ r = ⊤ ∧ j + cdec n c τ r < n.rslot ρ τ r} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨x.2, h, rfl⟩
    · rintro ⟨j, h, rfl⟩
      exact ⟨h, rfl⟩
  have hinj : Function.Injective (fun j : ℕ => (r, j)) := fun a b h => (Prod.mk.inj h).2
  rw [this, hinj.encard_image]
  split_ifs with ht
  · simp only [ht, true_and]
    exact encard_lt_sub _ _
  · simp [ht]

theorem encard_parent {v : Raw n} (hv : VOK n hOK v) {τ : Ty S}
    (hτ : τ ∈ n.cmask (rcls n hOK v)) :
    {x | VOK n hOK x ∧ IsChild n x v ∧ (headTy n v.2.2).rev = τ}.encard =
      ((∑ r, cdec n (consOf n hOK v.1 v.2.2) τ r : ℕ) : ℕ∞) := by
  obtain ⟨x0, k, l⟩ := v
  cases l with
  | nil =>
    have : {x : Raw n | VOK n hOK x ∧ IsChild n x (x0, k, []) ∧
        (headTy n ([] : List (Step n))).rev = τ} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h, -⟩
      exact h.2.2.2 rfl
    simp [this, consOf, cdec]
  | cons s l =>
    have hq : rcls n hOK (x0, k, s :: l) = s.2.1 := rcl_recOf_cons n hOK _ _ _
    rw [hq] at hτ
    have hpar : ∀ x, IsChild n x (x0, k, s :: l) ↔ x = (x0, k, l) := by
      intro x
      constructor
      · intro h
        obtain ⟨t, ht⟩ := (isChild_iff n).mp h
        simp only [Prod.mk.injEq, List.cons.injEq] at ht
        obtain ⟨h1, h2, -, h4⟩ := ht
        obtain ⟨a, b, c⟩ := x
        simp only at h1 h2 h4
        subst h1 h2 h4
        rfl
      · rintro rfl
        exact (isChild_iff n).mpr ⟨s, rfl⟩
    have hvp : VOK n hOK (x0, k, l) := ⟨hv.1, hv.2.1⟩
    by_cases hs : s.1.rev = τ
    · have : {x : Raw n | VOK n hOK x ∧ IsChild n x (x0, k, s :: l) ∧
          (headTy n (s :: l)).rev = τ} = {(x0, k, l)} := by
        ext x
        constructor
        · rintro ⟨-, h, -⟩
          exact (hpar x).mp h
        · intro hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨hvp, (hpar _).mpr rfl, hs⟩
      rw [this, Set.encard_singleton]
      have hc : consOf n hOK x0 (s :: l) = some (τ, n.rcl (recOf n hOK x0 l)) := by
        simp only [consOf]
        rw [if_pos (hs ▸ hτ), hs]
      rw [hc]
      simp only [cdec, Option.some.injEq, Prod.mk.injEq, true_and]
      rw [Finset.sum_ite_eq]
      simp
    · have : {x : Raw n | VOK n hOK x ∧ IsChild n x (x0, k, s :: l) ∧
          (headTy n (s :: l)).rev = τ} = ∅ := by
        ext x
        simp [headTy, hs]
      rw [this, Set.encard_empty]
      have hc : ∀ r, cdec n (consOf n hOK x0 (s :: l)) τ r = 0 := by
        intro r
        unfold cdec
        rw [if_neg]
        simp only [consOf]
        split_ifs with h1
        · simp only [Option.some.injEq, Prod.mk.injEq, not_and]
          intro h
          exact absurd h hs
        · simp
      simp [hc]

theorem encard_ediag {v : Raw n} (hv : VOK n hOK v) {τ : Ty S}
    (hτ : τ ∈ n.cmask (rcls n hOK v)) :
    {x | VOK n hOK x ∧ v.2.2 = [] ∧ x.2.2 = [] ∧ n.ediag v.1 x.1 = some τ}.encard =
      ((∑ r, if n.total (rcls n hOK v) τ r ≠ ⊤ then n.rslot (recOf n hOK v.1 v.2.2) τ r
        else 0 : ℕ) : ℕ∞) := by
  have hzero : (n.rinf (recOf n hOK v.1 v.2.2) = true) →
      (∑ r, if n.total (rcls n hOK v) τ r ≠ ⊤ then n.rslot (recOf n hOK v.1 v.2.2) τ r
        else 0 : ℕ) = 0 := by
    intro hinf
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with ht
    · exact rslot_zero_of_inf n hinf ht
    · rfl
  by_cases hl : v.2.2 = []
  · by_cases hinf : n.rinf v.1 = true
    · have : {x : Raw n | VOK n hOK x ∧ v.2.2 = [] ∧ x.2.2 = [] ∧ n.ediag v.1 x.1 = some τ} =
          ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, -, -, h⟩
        have := (hOK.ediag_ind _ _ _ h).1
        rw [hinf] at this
        exact Bool.noConfusion this
      rw [this, Set.encard_empty]
      have h2 : recOf n hOK v.1 v.2.2 = v.1 := by rw [hl]; rfl
      rw [hzero (by rw [h2]; exact hinf)]
      rfl
    · have hinf' : n.rinf v.1 = false := by simpa using hinf
      have h2 : recOf n hOK v.1 v.2.2 = v.1 := by rw [hl]; rfl
      have hq : rcls n hOK v = n.rcl v.1 := by simp [rcls, h2]
      let g : Fin n.nR → Raw n := fun j => (j, 0, [])
      have hg : Function.Injective g := fun a b h => (Prod.mk.inj h).1
      have hset : {x : Raw n | VOK n hOK x ∧ v.2.2 = [] ∧ x.2.2 = [] ∧
          n.ediag v.1 x.1 = some τ} = g '' {j | n.ediag v.1 j = some τ} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨hx, -, hx', h⟩
          refine ⟨x.1, h, ?_⟩
          have hk : x.2.1 = 0 := by
            rcases hx.1 with h' | h'
            · have := (hOK.ediag_ind _ _ _ h).2.1
              rw [h'] at this
              exact Bool.noConfusion this
            · exact h'
          obtain ⟨a, b, c⟩ := x
          simp only at hk hx'
          subst hk hx'
          rfl
        · rintro ⟨j, h, rfl⟩
          refine ⟨⟨Or.inr rfl, trivial⟩, hl, rfl, h⟩
      rw [hset, hg.encard_image, encard_eq_sum_fibers n.rcl, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [h2, hq]
      rw [hq] at hτ
      have := hOK.ediag_cons v.1 hinf' τ hτ r
      rw [← this, ← Set.encard_coe_eq_coe_finsetCard]
      congr 1
      ext j
      simp [and_comm]
  · have : {x : Raw n | VOK n hOK x ∧ v.2.2 = [] ∧ x.2.2 = [] ∧ n.ediag v.1 x.1 = some τ} =
        ∅ := by
      ext x
      simp [hl]
    rw [this, Set.encard_empty, hzero (rinf_of_ne_nil n hOK hl)]
    rfl

/-- **Fixed coordinates of a tail vertex.** -/
theorem count_fixed {v : Raw n} (hv : VOK n hOK v) {τ : Ty S}
    (hτ : τ ∈ n.cmask (rcls n hOK v)) :
    {x : Raw n | VOK n hOK x ∧ ttR n hOK v x = τ}.encard =
      (((if τ = Ty.diag (n.cut (rcls n hOK v)) then 1 else 0) +
        ∑ r, n.rslot (recOf n hOK v.1 v.2.2) τ r : ℕ) : ℕ∞) := by
  rw [nbr_eq n hOK hv hτ]
  have hd1 : Disjoint {x : Raw n | x = v ∧ τ = Ty.diag (n.cut (rcls n hOK v))}
      {x | VOK n hOK x ∧ IsChild n v x ∧ headTy n x.2.2 = τ} := by
    rw [Set.disjoint_left]
    rintro x ⟨rfl, -⟩ ⟨-, h, -⟩
    exact isChild_ne n h rfl
  have hd2 : Disjoint ({x : Raw n | x = v ∧ τ = Ty.diag (n.cut (rcls n hOK v))} ∪
      {x | VOK n hOK x ∧ IsChild n v x ∧ headTy n x.2.2 = τ})
      {x | VOK n hOK x ∧ IsChild n x v ∧ (headTy n v.2.2).rev = τ} := by
    rw [Set.disjoint_left]
    rintro x (⟨rfl, -⟩ | ⟨-, h, -⟩) ⟨-, h', -⟩
    · exact isChild_ne n h' rfl
    · exact not_isChild_both n h h'
  have hd3 : Disjoint (({x : Raw n | x = v ∧ τ = Ty.diag (n.cut (rcls n hOK v))} ∪
      {x | VOK n hOK x ∧ IsChild n v x ∧ headTy n x.2.2 = τ}) ∪
      {x | VOK n hOK x ∧ IsChild n x v ∧ (headTy n v.2.2).rev = τ})
      {x | VOK n hOK x ∧ v.2.2 = [] ∧ x.2.2 = [] ∧ n.ediag v.1 x.1 = some τ} := by
    rw [Set.disjoint_left]
    rintro x ((⟨rfl, -⟩ | ⟨-, h, -⟩) | ⟨-, h, -⟩) ⟨-, hv', hx', hσ⟩
    · exact (hOK.ediag_ind _ _ _ hσ).2.2 rfl
    · exact h.2.2.2 hx'
    · exact h.2.2.2 hv'
  rw [Set.encard_union_eq hd3, Set.encard_union_eq hd2, Set.encard_union_eq hd1,
    encard_children n hOK hv hτ, encard_parent n hOK hv hτ, encard_ediag n hOK hv hτ]
  have hD : {x : Raw n | x = v ∧ τ = Ty.diag (n.cut (rcls n hOK v))}.encard =
      ((if τ = Ty.diag (n.cut (rcls n hOK v)) then 1 else 0 : ℕ) : ℕ∞) := by
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [hD]
  simp only [← Nat.cast_add]
  congr 1
  rw [add_assoc, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  set c := consOf n hOK v.1 v.2.2
  have hcd : cdec n c τ r = 1 → n.total (rcls n hOK v) τ r = ⊤ ∧
      0 < n.rslot (recOf n hOK v.1 v.2.2) τ r := by
    intro h1
    have hc : c = some (τ, r) := by
      by_contra h'
      simp [cdec, h'] at h1
    exact (cons_spec n hOK hv hc).2
  have hle : cdec n c τ r ≤ 1 := by unfold cdec; split_ifs <;> omega
  by_cases ht : n.total (rcls n hOK v) τ r = ⊤
  · rw [if_pos ht, if_neg (show ¬ (n.total (rcls n hOK v) τ r ≠ ⊤) from fun h => h ht)]
    rcases Nat.lt_or_ge (cdec n c τ r) 1 with h | h
    · omega
    · have := (hcd (by omega)).2
      omega
  · rw [if_neg ht, if_pos (show n.total (rcls n hOK v) τ r ≠ ⊤ from ht)]
    have : cdec n c τ r = 0 := by
      rcases Nat.lt_or_ge (cdec n c τ r) 1 with h | h
      · omega
      · exact absurd (hcd (by omega)).1 ht
    omega

/-- **Unbounded coordinates of a tail vertex.** -/
theorem count_unb {v : Raw n} (hv : VOK n hOK v) {τ : Ty S}
    (hτ : τ ∉ n.cmask (rcls n hOK v)) :
    {x : Raw n | VOK n hOK x ∧ ttR n hOK v x = τ}.encard = ⊤ := by
  rw [Set.encard_eq_top_iff]
  let g : ℕ → Raw n := fun j => (v.1, v.2.1, (τ, n.dest (rcls n hOK v) τ, j) :: v.2.2)
  have hg : Function.Injective g := by
    intro a b h
    simp only [g, Prod.mk.injEq, List.cons.injEq, true_and] at h
    exact h.1
  refine Set.infinite_of_injective_forall_mem hg fun j => ?_
  have hc : IsChild n v (g j) := (isChild_iff n).mpr ⟨_, rfl⟩
  refine ⟨⟨hv.1, hv.2, ?_⟩, ?_⟩
  · show StepOK n (recOf n hOK v.1 v.2.2) (consOf n hOK v.1 v.2.2)
      (τ, n.dest (rcls n hOK v) τ, j)
    unfold StepOK
    split_ifs with hm
    · exact absurd hm hτ
    · rfl
  · simp only [ttR, isChild_ne n hc, hc, if_false, if_true]
    rfl

/-- The number of vertices carrying a record is its multiplicity. -/
theorem count_rec (ρ : Fin n.nR) :
    {x : Raw n | VOK n hOK x ∧ recOf n hOK x.1 x.2.2 = ρ}.encard = n.mult ρ := by
  unfold Node.mult
  split_ifs with hinf
  · rw [Set.encard_eq_top_iff]
    let g : ℕ → Raw n := fun k => (ρ, k, [])
    have hg : Function.Injective g := fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).1
    exact Set.infinite_of_injective_forall_mem hg fun k => ⟨⟨Or.inl hinf, trivial⟩, rfl⟩
  · have : {x : Raw n | VOK n hOK x ∧ recOf n hOK x.1 x.2.2 = ρ} = {(ρ, 0, [])} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, h⟩
        obtain ⟨a, k, l⟩ := x
        cases l with
        | nil =>
          simp only [recOf] at h
          subst h
          rcases hx.1 with h' | h'
          · exact absurd h' hinf
          · simp only at h'
            subst h'
            rfl
        | cons s l =>
          have := rinf_recOf_cons n hOK a s l
          rw [h] at this
          exact absurd this hinf
      · rintro rfl
        exact ⟨⟨Or.inr rfl, trivial⟩, rfl⟩
    rw [this, Set.encard_singleton]

end Forest

/-! ## The realization -/

section Realization

variable (n : Node S) (hOK : n.OK)

/-- The domain: the core and the tail. -/
abbrev Dom := Fin n.nH ⊕ TV n hOK

/-- The record of a tail vertex. -/
def trec (v : TV n hOK) : Fin n.nR := recOf n hOK v.1.1 v.1.2.2

/-- Unary types. -/
def gut : Dom n hOK → UT S
  | .inl h => n.hut h
  | .inr v => n.cut (rcls n hOK v.1)

/-- 2-types. -/
def gtt : Dom n hOK → Dom n hOK → Ty S
  | .inl h, .inl h' => n.hd h h'
  | .inl h, .inr v => (n.rpat (trec n hOK v) h).rev
  | .inr v, .inl h => n.rpat (trec n hOK v) h
  | .inr v, .inr w => ttR n hOK v.1 w.1

theorem coh_g : Coh (gut n hOK) (gtt n hOK) where
  diag a := by
    cases a with
    | inl h => exact hOK.core_diag h
    | inr v => exact ttR_self n hOK v.1
  rev a b := by
    cases a <;> cases b
    · exact hOK.core_rev _ _
    · rfl
    · simp [gtt, Ty.rev_rev]
    · exact ttR_rev n hOK _ _
  src a b := by
    cases a <;> cases b
    · exact hOK.core_src _ _
    · exact hOK.pat_tgt _ _
    · exact hOK.pat_src _ _
    · exact ttR_src n hOK (Subtype.prop _) (Subtype.prop _)
  off a b hab := by
    cases a <;> cases b
    · exact hOK.core_off _ _ (fun h => hab (by rw [h]))
    · exact hOK.pat_off _ _
    · exact hOK.pat_off _ _
    · exact ttR_dia n hOK (Subtype.prop _) (Subtype.prop _)
        (fun h => hab (by rw [Subtype.ext h]))

/-- The structure realizing the node. -/
def M₀ : ℕ → List (Dom n hOK) → Prop := realM (gut n hOK) (gtt n hOK) n.nulv

/-- The origin of an element: its core vertex or its record. -/
def orig : Dom n hOK → Fin n.nH ⊕ Fin n.nR
  | .inl h => .inl h
  | .inr v => .inr (trec n hOK v)

theorem count_trec (P : Fin n.nR → Prop) [DecidablePred P] :
    {v : TV n hOK | P (trec n hOK v)}.encard = ∑ ρ, if P ρ then n.mult ρ else 0 := by
  rw [encard_eq_sum_fibers (trec n hOK)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  split_ifs with hρ
  · rw [← count_rec n hOK ρ, ← encard_TV n hOK (fun x => recOf n hOK x.1 x.2.2 = ρ)]
    congr 1
    ext v
    simp only [Set.mem_setOf_eq, trec]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hρ, h⟩
  · have : {v : TV n hOK | v ∈ {v | P (trec n hOK v)} ∧ trec n hOK v = ρ} = ∅ := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h h'
      exact hρ (h' ▸ h)
    rw [this, Set.encard_empty]

theorem prof_M₀ (a : Dom n hOK) :
    prof S (M₀ n hOK) a = Sum.elim n.profH n.profR (orig n hOK a) := by
  funext τ
  rw [M₀, prof_realM _ (coh_g n hOK), encard_sum_set]
  cases a with
  | inl h =>
    simp only [orig, Sum.elim_inl, Node.profH, gtt]
    rw [encard_fin_filter, count_trec n hOK (fun ρ => (n.rpat ρ h).rev = τ)]
  | inr v =>
    simp only [orig, Sum.elim_inr, gtt]
    rw [encard_fin_filter, encard_TV n hOK (fun x => ttR n hOK v.1 x = τ)]
    have hq : n.rcl (trec n hOK v) = rcls n hOK v.1 := rfl
    unfold Node.profR
    rw [hq]
    by_cases hτ : τ ∈ n.cmask (rcls n hOK v.1)
    · rw [if_pos hτ, count_fixed n hOK v.2 hτ]
      unfold trec
      push_cast
      ring
    · rw [if_neg hτ, count_unb n hOK v.2 hτ]
      simp

theorem utOf_M₀ (a : Dom n hOK) :
    utOf S (M₀ n hOK) a = Sum.elim n.hut (fun ρ => n.cut (n.rcl ρ)) (orig n hOK a) := by
  rw [M₀, utOf_realM _ (coh_g n hOK)]
  cases a <;> rfl

theorem nulvOf_M₀ : nulvOf (M₀ n hOK) = n.nulv := nulvOf_realM _

theorem realized_M₀ (υ : UT S) : realizedOf (M₀ n hOK) S υ ↔ n.realized υ := by
  simp only [realizedOf, utOf_M₀, Node.realized]
  constructor
  · rintro ⟨a, rfl⟩
    cases a with
    | inl h => exact Or.inl ⟨h, rfl⟩
    | inr v => exact Or.inr ⟨trec n hOK v, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨ρ, rfl⟩)
    · exact ⟨.inl h, rfl⟩
    · exact ⟨.inr ⟨(ρ, 0, []), Or.inr rfl, trivial⟩, rfl⟩

theorem cnt_M₀ (U : UT S → Prop) : {a | U (utOf S (M₀ n hOK) a)}.encard = n.cnt U := by
  simp only [utOf_M₀]
  rw [encard_sum_set]
  simp only [orig, Sum.elim_inl, Sum.elim_inr, Node.cnt]
  rw [encard_fin_filter, count_trec n hOK (fun ρ => U (n.cut (n.rcl ρ)))]

theorem nonempty_Dom : Nonempty (Dom n hOK) := by
  rcases hOK.nonempty with h | h
  · exact ⟨.inl ⟨0, h⟩⟩
  · exact ⟨.inr ⟨(⟨0, h⟩, 0, []), Or.inr rfl, trivial⟩⟩

end Realization

/-- **Realization of a node.** A node passing the local checks is realized by a countable
structure whose elements have the computed profiles and unary types. -/
theorem realize (n : Node S) (hOK : n.OK) :
    ∃ (A : Type) (_ : Countable A) (_ : Nonempty A) (M : ℕ → List A → Prop)
      (o : A → Fin n.nH ⊕ Fin n.nR),
      (∀ a, prof S M a = Sum.elim n.profH n.profR (o a)) ∧
      (∀ a, utOf S M a = Sum.elim n.hut (fun ρ => n.cut (n.rcl ρ)) (o a)) ∧
      nulvOf M = n.nulv ∧ (∀ υ, realizedOf M S υ ↔ n.realized υ) ∧
      ∀ U : UT S → Prop, {a | U (utOf S M a)}.encard = n.cnt U :=
  ⟨Dom n hOK, inferInstance, nonempty_Dom n hOK, M₀ n hOK, orig n hOK, prof_M₀ n hOK,
    utOf_M₀ n hOK, nulvOf_M₀ n hOK, realized_M₀ n hOK, cnt_M₀ n hOK⟩

end AlgUpper

end OpenProblems
