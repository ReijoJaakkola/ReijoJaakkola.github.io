import OpenProblems.PBML.CountNorm

/-!
# Certificates for graded `PML(p, s, ¬)`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:count`, upper bound,
§§"Partition into products" and "Encoding all cells". This file defines the certificates and
their validity; `CountSound.lean` and `CountComplete.lean` prove that a formula is satisfiable
iff it has a valid certificate.

* `cutK φ = max(1, largest threshold)`; the cutoffs are `H = 32 (K + 1)²` (`Count.H`) and
  `B = 8 (K + 1)²` (`Count.B`).
* Only the relation symbols used by `φ` get data (`ORel φ`); the others are interpreted as empty.
* A *part* is a Boolean type with an index `< H + 1`; the certificate declares each part unused, a
  singleton, or large (`Kind`). A *cell* is a used symbol with a part at every position.
* A *profile* records a part, a bit for every cell (case 2) and a value `e ∈ {0, …, K}` for every
  cell and position (case 4). The certificate lists `dn` distinguished elements with their
  profiles and gives a multiplicity `mult p ∈ ℕ ∪ {∞}` of undistinguished elements for every
  profile; populations and degree totals are sums `esum` weighted by these multiplicities.
* Per cell, the case is read off from the kinds of its parts and the flags `bnd c s i` ("some
  listed diamond of sign `s` with source `i` matches the cell and is false at position `i`"),
  which depend only on the types: no large position (case 1, the sign `sgn0` of the unique tuple),
  one large position (case 2, the bits), at least two large positions with no bounded sign
  (case 3), or a bounded sign `redSign c` (case 4: an explicit list `lst` of at most `B` red tuples
  of distinguished elements if `small c`, otherwise a red total `MQ c > B` with the values `e`).
* `credit c i s e` is the contribution credited to the element `e` at position `i` of the cell `c`
  for the sign `s`: exact degrees in cases 1, 2 and for the listed tuples, `e` for the red sign in
  the large case 4, and `K` for an unbounded sign in cases 3 and 4. Cells with an unused part get
  credit `0`.
* `Valid` collects the checks of the manuscript: consistency of the realized types, the input in
  some realized type, the size condition on every part, the rejection of cells with two bounded
  signs (Lemma `mod:lem:polar`), the list and mass conditions `(mod:eq:mass)` of case 4, and the
  truth checks: for every element and listed diamond the credited sum over the matching cells is
  at least the threshold if the diamond is true in the element's type and below it otherwise.

Differences from the manuscript: every part has an index (unused indices have kind `none`), the
profiles are full tables over all cells, and a false check is the strict inequality
`∑ credit < h` (so a false diamond of grade `0` is rejected).
-/

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model)

namespace CountUp

open Count (H B)

variable {σ : Sig}

/-! ### The cutoff `K` -/

/-- The largest threshold of a graded formula (`0` if there is none). -/
def maxThr : GFml σ → ℕ
  | .prop _ => 0
  | .neg ψ => maxThr ψ
  | .conj ψ χ => max (maxThr ψ) (maxThr χ)
  | .gdia h _ _ args => max h (Finset.univ.sup fun j => maxThr (args j))

theorem le_maxThr (φ : GFml σ) : ∀ {h : ℕ} {R : σ.Sym} {ws : List PML.Op}
    {args : Fin (σ.nargs R + 1) → GFml σ}, GFml.gdia h R ws args ∈ gsubs φ → h ≤ maxThr φ := by
  induction φ with
  | prop P =>
    intro h R ws args hm
    simp only [gsubs, List.mem_singleton] at hm
    cases hm
  | neg ψ ih =>
    intro h R ws args hm
    simp only [gsubs, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact ih hm
  | conj ψ χ ih1 ih2 =>
    intro h R ws args hm
    simp only [gsubs, List.mem_cons, List.mem_append] at hm
    rcases hm with hm | hm | hm
    · cases hm
    · exact (ih1 hm).trans (le_max_left _ _)
    · exact (ih2 hm).trans (le_max_right _ _)
  | gdia h' R' ws' args' ih =>
    intro h R ws args hm
    simp only [gsubs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hm
    rcases hm with hm | ⟨j, hm⟩
    · have := (GFml.gdia.inj hm).1
      subst this
      exact le_max_left _ _
    · exact (ih j hm).trans ((Finset.le_sup (f := fun j => maxThr (args' j))
        (Finset.mem_univ j)).trans (le_max_right _ _))

theorem maxThr_lt (φ : GFml σ) : maxThr φ < 2 ^ φ.size := by
  induction φ with
  | prop P => simp [maxThr, GFml.size]
  | neg ψ ih =>
    simp only [maxThr, GFml.size]
    exact ih.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  | conj ψ χ ih1 ih2 =>
    simp only [maxThr, GFml.size]
    exact max_lt (ih1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (ih2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  | gdia h R ws args ih =>
    simp only [maxThr, GFml.size]
    refine max_lt ((Nat.lt_size_self h).trans_le (Nat.pow_le_pow_right (by norm_num)
      (by omega))) ?_
    rw [Finset.sup_lt_iff (by positivity)]
    intro j _
    refine (ih j).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    have := Finset.single_le_sum (f := fun j => (args j).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega

/-- The cutoff `K = max(1, largest threshold)`. -/
def cutK (φ : GFml σ) : ℕ := max 1 (maxThr φ)

theorem one_le_cutK (φ : GFml σ) : 1 ≤ cutK φ := le_max_left _ _

theorem thr_le_cutK {φ : GFml σ} {h : ℕ} {R : σ.Sym} {ws : List PML.Op}
    {args : Fin (σ.nargs R + 1) → GFml σ} (hm : GFml.gdia h R ws args ∈ gsubs φ) :
    h ≤ cutK φ :=
  (le_maxThr φ hm).trans (le_max_right _ _)

theorem cutK_le (φ : GFml σ) : cutK φ ≤ 2 ^ φ.size :=
  max_le (Nat.one_le_two_pow) (maxThr_lt φ).le

/-! ### Used relation symbols -/

/-- The relation symbols used by the graded diamonds of `φ`. -/
def ORel (φ : GFml σ) : Type :=
  {R : σ.Sym // ∃ (h : ℕ) (ws : List PML.Op) (args : Fin (σ.nargs R + 1) → GFml σ),
    GFml.gdia h R ws args ∈ gsubs φ}

namespace ORel

variable {φ : GFml σ}

theorem exists_idx (R : ORel φ) : ∃ i : Fin (gnL φ), ∃ (h : ℕ) (ws : List PML.Op)
    (args : Fin (σ.nargs R.1 + 1) → GFml σ), (gsubs φ).get i = GFml.gdia h R.1 ws args := by
  obtain ⟨h, ws, args, hm⟩ := R.2
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
  exact ⟨i, h, ws, args, hi⟩

/-- The index of an occurrence of the symbol. -/
noncomputable def idx (R : ORel φ) : Fin (gnL φ) := (exists_idx R).choose

theorem idx_injective : Function.Injective (idx (φ := φ)) := by
  intro R R' hRR'
  obtain ⟨h, ws, args, e1⟩ := (exists_idx R).choose_spec
  obtain ⟨h', ws', args', e2⟩ := (exists_idx R').choose_spec
  have e1' : (gsubs φ).get (idx R) = GFml.gdia h R.1 ws args := e1
  have e2' : (gsubs φ).get (idx R') = GFml.gdia h' R'.1 ws' args' := e2
  rw [hRR', e2'] at e1'
  exact Subtype.ext (GFml.gdia.inj e1').2.1.symm

noncomputable instance : Fintype (ORel φ) := Fintype.ofInjective _ idx_injective

theorem card_le : Fintype.card (ORel φ) ≤ gnL φ := by
  simpa using Fintype.card_le_of_injective _ (idx_injective (φ := φ))

theorem arity_le (R : ORel φ) : σ.nargs R.1 + 2 ≤ φ.size := by
  obtain ⟨h, ws, args, hm⟩ := R.2
  exact arity_le_size hm

end ORel

/-! ### Parts, cells and profiles -/

/-- Parts: a Boolean type with an index below `H + 1`. -/
abbrev Part (φ : GFml σ) := GType φ × Fin (H (cutK φ) + 1)

/-- The kind of a part: unused, a singleton, or large (more than `H` elements). -/
inductive Kind
  | none
  | one
  | many
  deriving DecidableEq

/-- Cells: a used relation symbol with a part at every position. -/
abbrev Cell (φ : GFml σ) := Σ R : ORel φ, (Fin (σ.nargs R.1 + 2) → Part φ)

/-- The profile of an element: its part, a bit for every cell, and a value in `{0, …, K}` for
every cell and position. -/
@[ext]
structure Profile (φ : GFml σ) where
  /-- The part. -/
  part : Part φ
  /-- The bits of case 2. -/
  bit : Cell φ → Bool
  /-- The red values of case 4. -/
  ev : (c : Cell φ) → Fin (σ.nargs c.1.1 + 2) → Fin (cutK φ + 1)

open Classical in
/-- Profiles as triples. -/
def Profile.equiv (φ : GFml σ) : (Part φ × (Cell φ → Bool) ×
    ((c : Cell φ) → Fin (σ.nargs c.1.1 + 2) → Fin (cutK φ + 1))) ≃ Profile φ where
  toFun q := ⟨q.1, q.2.1, q.2.2⟩
  invFun p := (p.part, p.bit, p.ev)
  left_inv _ := rfl
  right_inv _ := rfl

instance (φ : GFml σ) : Finite (Profile φ) := Finite.of_equiv _ (Profile.equiv φ)

noncomputable instance (φ : GFml σ) : Fintype (Profile φ) := Fintype.ofFinite _

/-- A certificate. -/
structure Cert (φ : GFml σ) where
  /-- The number of distinguished elements. -/
  dn : ℕ
  /-- Their profiles. -/
  dprof : Fin dn → Profile φ
  /-- The kinds of the parts. -/
  kind : Part φ → Kind
  /-- Case 1: the sign of the unique tuple. -/
  sgn0 : Cell φ → Bool
  /-- Case 4: whether the red tuples are listed. -/
  small : Cell φ → Bool
  /-- Case 4: the listed red tuples. -/
  lst : (c : Cell φ) → Finset (Fin (σ.nargs c.1.1 + 2) → Fin dn)
  /-- Case 4: the red total. -/
  MQ : Cell φ → ℕ∞
  /-- The multiplicities of the profiles among undistinguished elements. -/
  mult : Profile φ → ℕ∞

/-! ### Bounded signs -/

section Flags

variable {φ : GFml σ}

/-- The sign `s` is bounded at position `i` of the cell `c`: some listed diamond of sign `s`
with source `i` matches the cell and is false in the type at position `i`. -/
def bnd (c : Cell φ) (s : Bool) (i : Fin (σ.nargs c.1.1 + 2)) : Prop :=
  ∃ (h : ℕ) (ws : List PML.Op) (args : Fin (σ.nargs c.1.1 + 1) → GFml σ),
    GFml.gdia h c.1.1 ws args ∈ gsubs φ ∧ (!wneg ws) = s ∧
    (wperm (σ.nargs c.1.1) ws).symm 0 = i ∧
    c.2 ∈ matching Prod.fst c.1.1 ws args (c.2 i) ∧
    ¬ holds φ (c.2 i).1 (.gdia h c.1.1 ws args)

/-- The sign `s` is bounded at some position. -/
def bndSome (c : Cell φ) (s : Bool) : Prop := ∃ i, bnd c s i

open Classical in
/-- The red sign of a cell: `true` if it is bounded somewhere, `false` otherwise. -/
noncomputable def redSign (c : Cell φ) : Bool := decide (bndSome c true)

/-- A false diamond bounds its sign at its source in every matching cell. -/
theorem bnd_of_false {h : ℕ} {R : σ.Sym} {ws : List PML.Op}
    {args : Fin (σ.nargs R + 1) → GFml σ} (hm : GFml.gdia h R ws args ∈ gsubs φ)
    {X : Part φ} (hX : ¬ holds φ X.1 (.gdia h R ws args)) {Q : Fin (σ.nargs R + 2) → Part φ}
    (hQ : Q ∈ matching Prod.fst R ws args X) :
    bnd (⟨⟨R, h, ws, args, hm⟩, Q⟩ : Cell φ) (!wneg ws) ((wperm (σ.nargs R) ws).symm 0) := by
  classical
  have hQ' := hQ
  simp only [matching, Finset.mem_filter, Finset.mem_univ, true_and] at hQ'
  refine ⟨h, ws, args, hm, rfl, rfl, ?_, ?_⟩
  · show Q ∈ matching Prod.fst R ws args (Q ((wperm (σ.nargs R) ws).symm 0))
    rw [hQ'.1]
    exact hQ
  · show ¬ holds φ (Q ((wperm (σ.nargs R) ws).symm 0)).1 (.gdia h R ws args)
    rw [hQ'.1]
    exact hX

/-- If not both signs are bounded, a bounded sign is the red sign. -/
theorem red_of_bnd {c : Cell φ} {s : Bool} {i : Fin (σ.nargs c.1.1 + 2)} (hb : bnd c s i)
    (hp : ¬ (bndSome c true ∧ bndSome c false)) : s = redSign c ∧ bndSome c s := by
  classical
  refine ⟨?_, ⟨i, hb⟩⟩
  cases s with
  | true => simp [redSign, show bndSome c true from ⟨i, hb⟩]
  | false =>
    have : ¬ bndSome c true := fun ht => hp ⟨ht, ⟨i, hb⟩⟩
    simp [redSign, this]

end Flags

/-! ### Derived quantities -/

namespace Cert

variable {φ : GFml σ} (C : Cert φ)

/-- Element descriptors: the distinguished elements and the profiles. -/
abbrev Elt := Fin C.dn ⊕ Profile φ

/-- The profile of a descriptor. -/
def prof : C.Elt → Profile φ
  | .inl d => C.dprof d
  | .inr p => p

/-- The number of elements described: `1` for a distinguished element, the multiplicity for a
profile. -/
def wt : C.Elt → ℕ∞
  | .inl _ => 1
  | .inr p => C.mult p

/-- The descriptor describes at least one element. -/
def Live : C.Elt → Prop
  | .inl _ => True
  | .inr p => C.mult p ≠ 0

open Classical in
/-- The number of distinguished elements in a part. -/
noncomputable def dcount (X : Part φ) : ℕ :=
  (Finset.univ.filter fun d => (C.dprof d).part = X).card

/-- The weighted total `∑ₑ wt e · f (prof e)` over all elements. -/
noncomputable def esum (f : Profile φ → ℕ) : ℕ∞ := ∑ e : C.Elt, C.wt e * (f (C.prof e) : ℕ∞)

open Classical in
/-- The population of a part. -/
noncomputable def pop (X : Part φ) : ℕ∞ := C.esum fun p => if p.part = X then 1 else 0

open Classical in
/-- The number of elements of the part `X` choosing the sign `s` in the cell `c` (case 2). -/
noncomputable def popSign (c : Cell φ) (s : Bool) (X : Part φ) : ℕ∞ :=
  C.esum fun p => if p.part = X ∧ p.bit c = s then 1 else 0

open Classical in
/-- The total of the red values at position `i` of the cell `c` (case 4). -/
noncomputable def massSum (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) : ℕ∞ :=
  C.esum fun p => if p.part = c.2 i then (p.ev c i : ℕ) else 0

/-- All parts of the product are used. -/
def realized {m : ℕ} (Q : Fin m → Part φ) : Prop := ∀ i, C.kind (Q i) ≠ .none

open Classical in
/-- The large positions of a product. -/
noncomputable def largePos {m : ℕ} (Q : Fin m → Part φ) : Finset (Fin m) :=
  Finset.univ.filter fun i => C.kind (Q i) = .many

/-- The number of listed red tuples with the element at position `i`. -/
def lcount (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) : C.Elt → ℕ
  | .inl d => ((C.lst c).filter fun t => t i = d).card
  | .inr _ => 0

open Classical in
/-- The contribution credited to the element `e` at position `i` of the cell `c` for the sign
`s`. -/
noncomputable def credit (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) (s : Bool) (e : C.Elt) :
    ℕ∞ :=
  if C.realized c.2 then
    if (C.largePos c.2).card = 0 then (if C.sgn0 c = s then 1 else 0)
    else if (C.largePos c.2).card = 1 then
      (if i ∈ C.largePos c.2 then (if (C.prof e).bit c = s then 1 else 0)
        else ∑ j ∈ C.largePos c.2, C.popSign c s (c.2 j))
    else if s = redSign c ∧ bndSome c s then
      (if C.small c = true then (C.lcount c i e : ℕ∞) else (((C.prof e).ev c i : ℕ) : ℕ∞))
    else (cutK φ : ℕ∞)
  else 0

/-- The credited sum of a listed diamond at an element: the credits at the source over the
matching cells. -/
noncomputable def csum (e : C.Elt) (h : ℕ) (R : σ.Sym) (ws : List PML.Op)
    (args : Fin (σ.nargs R + 1) → GFml σ) (hm : GFml.gdia h R ws args ∈ gsubs φ) : ℕ∞ :=
  ∑ Q ∈ matching Prod.fst R ws args (C.prof e).part,
    C.credit ⟨⟨R, h, ws, args, hm⟩, Q⟩ ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) e

/-- Validity of a certificate. -/
structure Valid : Prop where
  /-- The types of used parts satisfy the Boolean truth tables. -/
  cons : ∀ X, C.kind X ≠ .none → GConsistent φ X.1
  /-- The input holds in some used type. -/
  root : ∃ X, C.kind X ≠ .none ∧ holds φ X.1 φ
  /-- Unused parts contain no distinguished element. -/
  none_d : ∀ X, C.kind X = .none → C.dcount X = 0
  /-- A singleton part consists of one distinguished element. -/
  one_d : ∀ X, C.kind X = .one → C.dcount X = 1
  /-- Undistinguished elements lie in large parts. -/
  supp : ∀ p, C.mult p ≠ 0 → C.kind p.part = .many
  /-- Large parts have more than `H` elements. -/
  many : ∀ X, C.kind X = .many → ((H (cutK φ) : ℕ) : ℕ∞) < C.pop X
  /-- Lemma `mod:lem:polar`: not both signs are bounded in a cell with two large positions. -/
  polar : ∀ c : Cell φ, C.realized c.2 → 2 ≤ (C.largePos c.2).card →
    ¬ (bndSome c true ∧ bndSome c false)
  /-- At most `B` listed red tuples. -/
  lst_card : ∀ c, (C.lst c).card ≤ B (cutK φ)
  /-- The listed tuples lie in the cell. -/
  lst_part : ∀ c, ∀ t ∈ C.lst c, ∀ i, (C.dprof (t i)).part = c.2 i
  /-- Relation `(mod:eq:mass)` for a large red total. -/
  mass : ∀ c : Cell φ, C.realized c.2 → 2 ≤ (C.largePos c.2).card → bndSome c (redSign c) →
    C.small c = false → ((B (cutK φ) : ℕ) : ℕ∞) < C.MQ c ∧
      ∀ i, C.massSum c i ≤ C.MQ c ∧ (bnd c (redSign c) i → C.massSum c i = C.MQ c)
  /-- The truth checks. -/
  truth : ∀ e : C.Elt, C.Live e → ∀ (h : ℕ) (R : σ.Sym) (ws : List PML.Op)
    (args : Fin (σ.nargs R + 1) → GFml σ) (hm : GFml.gdia h R ws args ∈ gsubs φ),
    (holds φ (C.prof e).part.1 (.gdia h R ws args) → (h : ℕ∞) ≤ C.csum e h R ws args hm) ∧
    (¬ holds φ (C.prof e).part.1 (.gdia h R ws args) → C.csum e h R ws args hm < h)

/-! ### Unfolding the credits -/

variable {C}

theorem mem_largePos {m : ℕ} {Q : Fin m → Part φ} {i : Fin m} :
    i ∈ C.largePos Q ↔ C.kind (Q i) = .many := by
  unfold Cert.largePos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem dcount_pos (d : Fin C.dn) : 0 < C.dcount (C.dprof d).part := by
  unfold Cert.dcount
  exact Finset.card_pos.2 ⟨d, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩

theorem dcount_eq_one {X : Part φ} (h : C.dcount X = 1) :
    ∃ d, ∀ d', (C.dprof d').part = X ↔ d' = d := by
  unfold Cert.dcount at h
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 h
  refine ⟨d, fun d' => ?_⟩
  have := Finset.ext_iff.1 hd d'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
  exact this

theorem credit_unreal {c : Cell φ} (hr : ¬ C.realized c.2) (i : Fin (σ.nargs c.1.1 + 2))
    (s : Bool) (e : C.Elt) : C.credit c i s e = 0 := by
  classical
  simp only [credit, hr, ite_false]

theorem credit_zero {c : Cell φ} (hr : C.realized c.2) (h0 : (C.largePos c.2).card = 0)
    (i : Fin (σ.nargs c.1.1 + 2)) (s : Bool) (e : C.Elt) :
    C.credit c i s e = if C.sgn0 c = s then 1 else 0 := by
  classical
  simp only [credit, hr, h0, ite_true]

theorem credit_one_large {c : Cell φ} (hr : C.realized c.2) (h1 : (C.largePos c.2).card = 1)
    {i : Fin (σ.nargs c.1.1 + 2)} (hi : i ∈ C.largePos c.2) (s : Bool) (e : C.Elt) :
    C.credit c i s e = if (C.prof e).bit c = s then 1 else 0 := by
  classical
  simp only [credit, hr, h1, hi, ite_true, one_ne_zero, ite_false]

theorem credit_one_single {c : Cell φ} (hr : C.realized c.2) (h1 : (C.largePos c.2).card = 1)
    {i : Fin (σ.nargs c.1.1 + 2)} (hi : i ∉ C.largePos c.2) (s : Bool) (e : C.Elt) :
    C.credit c i s e = ∑ j ∈ C.largePos c.2, C.popSign c s (c.2 j) := by
  classical
  simp only [credit, hr, h1, hi, ite_true, one_ne_zero, ite_false]

theorem credit_red_small {c : Cell φ} (hr : C.realized c.2) (h2 : 2 ≤ (C.largePos c.2).card)
    {s : Bool} (hs : s = redSign c ∧ bndSome c s) (hsm : C.small c = true)
    (i : Fin (σ.nargs c.1.1 + 2)) (e : C.Elt) : C.credit c i s e = C.lcount c i e := by
  classical
  have h0 : (C.largePos c.2).card ≠ 0 := by omega
  have h1 : (C.largePos c.2).card ≠ 1 := by omega
  obtain ⟨rfl, hb⟩ := hs
  simp only [credit, hr, h0, h1, hb, hsm, ite_true, ite_false, and_self]

theorem credit_red_large {c : Cell φ} (hr : C.realized c.2) (h2 : 2 ≤ (C.largePos c.2).card)
    {s : Bool} (hs : s = redSign c ∧ bndSome c s) (hsm : C.small c = false)
    (i : Fin (σ.nargs c.1.1 + 2)) (e : C.Elt) :
    C.credit c i s e = (((C.prof e).ev c i : ℕ) : ℕ∞) := by
  classical
  have h0 : (C.largePos c.2).card ≠ 0 := by omega
  have h1 : (C.largePos c.2).card ≠ 1 := by omega
  obtain ⟨rfl, hb⟩ := hs
  simp only [credit, hr, h0, h1, hb, hsm, ite_true, ite_false, and_self, Bool.false_eq_true]

theorem credit_blue {c : Cell φ} (hr : C.realized c.2) (h2 : 2 ≤ (C.largePos c.2).card)
    {s : Bool} (hs : ¬ (s = redSign c ∧ bndSome c s)) (i : Fin (σ.nargs c.1.1 + 2))
    (e : C.Elt) : C.credit c i s e = (cutK φ : ℕ∞) := by
  classical
  have h0 : (C.largePos c.2).card ≠ 0 := by omega
  have h1 : (C.largePos c.2).card ≠ 1 := by omega
  simp only [credit, hr, h0, h1, hs, ite_true, ite_false]

end Cert

end CountUp

end PBML

end OpenProblems
