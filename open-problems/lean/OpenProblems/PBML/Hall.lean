import OpenProblems.PBML.SmallModel
import Mathlib.Combinatorics.Hall.Basic

/-!
# Diagrams and the Hall family (Lemma `mod:lem:hall`)

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:eq`. Fix a formula
`φ` of `PML(I, p, s, ¬, ∩)` with coordinate equality tests.

* A *Boolean type* (`BType φ`) assigns truth values to the listed subformulas `subs φ`;
  `Consistent` requires the Boolean truth tables.
* Facts about tuples are read through an arbitrary entry type: `fsem fact T t` evaluates a term
  `T` on a tuple `t` whose atomic facts are given by `fact`; `sem_iff_fsem` relates it to the
  semantics in a model, and `fsem_comp` transports it along maps injective on the entries.
* A *diagram* on an ordered list of `d` distinct elements (`Dg d`) gives one bit for every
  relation symbol `R` and every map `[ar R] → [d]`; only surjective maps matter.
* For a diamond `δ = ⟨T⟩(ψ₀, …, ψ_m)` of `φ` and a surjection `g : [m + 2] → [d]` with `T` true
  on `g` (a *test* that *applies* to the diagram), the diagram is *rejected* at given types by
  the unary requirements `¬δ` at `g 0` and `ψⱼ` at `g (j + 1)` (`Req`, equation `mod:eq:reject`).
  A diagram is *admissible* if no applicable test rejects it. `AdmOn S ty fact` is the same
  condition for the facts of tuples with entry set `S` of an arbitrary entry type.
* The *Hall family* `Fam φ d` consists of the selections of one applicable test for every
  diagram; the selection `sel` gives the list of unary conjunctions
  `β sel j = ⋀_dg (requirements of sel dg at position j)`.

**Lemma `mod:lem:hall`** (`lemma_hall`): a list of `d` typed elements admits no diagram iff its
types satisfy the entries of some list of the family; in a model every list of the family has a
non-empty `J ⊆ [d]` with `|⋃_{j ∈ J} β_j^M| < |J|` (Hall's theorem, `hall_sets`, in its version
for finite families of possibly infinite sets); and the family has at most
`|Test d| ^ |Dg d|` members, where `|Dg d| ≤ 2^(b d^a)` for `b` symbols of arity at most `a`
(`card_Dg_le`) and `|Test d| ≤ (number of diamonds) · d^a` (`card_Test_le`).

The conjunctions `β sel j` are represented semantically, as predicates on Boolean types; each is
a conjunction of literals over the listed subformulas.
-/

universe u v w

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model swapLast)

namespace EqUp

open _root_.OpenProblems.PBML.Small (subs self_mem_subs)

variable {σ : Sig}

/-! ### Evaluating terms on local structures -/

/-- Evaluation of a term on a tuple of an arbitrary entry type, given the atomic facts. -/
def fsem {E : Type v} (fact : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → E) → Prop) :
    {m : ℕ} → Term σ m → (Fin (m + 2) → E) → Prop
  | _, .atom R, t => fact R t
  | _, .diag, t => t 0 = t 1
  | _, .eqc i j, t => t i = t j
  | m, .p T, t => fsem fact T (t ∘ finRotate (m + 2))
  | m, .s T, t => fsem fact T (t ∘ swapLast m)
  | _, .neg T, t => ¬ fsem fact T t
  | _, .inter T U, t => fsem fact T t ∧ fsem fact U t

theorem sem_iff_fsem {W : Type u} (M : Model σ W) {m : ℕ} (T : Term σ m)
    (b : Fin (m + 2) → W) : b ∈ T.sem M ↔ fsem (fun R h => h ∈ M.rel R) T b := by
  induction T with
  | atom R => exact Iff.rfl
  | diag => exact Iff.rfl
  | eqc i j => exact Iff.rfl
  | p T ih => exact ih _
  | s T ih => exact ih _
  | neg T ih => exact not_congr (ih b)
  | inter T U ihT ihU => exact and_congr (ihT b) (ihU b)

/-- A term only reads facts about tuples with the same entry set. -/
theorem fsem_congr {E : Type v} {fact₁ fact₂ : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → E) → Prop}
    {m : ℕ} (T : Term σ m) (b : Fin (m + 2) → E)
    (h : ∀ R (h' : Fin (σ.nargs R + 2) → E), Set.range h' = Set.range b →
      (fact₁ R h' ↔ fact₂ R h')) :
    fsem fact₁ T b ↔ fsem fact₂ T b := by
  induction T with
  | atom R => exact h R b rfl
  | diag => exact Iff.rfl
  | eqc i j => exact Iff.rfl
  | p T ih =>
    exact ih _ fun R h' hr => h R h' (hr.trans ((finRotate _).surjective.range_comp b))
  | s T ih =>
    exact ih _ fun R h' hr => h R h' (hr.trans ((swapLast _).surjective.range_comp b))
  | neg T ih => exact not_congr (ih b h)
  | inter T U ihT ihU => exact and_congr (ihT b h) (ihU b h)

/-- Transport of term evaluation along a map injective on the entries. -/
theorem fsem_comp {E : Type v} {E' : Type w} (g : E → E')
    {fact : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → E) → Prop}
    {fact' : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → E') → Prop}
    {m : ℕ} (T : Term σ m) (b : Fin (m + 2) → E) (hg : Set.InjOn g (Set.range b))
    (hfact : ∀ R (h' : Fin (σ.nargs R + 2) → E), Set.range h' = Set.range b →
      (fact' R (g ∘ h') ↔ fact R h')) :
    fsem fact' T (g ∘ b) ↔ fsem fact T b := by
  induction T with
  | atom R => exact hfact R b rfl
  | diag =>
    exact ⟨fun h => hg ⟨0, rfl⟩ ⟨1, rfl⟩ h, fun h => by
      show g (b 0) = g (b 1)
      rw [h]⟩
  | eqc i j =>
    exact ⟨fun h => hg ⟨i, rfl⟩ ⟨j, rfl⟩ h, fun h => by
      show g (b i) = g (b j)
      rw [h]⟩
  | p T ih =>
    have hr : Set.range (b ∘ finRotate _) = Set.range b := (finRotate _).surjective.range_comp b
    exact ih (b ∘ finRotate _) (by rw [hr]; exact hg) fun R h' hr' => hfact R h' (hr'.trans hr)
  | s T ih =>
    have hr : Set.range (b ∘ swapLast _) = Set.range b := (swapLast _).surjective.range_comp b
    exact ih (b ∘ swapLast _) (by rw [hr]; exact hg) fun R h' hr' => hfact R h' (hr'.trans hr)
  | neg T ih => exact not_congr (ih b hg hfact)
  | inter T U ihT ihU => exact and_congr (ihT b hg hfact) (ihU b hg hfact)

/-! ### Boolean types -/

section Labels

variable (φ : Fml σ)

/-- Boolean types: truth values of the listed subformulas. -/
abbrev BType := Fin (Small.nL φ) → Prop

/-- A listed subformula is true in a Boolean type. -/
def holds (τ : BType φ) (ψ : Fml σ) : Prop := ∃ i, (subs φ).get i = ψ ∧ τ i

/-- A Boolean type satisfies the Boolean truth tables. -/
structure Consistent (τ : BType φ) : Prop where
  eq : ∀ i j, (subs φ).get i = (subs φ).get j → (τ i ↔ τ j)
  neg : ∀ i j, (subs φ).get i = .neg ((subs φ).get j) → (τ i ↔ ¬ τ j)
  conj : ∀ i j k, (subs φ).get i = .conj ((subs φ).get j) ((subs φ).get k) → (τ i ↔ τ j ∧ τ k)

variable {φ}

theorem holds_iff {τ : BType φ} (hc : Consistent φ τ) {i : Fin (Small.nL φ)} {ψ : Fml σ}
    (hi : (subs φ).get i = ψ) : holds φ τ ψ ↔ τ i := by
  constructor
  · rintro ⟨j, hj, hτ⟩
    exact (hc.eq j i (hj.trans hi.symm)).1 hτ
  · exact fun h => ⟨i, hi, h⟩

theorem holds_neg {τ : BType φ} (hc : Consistent φ τ) {ψ : Fml σ} (h : Fml.neg ψ ∈ subs φ) :
    holds φ τ (.neg ψ) ↔ ¬ holds φ τ ψ := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 (Small.mem_subs_neg h)
  rw [holds_iff hc hi, holds_iff hc hj]
  exact hc.neg i j (hi.trans (by rw [hj]))

theorem holds_conj {τ : BType φ} (hc : Consistent φ τ) {ψ χ : Fml σ}
    (h : Fml.conj ψ χ ∈ subs φ) : holds φ τ (.conj ψ χ) ↔ holds φ τ ψ ∧ holds φ τ χ := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 (Small.mem_subs_conj_left h)
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 (Small.mem_subs_conj_right h)
  rw [holds_iff hc hi, holds_iff hc hj, holds_iff hc hk]
  exact hc.conj i j k (hi.trans (by rw [hj, hk]))

theorem consistent_tp {W : Type u} (M : Model σ W) (x : W) : Consistent φ (Small.tp M φ x) where
  eq i j h := by simp only [Small.tp, h]
  neg i j h := by simp only [Small.tp, h, Fml.Sat]
  conj i j k h := by simp only [Small.tp, h, Fml.Sat]

theorem holds_tp {W : Type u} (M : Model σ W) (x : W) {ψ : Fml σ} (hψ : ψ ∈ subs φ) :
    holds φ (Small.tp M φ x) ψ ↔ ψ.Sat M x := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hψ
  rw [holds_iff (consistent_tp M x) hi]
  simp only [Small.tp, hi]

end Labels

/-! ### The diamonds of `φ` -/

/-- A diamond as a record: arity index, term and arguments. -/
abbrev DiaRec (σ : Sig) := Σ m : ℕ, Term σ m × (Fin (m + 1) → Fml σ)

/-- The record of a diamond. -/
def toDia : Fml σ → Option (DiaRec σ)
  | @Fml.dia _ m T args => some ⟨m, T, args⟩
  | _ => none

section Dias

variable (φ : Fml σ)

/-- The diamonds among the listed subformulas. -/
def dias : List (DiaRec σ) := (subs φ).filterMap toDia

/-- The number of listed diamonds. -/
abbrev nD : ℕ := (dias φ).length

/-- The diamond with index `k`. -/
def diaOf (k : Fin (nD φ)) : Fml σ := Fml.dia ((dias φ).get k).2.1 ((dias φ).get k).2.2

variable {φ}

theorem toDia_eq_some {ψ : Fml σ} {r : DiaRec σ} (h : toDia ψ = some r) :
    ψ = Fml.dia r.2.1 r.2.2 := by
  cases ψ with
  | dia T args =>
    simp only [toDia, Option.some.injEq] at h
    subst h
    rfl
  | prop P => simp [toDia] at h
  | neg ψ => simp [toDia] at h
  | conj ψ χ => simp [toDia] at h

theorem diaOf_mem (k : Fin (nD φ)) : diaOf φ k ∈ subs φ := by
  have hk := List.get_mem (dias φ) k
  obtain ⟨ψ, hψ, h⟩ := List.mem_filterMap.1 hk
  rw [toDia_eq_some h] at hψ
  exact hψ

theorem exists_dia_index {m : ℕ} {T : Term σ m} {args : Fin (m + 1) → Fml σ}
    (h : Fml.dia T args ∈ subs φ) : ∃ k : Fin (nD φ), (dias φ).get k = ⟨m, T, args⟩ := by
  have hmem : (⟨m, T, args⟩ : DiaRec σ) ∈ dias φ := List.mem_filterMap.2 ⟨_, h, rfl⟩
  exact List.mem_iff_get.1 hmem

end Dias

/-! ### Admissibility -/

section Admissible

variable (φ : Fml σ)

/-- No diamond of `φ` is falsely witnessed by a tuple with entry set `S`: whenever the term of
a diamond holds on such a tuple and its arguments hold at the argument positions, the diamond
holds at the source. -/
def AdmOn {E : Type v} (S : Set E) (ty : E → BType φ)
    (fact : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → E) → Prop) : Prop :=
  ∀ (k : Fin (nD φ)) (t : Fin (((dias φ).get k).1 + 2) → E), Set.range t = S →
    fsem fact ((dias φ).get k).2.1 t →
    ¬ (¬ holds φ (ty (t 0)) (diaOf φ k) ∧
      ∀ l, holds φ (ty (t l.succ)) (((dias φ).get k).2.2 l))

variable {φ}

theorem AdmOn.holds_at {E : Type v} {S : Set E} {ty : E → BType φ}
    {fact : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → E) → Prop} (h : AdmOn φ S ty fact)
    {m : ℕ} {T : Term σ m} {args : Fin (m + 1) → Fml σ} (hmem : Fml.dia T args ∈ subs φ)
    (t : Fin (m + 2) → E) (hr : Set.range t = S) (hT : fsem fact T t)
    (hargs : ∀ l, holds φ (ty (t l.succ)) (args l)) : holds φ (ty (t 0)) (Fml.dia T args) := by
  obtain ⟨k, hk⟩ := exists_dia_index hmem
  have key : ∀ r : DiaRec σ, (dias φ).get k = r → ∀ t : Fin (r.1 + 2) → E, Set.range t = S →
      fsem fact r.2.1 t → (∀ l, holds φ (ty (t l.succ)) (r.2.2 l)) →
      holds φ (ty (t 0)) (Fml.dia r.2.1 r.2.2) := by
    intro r hr'
    subst hr'
    intro t ht hT' hl
    by_contra hn
    exact h k t ht hT' ⟨hn, hl⟩
  exact key _ hk t hr hT hargs

/-- Transport of admissibility along a map injective on the entry set. -/
theorem AdmOn.comp {E : Type v} {E' : Type w} {S : Set E} {ty : E → BType φ}
    {ty' : E' → BType φ} {fact : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → E) → Prop}
    {fact' : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → E') → Prop} (g : E → E')
    (hg : Set.InjOn g S) (hty : ∀ x ∈ S, ty' (g x) = ty x)
    (hfact : ∀ R (h' : Fin (σ.nargs R + 2) → E), Set.range h' = S →
      (fact' R (g ∘ h') ↔ fact R h'))
    (h : AdmOn φ (g '' S) ty' fact') : AdmOn φ S ty fact := by
  intro k t hr hT
  have hr' : Set.range (g ∘ t) = g '' S := by rw [Set.range_comp, hr]
  have hT' : fsem fact' ((dias φ).get k).2.1 (g ∘ t) :=
    (fsem_comp g _ t (by rw [hr]; exact hg) fun R h' hh => hfact R h' (hh.trans hr)).2 hT
  have h0 := hty (t 0) (by rw [← hr]; exact ⟨0, rfl⟩)
  have hl : ∀ l : Fin (((dias φ).get k).1 + 1), ty' (g (t l.succ)) = ty (t l.succ) := fun l =>
    hty _ (by rw [← hr]; exact ⟨l.succ, rfl⟩)
  intro hn
  apply h k (g ∘ t) hr' hT'
  simp only [Function.comp, h0, hl]
  exact hn

/-- Actual facts are admissible at actual types. -/
theorem admOn_actual {W : Type u} (M : Model σ W) (S : Set W) :
    AdmOn φ S (Small.tp M φ) (fun R h => h ∈ M.rel R) := by
  intro k t _ hT hn
  have hmem := diaOf_mem (φ := φ) k
  apply hn.1
  rw [holds_tp M _ hmem]
  refine ⟨t, (sem_iff_fsem M _ t).2 hT, rfl, fun l => ?_⟩
  have hl := hn.2 l
  have harg : ((dias φ).get k).2.2 l ∈ subs φ := Small.mem_subs_arg hmem l
  exact (holds_tp M _ harg).1 hl

end Admissible

/-! ### Diagrams, tests and the Hall family -/

section Family

open Classical

variable (φ : Fml σ)

/-- Diagrams on an ordered list of `d` distinct elements. -/
abbrev Dg (σ : Sig) (d : ℕ) := ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Fin d) → Bool

/-- The facts given by a diagram. -/
def dgFact {d : ℕ} (dg : Dg σ d) : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Fin d) → Prop :=
  fun R h => dg R h = true

/-- Tests: a diamond of `φ` together with a map of its positions to `[d]`. -/
abbrev Test (d : ℕ) := Σ k : Fin (nD φ), (Fin (((dias φ).get k).1 + 2) → Fin d)

/-- A test applies to a diagram: its map is surjective and the term holds on it. -/
def Applies {d : ℕ} (dg : Dg σ d) (x : Test φ d) : Prop :=
  Function.Surjective x.2 ∧ fsem (dgFact dg) ((dias φ).get x.1).2.1 x.2

/-- The unary requirement of a test at position `j` (equation `mod:eq:reject`). -/
def Req {d : ℕ} (x : Test φ d) (j : Fin d) (τ : BType φ) : Prop :=
  (x.2 0 = j → ¬ holds φ τ (diaOf φ x.1)) ∧
    ∀ l, x.2 l.succ = j → holds φ τ (((dias φ).get x.1).2.2 l)

/-- A diagram is admissible at the given types if no applicable test rejects it. -/
def Admissible {d : ℕ} (τs : Fin d → BType φ) (dg : Dg σ d) : Prop :=
  ∀ x : Test φ d, Applies φ dg x → ¬ ∀ j, Req φ x j (τs j)

/-- The Hall family for lists of length `d`: selections of an applicable test for every
diagram. -/
noncomputable def Fam [Fintype σ.Sym] (d : ℕ) : Finset (Dg σ d → Test φ d) :=
  Finset.univ.filter fun sel => ∀ dg, Applies φ dg (sel dg)

/-- The `j`-th unary conjunction of a selection: all requirements at position `j` of the
selected tests. -/
def β {d : ℕ} (sel : Dg σ d → Test φ d) (j : Fin d) (τ : BType φ) : Prop :=
  ∀ dg, Req φ (sel dg) j τ

variable {φ}

theorem req_all_iff {d : ℕ} (x : Test φ d) (τs : Fin d → BType φ) :
    (∀ j, Req φ x j (τs j)) ↔ ¬ holds φ (τs (x.2 0)) (diaOf φ x.1) ∧
      ∀ l, holds φ (τs (x.2 l.succ)) (((dias φ).get x.1).2.2 l) := by
  constructor
  · intro h
    exact ⟨(h (x.2 0)).1 rfl, fun (l : Fin (((dias φ).get x.1).1 + 1)) => (h (x.2 l.succ)).2 l rfl⟩
  · rintro ⟨h0, hl⟩ j
    refine ⟨fun hj => ?_, fun l hj => ?_⟩
    · rw [← hj]; exact h0
    · rw [← hj]; exact hl l

/-- Admissibility of a diagram is admissibility of its facts on the whole list. -/
theorem admissible_iff {d : ℕ} (τs : Fin d → BType φ) (dg : Dg σ d) :
    Admissible φ τs dg ↔ AdmOn φ Set.univ τs (dgFact dg) := by
  constructor
  · intro h k t hr hT hn
    refine h ⟨k, t⟩ ⟨Set.range_eq_univ.1 hr, hT⟩ ((req_all_iff ⟨k, t⟩ τs).2 hn)
  · intro h x hx hreq
    exact h x.1 x.2 (Set.range_eq_univ.2 hx.1) hx.2 ((req_all_iff x τs).1 hreq)

/-- **Lemma `mod:lem:hall`, first assertion.** A list of `d` typed elements admits no diagram
iff its types satisfy the respective entries of some list of the family. -/
theorem hall_family [Fintype σ.Sym] {d : ℕ} (τs : Fin d → BType φ) :
    (¬ ∃ dg, Admissible φ τs dg) ↔ ∃ sel ∈ Fam φ d, ∀ j, β φ sel j (τs j) := by
  constructor
  · intro h
    have hx : ∀ dg : Dg σ d, ∃ x : Test φ d, Applies φ dg x ∧ ∀ j, Req φ x j (τs j) := by
      intro dg
      by_contra hn
      exact h ⟨dg, fun x hx hreq => hn ⟨x, hx, hreq⟩⟩
    choose sel hsel using hx
    exact ⟨sel, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun dg => (hsel dg).1⟩,
      fun j dg => (hsel dg).2 j⟩
  · rintro ⟨sel, hsel, hβ⟩ ⟨dg, hdg⟩
    exact hdg (sel dg) ((Finset.mem_filter.1 hsel).2 dg) fun j => hβ j dg

/-- The diagram of a list of elements of a model. -/
noncomputable def dgOf {W : Type u} (M : Model σ W) {d : ℕ} (e : Fin d → W) : Dg σ d :=
  fun R h => decide (e ∘ h ∈ M.rel R)

/-- The actual diagram of distinct elements is admissible at their actual types. -/
theorem admissible_dgOf {W : Type u} (M : Model σ W) {d : ℕ} (e : Fin d → W)
    (he : Function.Injective e) : Admissible φ (Small.tp M φ ∘ e) (dgOf M e) := by
  rw [admissible_iff]
  refine AdmOn.comp (ty' := Small.tp M φ) (fact' := fun R h => h ∈ M.rel R) e he.injOn
    (fun _ _ => rfl) (fun R h' _ => ?_) (admOn_actual M _)
  simp [dgOf, dgFact]

end Family

/-! ### Hall's theorem for finite families of sets -/

/-- Hall's marriage theorem for a finite family of possibly infinite sets. -/
theorem hall_sets {ι : Type v} [Fintype ι] [DecidableEq ι] {α : Type w} [DecidableEq α]
    (B : ι → Set α)
    (h : ∀ J : Finset ι, J.Nonempty → (J.card : ℕ∞) ≤ (⋃ j ∈ J, B j).encard) :
    ∃ e : ι → α, Function.Injective e ∧ ∀ j, e j ∈ B j := by
  have hex : ∀ j, ∃ t : Set α, t ⊆ B j ∧ t.encard = min (B j).encard (Fintype.card ι) :=
    fun j => Set.exists_subset_encard_eq (min_le_left _ _)
  choose t ht hte using hex
  have hfin : ∀ j, (t j).Finite := fun j =>
    Set.finite_of_encard_le_coe ((hte j).le.trans (min_le_right _ _))
  let B' : ι → Finset α := fun j => (hfin j).toFinset
  have hB' : ∀ j, (B' j : Set α) = t j := fun j => (hfin j).coe_toFinset
  have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion B').card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    by_cases hbig : ∃ j ∈ s, ((Fintype.card ι : ℕ) : ℕ∞) ≤ (B j).encard
    · obtain ⟨j, hj, hjb⟩ := hbig
      have h1 : ((B' j).card : ℕ∞) = Fintype.card ι := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hB', hte, min_eq_right hjb]
      have h1' : (B' j).card = Fintype.card ι := by exact_mod_cast h1
      have h2 : (B' j).card ≤ (s.biUnion B').card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem B' hj)
      have h3 : s.card ≤ Fintype.card ι := Finset.card_le_univ s
      omega
    · have heq : ∀ j ∈ s, t j = B j := by
        intro j hj
        have hlt : (B j).encard < Fintype.card ι := not_le.1 fun hle => hbig ⟨j, hj, hle⟩
        exact (hfin j).eq_of_subset_of_encard_le (ht j) (by rw [hte, min_eq_left hlt.le])
      have hU : ((s.biUnion B' : Finset α) : Set α) = ⋃ j ∈ s, B j := by
        ext x
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, hB', exists_prop]
        constructor
        · rintro ⟨j, hj, hx⟩
          exact ⟨j, hj, heq j hj ▸ hx⟩
        · rintro ⟨j, hj, hx⟩
          exact ⟨j, hj, (heq j hj).symm ▸ hx⟩
      have := h s hs
      rw [← hU, Set.encard_coe_eq_coe_finsetCard] at this
      exact_mod_cast this
  obtain ⟨e, he, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective B').1 hall
  refine ⟨e, he, fun j => ht j ?_⟩
  rw [← hB']
  exact Finset.mem_coe.2 (hmem j)

section Deficient

open Classical

variable {φ : Fml σ}

/-- **Lemma `mod:lem:hall`, second assertion.** In a model, every list of the family has a
non-empty `J ⊆ [d]` such that fewer than `|J|` elements satisfy some `β_j` with `j ∈ J`. -/
theorem hall_deficient [Fintype σ.Sym] {W : Type u} (M : Model σ W) {d : ℕ}
    {sel : Dg σ d → Test φ d} (hsel : sel ∈ Fam φ d) :
    ∃ J : Finset (Fin d), J.Nonempty ∧
      (⋃ j ∈ J, {x : W | β φ sel j (Small.tp M φ x)}).encard < J.card := by
  by_contra hn
  have hcond : ∀ J : Finset (Fin d), J.Nonempty →
      (J.card : ℕ∞) ≤ (⋃ j ∈ J, {x : W | β φ sel j (Small.tp M φ x)}).encard :=
    fun J hJ => not_lt.1 fun hlt => hn ⟨J, hJ, hlt⟩
  obtain ⟨e, he, hmem⟩ := hall_sets (fun j => {x : W | β φ sel j (Small.tp M φ x)}) hcond
  exact (hall_family (Small.tp M φ ∘ e)).2 ⟨sel, hsel, fun j => hmem j⟩
    ⟨dgOf M e, admissible_dgOf M e he⟩

end Deficient

/-! ### Counting -/

section Count

open Classical

variable (φ : Fml σ)

theorem card_Dg_le [Fintype σ.Sym] {a d : ℕ} (hσ : ∀ R : σ.Sym, σ.nargs R + 2 ≤ a)
    (hd : 1 ≤ d) : Fintype.card (Dg σ d) ≤ 2 ^ (Fintype.card σ.Sym * d ^ a) := by
  rw [Fintype.card_pi]
  calc ∏ R : σ.Sym, Fintype.card ((Fin (σ.nargs R + 2) → Fin d) → Bool)
      ≤ ∏ _R : σ.Sym, 2 ^ (d ^ a) := by
        refine Finset.prod_le_prod' fun R _ => ?_
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_fin]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hd (hσ R))
    _ = 2 ^ (Fintype.card σ.Sym * d ^ a) := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm]

theorem card_Test_le {a d : ℕ} (ha : ∀ k : Fin (nD φ), ((dias φ).get k).1 + 2 ≤ a)
    (hd : 1 ≤ d) : Fintype.card (Test φ d) ≤ nD φ * d ^ a := by
  rw [Fintype.card_sigma]
  calc ∑ k : Fin (nD φ), Fintype.card (Fin (((dias φ).get k).1 + 2) → Fin d)
      ≤ ∑ _k : Fin (nD φ), d ^ a := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        exact Nat.pow_le_pow_right hd (ha k)
    _ = nD φ * d ^ a := by simp

theorem card_Fam_le [Fintype σ.Sym] (d : ℕ) :
    (Fam φ d).card ≤ Fintype.card (Test φ d) ^ Fintype.card (Dg σ d) := by
  calc (Fam φ d).card ≤ (Finset.univ : Finset (Dg σ d → Test φ d)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := by rw [Finset.card_univ, Fintype.card_fun]

end Count

open Classical in
/-- **Lemma `mod:lem:hall`.** For lists of `d` typed elements: (1) no diagram is admissible iff
the types satisfy the entries of some list of the Hall family; (2) in every model, every list of
the family has a non-empty `J ⊆ [d]` with `|⋃_{j ∈ J} β_j^M| < |J|`; (3) the family has at most
`|Test d| ^ |Dg d|` members. -/
theorem lemma_hall [Fintype σ.Sym] (φ : Fml σ) (d : ℕ) :
    (∀ τs : Fin d → BType φ, (¬ ∃ dg, Admissible φ τs dg) ↔
        ∃ sel ∈ Fam φ d, ∀ j, β φ sel j (τs j)) ∧
      (∀ {W : Type u} (M : Model σ W), ∀ sel ∈ Fam φ d, ∃ J : Finset (Fin d), J.Nonempty ∧
        (⋃ j ∈ J, {x : W | β φ sel j (Small.tp M φ x)}).encard < J.card) ∧
      (Fam φ d).card ≤ Fintype.card (Test φ d) ^ Fintype.card (Dg σ d) :=
  ⟨hall_family, fun M _ hsel => hall_deficient M hsel, card_Fam_le φ d⟩

end EqUp

end PBML

end OpenProblems
