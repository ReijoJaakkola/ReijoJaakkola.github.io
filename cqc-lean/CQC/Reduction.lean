import CQC.Form
import CQC.Prop5
import CQC.Bridge
import Mathlib.Combinatorics.Colex

/-!
# From a rule system to two conjunctive queries (Section 8)

For a rule system `S` (in the application, the rules of a machine) and an injective coding
`code` of the observations by natural numbers:

* the observations `U` occurring in (4) are listed in increasing order of their codes
  (`coords`), and `⋆` is one further coordinate (the last one);
* the sets with positive coefficients in (4), enlarged by `⋆`, form the list `S_ℓ`
  (`Slist`), and the sets with negative coefficients the list `T_j` (`Tlist`);
* `redQ1`, `redQ2` are the queries of Proposition 5 for these lists.

`valid14_of_entropy`: if (4) holds for the entropy vectors of all finite families of finite
random variables, then (14) holds for the coordinate entropies of all random tuples.
`not_setContained_of_linear`: if (4) fails for the rank function of the `𝔽₂`-linear model,
then the image of the linear observation map is a uniform set of tuples violating (14), so
containment fails on a finite set database.
-/

open Finset Module

namespace CQC

namespace Reduction

open Prop5 LForm

/-- Sort a multiset of coordinate sets (colexicographically) into a list. -/
def sortSets {n : ℕ} (M : Multiset (Finset (Fin n))) : List (Finset (Fin n)) :=
  ((M.map toColex).sort).map ofColex

theorem sortSets_coe {n : ℕ} (M : Multiset (Finset (Fin n))) :
    ((sortSets M : List (Finset (Fin n))) : Multiset (Finset (Fin n))) = M := by
  unfold sortSets
  rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id M]
  rfl

theorem sum_sortSets {n : ℕ} (M : Multiset (Finset (Fin n))) (f : Finset (Fin n) → ℝ) :
    ((sortSets M).map f).sum = (M.map f).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, sortSets_coe]

theorem prod_sortSets {n : ℕ} (M : Multiset (Finset (Fin n))) (f : Finset (Fin n) → ℕ) :
    ((sortSets M).map f).prod = (M.map f).prod := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, sortSets_coe]

variable {α : Type} [DecidableEq α] [Inhabited α] (code : α → ℕ)

/-- The codes of the observations occurring in (4), in increasing order. -/
def coords (L : LForm α) : List ℕ := ((L.support).image code).sort

/-- The number of coordinates `|U| + 1`; the last coordinate is `⋆`. -/
abbrev nC (L : LForm α) : ℕ := (coords code L).length + 1

/-- The coordinates of a set of observations. -/
def toPos (L : LForm α) (A : Finset (α)) : Finset (Fin (nC code L)) :=
  univ.filter fun k => ∃ h : k.1 < (coords code L).length,
    (coords code L).get ⟨k.1, h⟩ ∈ A.image code

/-- The list `S_ℓ ∪ {⋆}` of (14). -/
def Slist (L : LForm α) : List (Finset (Fin (nC code L))) :=
  sortSets ((L.pos).map fun A => insert (Fin.last _) (toPos code L A))

/-- The list `T_j` of (14). -/
def Tlist (L : LForm α) : List (Finset (Fin (nC code L))) :=
  sortSets ((L.neg).map (toPos code L))

/-- The query `Q₁` built from (4). -/
def redQ1 (L : LForm α) := Q1 (Slist code L) (Tlist code L)

/-- The query `Q₂` built from (4). -/
def redQ2 (L : LForm α) := Q2 (Slist code L) (Tlist code L)

theorem coords_nodup (L : LForm α) : (coords code L).Nodup := Finset.sort_nodup _ _

theorem last_not_mem_toPos (L : LForm α) (A : Finset (α)) :
    Fin.last _ ∉ toPos code L A := by
  intro hk
  obtain ⟨h, -⟩ := (mem_filter.mp hk).2
  simp at h

theorem get_coords_mem (L : LForm α) (k : Fin (coords code L).length) :
    ∃ ℓ ∈ L.support, code ℓ = (coords code L).get k := by
  have h : (coords code L).get k ∈ (L.support).image code :=
    (Finset.mem_sort (s := (L.support).image code) (· ≤ ·)).mp (List.get_mem _ _)
  exact mem_image.mp h

/-- The observation at a coordinate (an arbitrary one at `⋆`). -/
noncomputable def obsAt (L : LForm α) (k : Fin (nC code L)) : α :=
  if h : k.1 < (coords code L).length then Classical.choose (get_coords_mem code L ⟨k.1, h⟩)
  else default

theorem obsAt_spec (L : LForm α) (k : Fin (nC code L)) (h : k.1 < (coords code L).length) :
    obsAt code L k ∈ L.support ∧ code (obsAt code L k) = (coords code L).get ⟨k.1, h⟩ := by
  unfold obsAt
  rw [dite_eq_left h]
  exact Classical.choose_spec (get_coords_mem code L ⟨k.1, h⟩)

/-- The coordinate of an observation (`⋆` if it does not occur). -/
noncomputable def posOf (L : LForm α) (ℓ : α) : Fin (nC code L) :=
  if h : code ℓ ∈ coords code L then (Classical.choose (List.mem_iff_get.mp h)).castSucc
  else Fin.last _

theorem posOf_spec (L : LForm α) {ℓ : α} (h : code ℓ ∈ coords code L) :
    ∃ hk : (posOf code L ℓ).1 < (coords code L).length,
      (coords code L).get ⟨_, hk⟩ = code ℓ := by
  unfold posOf
  rw [dite_eq_left h]
  exact ⟨(Classical.choose (List.mem_iff_get.mp h)).2, Classical.choose_spec (List.mem_iff_get.mp h)⟩

/-- The observations at a set of coordinates. -/
noncomputable def obsSet (L : LForm α) (B : Finset (Fin (nC code L))) : Finset (α) :=
  (B.erase (Fin.last _)).image (obsAt code L)

section Coords

variable {code} (hcode : Function.Injective code) (L : LForm α)
include hcode

theorem mem_coords {ℓ : α} : code ℓ ∈ coords code L ↔ ℓ ∈ L.support := by
  unfold coords
  rw [Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨ℓ', h, he⟩
    rw [← hcode he]
    exact h
  · intro h
    exact ⟨ℓ, h, rfl⟩

theorem obsAt_posOf {ℓ : α} (hℓ : ℓ ∈ L.support) :
    ∃ hk : (posOf code L ℓ).1 < (coords code L).length, obsAt code L (posOf code L ℓ) = ℓ := by
  obtain ⟨hk, he⟩ := posOf_spec code L ((mem_coords hcode L).mpr hℓ)
  refine ⟨hk, hcode ?_⟩
  rw [(obsAt_spec code L _ hk).2, he]

theorem mem_toPos {A : Finset (α)} {k : Fin (nC code L)} :
    k ∈ toPos code L A ↔ ∃ h : k.1 < (coords code L).length, obsAt code L k ∈ A := by
  simp only [toPos, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨h, ℓ, hℓ, he⟩
    refine ⟨h, ?_⟩
    have := (obsAt_spec code L k h).2
    rw [← he] at this
    rw [hcode this]
    exact hℓ
  · rintro ⟨h, hA⟩
    exact ⟨h, _, hA, (obsAt_spec code L k h).2⟩

theorem obsSet_toPos {A : Finset (α)} (hA : A ⊆ L.support) :
    obsSet code L (toPos code L A) = A := by
  ext ℓ
  simp only [obsSet, mem_image, mem_erase]
  constructor
  · rintro ⟨k, ⟨-, hk⟩, rfl⟩
    obtain ⟨_, h⟩ := (mem_toPos hcode L).mp hk
    exact h
  · intro hℓ
    have hc : code ℓ ∈ coords code L := (mem_coords hcode L).mpr (hA hℓ)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
    have hlt : (i.castSucc : Fin (nC code L)).1 < (coords code L).length := i.2
    have hobs : obsAt code L i.castSucc = ℓ := by
      apply hcode
      rw [(obsAt_spec code L _ hlt).2, ← hi]
      rfl
    refine ⟨i.castSucc, ⟨Fin.castSucc_ne_last i, ?_⟩, hobs⟩
    exact (mem_toPos hcode L).mpr ⟨hlt, hobs ▸ hℓ⟩

theorem obsSet_insert {A : Finset (α)} (hA : A ⊆ L.support) :
    obsSet code L (insert (Fin.last _) (toPos code L A)) = A := by
  have : obsSet code L (insert (Fin.last _) (toPos code L A)) = obsSet code L (toPos code L A) := by
    unfold obsSet
    rw [Finset.erase_insert_eq_erase]
  rw [this, obsSet_toPos hcode L hA]

end Coords

/-! ### Nonhalting: from the entropy inequality (4) to (14) -/

/-- The class formula for the entropy of a finite family of random variables. -/
theorem entropy_eq_cls {α : Type} [DecidableEq α] (X : FinRV α) (A : Finset α) :
    X.entropy A = -∑ ω, X.p ω * Real.logb 2
      (∑ ω' ∈ univ.filter (fun ω' => X.joint A ω' = X.joint A ω), X.p ω') := by
  have h : ∑ ω, X.p ω * Real.logb 2
      (∑ ω' ∈ univ.filter (fun ω' => X.joint A ω' = X.joint A ω), X.p ω') =
      ∑ y ∈ univ.image (X.joint A), X.prob A y * Real.logb 2 (X.prob A y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := X.joint A) (t := univ.image (X.joint A))
      (fun ω _ => mem_image_of_mem _ (mem_univ _))]
    apply Finset.sum_congr rfl
    intro y _
    have e : ∀ ω ∈ univ.filter (fun ω => X.joint A ω = y), X.p ω * Real.logb 2
        (∑ ω' ∈ univ.filter (fun ω' => X.joint A ω' = X.joint A ω), X.p ω') =
        X.p ω * Real.logb 2 (X.prob A y) := by
      intro ω hω
      rw [(mem_filter.mp hω).2]
      rfl
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
    rfl
  rw [h, FinRV.entropy, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

variable {code}

/-- **(14) for entropy vectors gives (14) for coordinate entropies of random tuples.** -/
theorem valid14_of_entropy (hcode : Function.Injective code) (L : LForm α)
    (hS : ∀ X : FinRV α, ((L.neg).map X.entropy).sum ≤ ((L.pos).map X.entropy).sum) :
    Valid14 (Slist code L) (Tlist code L) := by
  intro Dom _ _ p hp hs
  classical
  let enc : Dom → ℕ := fun d => (Fintype.equivFin Dom d).val
  have henc : Function.Injective enc := fun a b h =>
    (Fintype.equivFin Dom).injective (Fin.ext h)
  let X : FinRV (α) :=
    { Ω := Fin (nC code L) → Dom
      p := p
      p_nonneg := hp
      p_sum := hs
      val := fun ℓ x => if code ℓ ∈ coords code L then enc (x (posOf code L ℓ)) else 0
      support := L.support
      const := fun ℓ hℓ ω ω' => by
        have : code ℓ ∉ coords code L := fun h => hℓ ((mem_coords hcode L).mp h)
        simp [this] }
  have hval : ∀ ℓ ∈ L.support, ∀ x : Fin (nC code L) → Dom,
      X.val ℓ x = enc (x (posOf code L ℓ)) := by
    intro ℓ hℓ x
    show (if code ℓ ∈ coords code L then enc (x (posOf code L ℓ)) else 0) = _
    rw [ite_eq_left ((mem_coords hcode L).mpr hℓ)]
  have hjoint : ∀ A ⊆ L.support, ∀ x x' : Fin (nC code L) → Dom,
      X.joint A x' = X.joint A x ↔ Agree (toPos code L A) x' x := by
    intro A hA x x'
    constructor
    · intro h k hk
      obtain ⟨hk1, hkA⟩ := (mem_toPos hcode L).mp hk
      have hℓ : obsAt code L k ∈ L.support := hA hkA
      obtain ⟨h1, h2⟩ := obsAt_posOf hcode L hℓ
      have hk' : posOf code L (obsAt code L k) = k := by
        apply Fin.ext
        have e1 := (obsAt_spec code L _ h1).2
        have e2 := (obsAt_spec code L k hk1).2
        rw [h2] at e1
        have := (coords_nodup code L).get_inj_iff.mp (e1.symm.trans e2)
        exact Fin.mk.inj_iff.mp this
      have hv := congrFun h ⟨obsAt code L k, hkA⟩
      simp only [FinRV.joint] at hv
      rw [hval _ hℓ, hval _ hℓ] at hv
      rw [← hk']
      exact henc hv
    · intro h
      funext ⟨ℓ, hℓA⟩
      simp only [FinRV.joint]
      have hℓ : ℓ ∈ L.support := hA hℓA
      rw [hval _ hℓ, hval _ hℓ]
      obtain ⟨h1, h2⟩ := obsAt_posOf hcode L hℓ
      congr 1
      apply h
      refine (mem_toPos hcode L).mpr ⟨h1, ?_⟩
      rw [h2]
      exact hℓA
  have hkey : ∀ A ⊆ L.support, X.entropy A * Real.log 2 = ent p (toPos code L A) := by
    intro A hA
    rw [entropy_eq_cls, ent, neg_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    have hc : (∑ ω' ∈ univ.filter (fun ω' => X.joint A ω' = X.joint A x), X.p ω') =
        cls p (toPos code L A) x := by
      unfold cls
      apply Finset.sum_congr
      · ext x'
        simp only [mem_filter, mem_univ, true_and]
        exact hjoint A hA x x'
      · intro _ _; rfl
    rw [hc, Real.logb, mul_assoc, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  have h4 := hS X
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hneg : (((L.neg).map X.entropy).sum) * Real.log 2 =
      ((L.neg).map fun A => ent p (toPos code L A)).sum := by
    rw [← Multiset.sum_map_mul_right]
    congr 1
    apply Multiset.map_congr rfl
    intro A hA
    exact hkey A (subset_support_neg hA)
  have hpos : (((L.pos).map X.entropy).sum) * Real.log 2 =
      ((L.pos).map fun A => ent p (toPos code L A)).sum := by
    rw [← Multiset.sum_map_mul_right]
    congr 1
    apply Multiset.map_congr rfl
    intro A hA
    exact hkey A (subset_support_pos hA)
  have h1 : ((L.neg).map fun A => ent p (toPos code L A)).sum ≤
      ((L.pos).map fun A => ent p (toPos code L A)).sum := by
    rw [← hneg, ← hpos]
    exact mul_le_mul_of_nonneg_right h4 hlog.le
  have h2 : ((L.pos).map fun A => ent p (toPos code L A)).sum ≤
      ((L.pos).map fun A => ent p (insert (Fin.last _) (toPos code L A))).sum :=
    Multiset.sum_map_le_sum_map _ _ fun A _ => ent_mono hp (Finset.subset_insert _ _)
  unfold Slist Tlist
  rw [sum_sortSets, sum_sortSets, Multiset.map_map, Multiset.map_map]
  exact le_trans h1 h2

/-! ### Halting: the linear counterexample -/

instance {Sym : Type} : Inhabited (Obs Sym) := ⟨Obs.X (false, 0)⟩

/-- An additive map: the size of the image times the size of the kernel is the size of the
domain. -/
theorem card_image_mul_card_ker {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] (f : G →+ H) :
    (univ.image f).card * (univ.filter fun x => f x = 0).card = Fintype.card G := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image f univ]
  rw [Finset.sum_congr rfl (g := fun _ => (univ.filter fun x => f x = 0).card) (fun y hy => by
    obtain ⟨x₀, -, rfl⟩ := mem_image.mp hy
    exact card_fiber_hom f x₀), Finset.sum_const, smul_eq_mul]

/-- Two maps with the same fibres have images of the same size. -/
theorem card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ x y, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  classical
  have e1 : (s.image f).card = (s.image fun x => (f x, g x)).card := by
    have : s.image f = (s.image fun x => (f x, g x)).image Prod.fst := by
      rw [Finset.image_image]; rfl
    rw [this]
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    obtain ⟨x, -, rfl⟩ := mem_image.mp ha
    obtain ⟨y, -, rfl⟩ := mem_image.mp hb
    simp only at hab
    simp [hab, (h x y).mp hab]
  have e2 : (s.image g).card = (s.image fun x => (f x, g x)).card := by
    have : s.image g = (s.image fun x => (f x, g x)).image Prod.snd := by
      rw [Finset.image_image]; rfl
    rw [this]
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    obtain ⟨x, -, rfl⟩ := mem_image.mp ha
    obtain ⟨y, -, rfl⟩ := mem_image.mp hb
    simp only at hab
    simp [hab, (h x y).mpr hab]
  rw [e1, e2]

theorem prod_two_rpow {β : Type*} (L : List β) (g : β → ℝ) :
    (L.map fun b => (2 : ℝ) ^ g b).prod = (2 : ℝ) ^ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [ih, Real.rpow_add two_pos]

open LinModel in
/-- **The halting direction of Proposition 5 for the reduction.** If inequality (4) fails for
the rank function of the linear model, containment fails on a finite set database. -/
theorem not_setContained_of_linear_perm {Sym : Type} [DecidableEq Sym] [Fintype Sym]
    {code : Obs Sym → ℕ} (hcode : Function.Injective code) (L : LForm (Obs Sym))
    {N m : ℕ} [NeZero m] (w : ℕ → List Sym)
    (h4 : ((L.pos).map (hlin N m w)).sum < ((L.neg).map (hlin N m w)).sum)
    (S' T' : List (Finset (Fin (nC code L)))) (hS' : S'.Perm (Slist code L))
    (hT' : T'.Perm (Tlist code L)) :
    ¬ SetContained (Q1 S' T') (Q2 S' T') := by
  classical
  -- the observation map on all coordinates
  let Φ : Ω N m →+ (Fin (nC code L) → V N m) :=
    { toFun := fun x k => if k = Fin.last _ then 0 else obs w (obsAt code L k) x
      map_zero' := by funext k; simp
      map_add' := fun x y => by
        funext k
        simp only [Pi.add_apply]
        split_ifs <;> simp [map_add] }
  let ΦB : Finset (Fin (nC code L)) → (Ω N m →+ (Fin (nC code L) → V N m)) := fun B =>
    { toFun := fun x k => if k ∈ B then Φ x k else 0
      map_zero' := by funext k; simp
      map_add' := fun x y => by
        funext k
        simp only [Pi.add_apply]
        split_ifs <;> simp [map_add] }
  have hΦB : ∀ B x x', ΦB B x = ΦB B x' ↔ Agree B (Φ x) (Φ x') := by
    intro B x x'
    constructor
    · intro h k hk
      have := congrFun h k
      simp only [ΦB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_eq_left hk] at this
      exact this
    · intro h
      funext k
      simp only [ΦB, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      split_ifs with hk
      · exact h k hk
      · rfl
  set Rs : Finset (Fin (nC code L) → V N m) := univ.image Φ with hRs
  have hR : Rs.Nonempty := ⟨Φ 0, mem_image_of_mem _ (mem_univ _)⟩
  -- sizes
  set kΦ := (univ.filter fun x : Ω N m => Φ x = 0).card
  have hfibΦ : ∀ x', (univ.filter fun x => Φ x = Φ x').card = kΦ := fun x' => card_fiber_hom Φ x'
  have hkΦ : 0 < kΦ := Finset.card_pos.mpr ⟨0, by simp⟩
  have F3 : Rs.card * kΦ = Fintype.card (Ω N m) := card_image_mul_card_ker Φ
  have F1 : ∀ B, (Rs.image (proj B)).card * (univ.filter fun x => ΦB B x = 0).card =
      Fintype.card (Ω N m) := by
    intro B
    have : (Rs.image (proj B)).card = (univ.image (ΦB B)).card := by
      rw [hRs, Finset.image_image]
      apply card_image_eq_of_iff
      intro x y
      rw [Function.comp_apply, Function.comp_apply, proj_eq_iff, hΦB]
    rw [this]
    exact card_image_mul_card_ker (ΦB B)
  have F2 : ∀ B, ∀ y ∈ Rs, (Rs.filter fun y' => Agree B y' y).card * kΦ =
      (univ.filter fun x => ΦB B x = 0).card := by
    intro B y hy
    obtain ⟨x₀, -, rfl⟩ := mem_image.mp hy
    have e1 : (univ.filter fun x => ΦB B x = 0).card =
        (univ.filter fun x => Agree B (Φ x) (Φ x₀)).card := by
      rw [← card_fiber_hom (ΦB B) x₀]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact hΦB B x x₀
    have e2 := Finset.card_eq_sum_card_fiberwise (f := Φ)
      (s := univ.filter fun x => Agree B (Φ x) (Φ x₀))
      (t := Rs.filter fun y' => Agree B y' (Φ x₀)) (by
        intro x hx
        rw [Finset.mem_coe, mem_filter] at hx ⊢
        exact ⟨mem_image_of_mem _ (mem_univ _), hx.2⟩)
    have e3 : ∀ y' ∈ Rs.filter (fun y' => Agree B y' (Φ x₀)),
        ((univ.filter fun x => Agree B (Φ x) (Φ x₀)).filter fun x => Φ x = y').card = kΦ := by
      intro y' hy'
      obtain ⟨x', -, rfl⟩ := mem_image.mp (mem_filter.mp hy').1
      rw [← hfibΦ x']
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ (mem_filter.mp hy').2, h⟩
    rw [e1, e2, Finset.sum_congr rfl e3, Finset.sum_const, smul_eq_mul]
  have F4 : ∀ B, (univ.filter fun x => ΦB B x = 0).card =
      Fintype.card (K N m w (obsSet code L B)) := by
    intro B
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_K, obsSet, mem_image, mem_erase]
    constructor
    · rintro h ℓ ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have := congrFun h k
      simp only [ΦB, Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_eq_left hk2, ite_eq_right hk1] at this
      exact this
    · intro h; funext k
      simp only [ΦB, Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      split_ifs with hk1 hk2
      · rfl
      · exact h _ ⟨k, ⟨hk2, hk1⟩, rfl⟩
      · rfl
  have F5 : ∀ B, ((Rs.image (proj B)).card : ℝ) = 2 ^ hlin N m w (obsSet code L B) := by
    intro B
    have h1 := F1 B
    rw [F4] at h1
    have hΩ : (Fintype.card (Ω N m) : ℝ) = 2 ^ finrank (ZMod 2) (Ω N m) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Ω N m), ZMod.card]; push_cast; ring
    have hK : (Fintype.card (K N m w (obsSet code L B)) : ℝ) =
        2 ^ finrank (ZMod 2) (K N m w (obsSet code L B)) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K N m w (obsSet code L B)),
        ZMod.card]
      push_cast; ring
    have h1r : ((Rs.image (proj B)).card : ℝ) *
        (Fintype.card (K N m w (obsSet code L B)) : ℝ) = Fintype.card (Ω N m) := by
      exact_mod_cast h1
    rw [hK, hΩ] at h1r
    rw [hlin, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, ← h1r]
    field_simp
  -- uniform fibres
  have hfib : ∀ A ∈ Tlist code L, ∀ y ∈ Rs,
      (Rs.filter fun y' => Agree A y' y).card * (Rs.image (proj A)).card = Rs.card := by
    intro A _ y hy
    apply Nat.eq_of_mul_eq_mul_right hkΦ
    rw [mul_right_comm, F2 A y hy, mul_comm, F1 A, F3]
  -- the violated product inequality
  have hneg := h4
  have hlt : ((Slist code L).map fun A => (Rs.image (proj A)).card).prod <
      ((Tlist code L).map fun A => (Rs.image (proj A)).card).prod := by
    have hS : (((Slist code L).map fun A => (Rs.image (proj A)).card).prod : ℝ) =
        2 ^ ((L.pos).map (hlin N m w)).sum := by
      rw [Nat.cast_list_prod, List.map_map]
      have : (Nat.cast ∘ fun A => (Rs.image (proj A)).card) =
          fun A => (2 : ℝ) ^ hlin N m w (obsSet code L A) := by
        funext A; exact F5 A
      rw [this, prod_two_rpow]
      unfold Slist
      rw [sum_sortSets, Multiset.map_map]
      congr 1
      apply congrArg
      apply Multiset.map_congr rfl
      intro A hA
      simp only [Function.comp_apply]
      rw [obsSet_insert hcode L (subset_support_pos hA)]
    have hT : (((Tlist code L).map fun A => (Rs.image (proj A)).card).prod : ℝ) =
        2 ^ ((L.neg).map (hlin N m w)).sum := by
      rw [Nat.cast_list_prod, List.map_map]
      have : (Nat.cast ∘ fun A => (Rs.image (proj A)).card) =
          fun A => (2 : ℝ) ^ hlin N m w (obsSet code L A) := by
        funext A; exact F5 A
      rw [this, prod_two_rpow]
      unfold Tlist
      rw [sum_sortSets, Multiset.map_map]
      congr 1
      apply congrArg
      apply Multiset.map_congr rfl
      intro A hA
      simp only [Function.comp_apply]
      rw [obsSet_toPos hcode L (subset_support_neg hA)]
    have : (((Slist code L).map fun A => (Rs.image (proj A)).card).prod : ℝ) <
        (((Tlist code L).map fun A => (Rs.image (proj A)).card).prod : ℝ) := by
      rw [hS, hT]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hneg
    exact_mod_cast this
  exact prop5_neg S' T' Rs hR (fun A hA y hy => hfib A (hT'.subset hA) y hy)
    (by rw [(hS'.map _).prod_eq, (hT'.map _).prod_eq]; exact hlt)

open LinModel in
/-- **The halting direction of Proposition 5 for the reduction.** If inequality (4) fails for
the rank function of the linear model, containment fails on a finite set database. -/
theorem not_setContained_of_linear {Sym : Type} [DecidableEq Sym] [Fintype Sym]
    {code : Obs Sym → ℕ} (hcode : Function.Injective code) (L : LForm (Obs Sym))
    {N m : ℕ} [NeZero m] (w : ℕ → List Sym)
    (h4 : ((L.pos).map (hlin N m w)).sum < ((L.neg).map (hlin N m w)).sum) :
    ¬ SetContained (redQ1 code L) (redQ2 code L) :=
  not_setContained_of_linear_perm hcode L w h4 _ _ (List.Perm.refl _) (List.Perm.refl _)

/-- (14) only depends on the multisets of the two lists. -/
theorem valid14_perm {n : ℕ} {S T S' T' : List (Finset (Fin n))} (h : Valid14 S T)
    (hS : S'.Perm S) (hT : T'.Perm T) : Valid14 S' T' := by
  intro Dom _ _ p hp hs
  rw [(hS.map _).sum_eq, (hT.map _).sum_eq]
  exact h Dom p hp hs

end Reduction

end CQC
