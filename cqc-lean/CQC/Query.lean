import CQC.Main
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# Boolean conjunctive queries under bag semantics (Section 1)

A Boolean conjunctive query is a list of atoms `R(x₁, …, x_k)` (relation names in `R`, variables
in `V`); there are no constants and no comparisons in the syntax. A bag database gives every
tuple of every relation a multiplicity in `ℕ`, and

`#Q(D) = ∑_{f : vars(Q) → dom(D)} ∏_{R(x) ∈ Q} m_R(f(x))`.

Containment `Q₁ ⊆ Q₂` asks `#Q₁(D) ≤ #Q₂(D)` for every finite database `D`; under bag-set
semantics only databases with multiplicities in `{0, 1}` are considered.

Besides the definitions this file proves two counting tools: `count` is invariant under injective
renaming of variables (`count_rename`), and the `σ`-representative formula `count_eq_sigma`
expressing `#Q(D)` as a constrained sum over total assignments of a finite variable type.
-/

open Finset

namespace CQC

/-- A Boolean conjunctive query: a list of atoms, each a relation name and a list of variables. -/
abbrev CQ (R V : Type) := List (R × List V)

/-- A bag database over the domain `Dom`: the multiplicity of each tuple in each relation. -/
abbrev DB (R Dom : Type) := R → List Dom → ℕ

namespace DB

variable {R Dom : Type}

/-- Only finitely many facts have nonzero multiplicity. -/
def Finite (D : DB R Dom) : Prop := ∃ s : Finset (R × List Dom), ∀ r t, D r t ≠ 0 → (r, t) ∈ s

/-- A set database: every multiplicity is `0` or `1`. -/
def IsSet (D : DB R Dom) : Prop := ∀ r t, D r t ≤ 1

end DB

/-- `some l` if all entries of the list are `some`. -/
def allSome {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: l => (allSome l).map (a :: ·)

theorem allSome_map_some {α : Type} (l : List α) : allSome (l.map some) = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [allSome, ih]

namespace CQ

variable {R V : Type} [DecidableEq V]

/-- The variables of a query. -/
def vars (Q : CQ R V) : Finset V := (Q.flatMap Prod.snd).toFinset

theorem mem_vars {Q : CQ R V} {v : V} : v ∈ Q.vars ↔ ∃ a ∈ Q, v ∈ a.2 := by
  simp [vars, List.mem_flatMap]

/-- Multiplicity of a tuple of partial values (zero if a value is missing). -/
def dbAt {Dom : Type} (D : DB R Dom) (r : R) (l : List (Option Dom)) : ℕ :=
  match allSome l with
  | some t => D r t
  | none => 0

theorem dbAt_map_some {Dom : Type} (D : DB R Dom) (r : R) (l : List Dom) :
    dbAt D r (l.map some) = D r l := by
  simp [dbAt, allSome_map_some]

/-- An assignment of the variables of `Q`, extended by `none` to all of `V`. -/
def ext {Dom : Type} (Q : CQ R V) (f : Q.vars → Dom) (v : V) : Option Dom :=
  if h : v ∈ Q.vars then some (f ⟨v, h⟩) else none

/-- **The number of answers** `#Q(D) = ∑_{f : vars(Q) → dom(D)} ∏_{R(x) ∈ Q} m_R(f(x))`. -/
def count {Dom : Type} [Fintype Dom] (Q : CQ R V) (D : DB R Dom) : ℕ :=
  ∑ f : Q.vars → Dom, (Q.map fun a => dbAt D a.1 (a.2.map (Q.ext f))).prod

/-- The weight `∏_{R(x) ∈ Q} m_R(F(x))` of a total assignment `F`. -/
def weight {Dom : Type} (Q : CQ R V) (D : DB R Dom) (F : V → Dom) : ℕ :=
  (Q.map fun a => D a.1 (a.2.map F)).prod

theorem prod_ext_eq {Dom : Type} (Q : CQ R V) (D : DB R Dom) (f : Q.vars → Dom) (F : V → Dom)
    (hf : ∀ v (h : v ∈ Q.vars), f ⟨v, h⟩ = F v) :
    (Q.map fun a => dbAt D a.1 (a.2.map (Q.ext f))).prod = Q.weight D F := by
  unfold weight
  congr 1
  apply List.map_congr_left
  intro a ha
  have : a.2.map (Q.ext f) = (a.2.map F).map some := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    have hv' : v ∈ Q.vars := mem_vars.mpr ⟨a, ha, hv⟩
    simp [ext, hv', hf v hv']
  rw [this, dbAt_map_some]

/-- **Counting with representatives.** Let `σ` map every variable slot of a finite type `W` to a
variable of `Q`, fixing the variables of `Q`. Then `#Q(D)` is the sum of the weights of the total
assignments that are constant along `σ`. -/
theorem count_eq_sigma {W Dom : Type} [Fintype W] [DecidableEq W] [Fintype Dom] [DecidableEq Dom]
    (Q : CQ R W) (D : DB R Dom) (σ : W → W) (hσ : ∀ w, σ w ∈ Q.vars)
    (hσv : ∀ v ∈ Q.vars, σ v = v) :
    Q.count D = ∑ F : W → Dom, if (∀ w, F w = F (σ w)) then Q.weight D F else 0 := by
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (univ.filter fun F : W → Dom => ∀ w, F w = F (σ w))
    (p := fun F : W → Dom => ∀ w, F w = F (σ w)) (by simp)]
  unfold count
  let e : {F : W → Dom // ∀ w, F w = F (σ w)} ≃ (Q.vars → Dom) :=
    { toFun := fun F v => F.1 v.1
      invFun := fun f => ⟨fun w => f ⟨σ w, hσ w⟩, fun w => by
        have : σ (σ w) = σ w := hσv _ (hσ w)
        simp only [this]⟩
      left_inv := fun F => Subtype.ext (funext fun w => (F.2 w).symm)
      right_inv := fun f => funext fun v => by
        have : σ v.1 = v.1 := hσv v.1 v.2
        simp only [this] }
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro F _
  apply prod_ext_eq
  intro v h
  rfl

/-- Renaming the variables of a query. -/
def rename {V' : Type} (e : V → V') (Q : CQ R V) : CQ R V' := Q.map fun a => (a.1, a.2.map e)

theorem vars_rename {V' : Type} [DecidableEq V'] (e : V → V') (Q : CQ R V) :
    (Q.rename e).vars = Q.vars.image e := by
  ext u
  simp only [mem_vars, rename, List.mem_map, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hu⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact ⟨v, ⟨a, ha, hv⟩, rfl⟩
  · rintro ⟨v, ⟨a, ha, hv⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

omit [DecidableEq V] in
theorem map_rename {V' β : Type} (e : V → V') (Q : CQ R V) (F : R × List V' → β) :
    (Q.rename e).map F = Q.map (fun a => F (a.1, a.2.map e)) :=
  List.map_map

/-- **`#Q(D)` is invariant under injective renaming of variables.** -/
theorem count_rename {V' Dom : Type} [DecidableEq V'] [Fintype Dom] (e : V → V')
    (he : Function.Injective e) (Q : CQ R V) (D : DB R Dom) :
    (Q.rename e).count D = Q.count D := by
  classical
  have hvr : ∀ v ∈ Q.vars, e v ∈ (Q.rename e).vars := by
    intro v hv; rw [vars_rename]; exact mem_image_of_mem e hv
  let ψ : Q.vars ≃ (Q.rename e).vars :=
    Equiv.ofBijective (fun v => ⟨e v.1, hvr v.1 v.2⟩) ⟨fun a b hab => Subtype.ext (he
      (congrArg Subtype.val hab)), fun u => by
        have hu : u.1 ∈ Q.vars.image e := by rw [← vars_rename]; exact u.2
        obtain ⟨v, hv', hvu⟩ := mem_image.mp hu
        exact ⟨⟨v, hv'⟩, Subtype.ext hvu⟩⟩
  have key : ∀ (f : Q.vars → Dom) v, v ∈ Q.vars →
      (Q.rename e).ext ((ψ.arrowCongr (Equiv.refl Dom)) f) (e v) = Q.ext f v := by
    intro f v hv1
    have hv2 := hvr v hv1
    have hψ : ψ.symm ⟨e v, hv2⟩ = ⟨v, hv1⟩ := by rw [Equiv.symm_apply_eq]; rfl
    simp [ext, hv1, hv2, Equiv.arrowCongr_apply, hψ]
  unfold count
  symm
  apply Fintype.sum_equiv (ψ.arrowCongr (Equiv.refl Dom))
  intro f
  rw [map_rename]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro v hv
  exact (key f v (mem_vars.mpr ⟨a, ha, hv⟩)).symm

/-- Every variable of a list of atoms with all variables in a set `s` lies in `s`. -/
theorem vars_subset {Q : CQ R V} {s : Finset V} (h : ∀ a ∈ Q, ∀ v ∈ a.2, v ∈ s) :
    Q.vars ⊆ s := by
  intro v hv
  obtain ⟨a, ha, hva⟩ := mem_vars.mp hv
  exact h a ha v hva

end CQ

open CQ

variable {R : Type}

/-- **Bag containment** `Q₁ ⊆ Q₂`: `#Q₁(D) ≤ #Q₂(D)` for every finite bag database `D` over a
finite domain. -/
def BagContained {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂] (Q₁ : CQ R V₁)
    (Q₂ : CQ R V₂) : Prop :=
  ∀ (Dom : Type) [Fintype Dom] (D : DB R Dom), D.Finite → Q₁.count D ≤ Q₂.count D

/-- **Bag-set containment**: the same comparison on finite set databases (multiplicities in
`{0, 1}`). -/
def SetContained {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂] (Q₁ : CQ R V₁)
    (Q₂ : CQ R V₂) : Prop :=
  ∀ (Dom : Type) [Fintype Dom] (D : DB R Dom), D.Finite → D.IsSet → Q₁.count D ≤ Q₂.count D

theorem BagContained.setContained {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    {Q₁ : CQ R V₁} {Q₂ : CQ R V₂} (h : BagContained Q₁ Q₂) : SetContained Q₁ Q₂ :=
  fun Dom _ D hD _ => h Dom D hD

theorem bagContained_rename_iff {V₁ V₂ V₁' V₂' : Type} [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq V₁'] [DecidableEq V₂'] {Q₁ : CQ R V₁} {Q₂ : CQ R V₂} {e₁ : V₁ → V₁'}
    {e₂ : V₂ → V₂'} (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂) :
    BagContained (Q₁.rename e₁) (Q₂.rename e₂) ↔ BagContained Q₁ Q₂ := by
  unfold BagContained
  simp only [count_rename _ h₁, count_rename _ h₂]

theorem setContained_rename_iff {V₁ V₂ V₁' V₂' : Type} [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq V₁'] [DecidableEq V₂'] {Q₁ : CQ R V₁} {Q₂ : CQ R V₂} {e₁ : V₁ → V₁'}
    {e₂ : V₂ → V₂'} (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂) :
    SetContained (Q₁.rename e₁) (Q₂.rename e₂) ↔ SetContained Q₁ Q₂ := by
  unfold SetContained
  simp only [count_rename _ h₁, count_rename _ h₂]

end CQC
