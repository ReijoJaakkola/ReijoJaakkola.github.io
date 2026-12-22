import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# 005: propositional logic and propositional interpolants

Section `int:sec:circuits` of 005 compares interpolants in `UGF₁` with interpolants in ordinary
propositional logic. This file sets up propositional logic.

* `PL α`: propositional formulas over the variables `α`, with the truth constants `⊤`, `⊥` and the
  connectives `¬`, `∧`, `∨`. Every symbol has size one (`PL.size`), as 005 prescribes for `⊤`, `⊥`.
* `PL.dag`: the DAG-size, measured as in 005 §2: the nodes of the smallest DAG (one per distinct
  subformula) plus the sizes of their labels, here one per node.
* `PL.IsInterp F G I`: `I` is a Craig interpolant for the valid implication `F ⊨ G`: its variables
  occur in both `F` and `G`, and `F ⊨ I ⊨ G`.
* `PL.InterpBound c`: every valid implication `F ⊨ G` between formulas over the variables `ℕ` with
  `|F| + |G| ≤ N` has an interpolant of DAG-size at most `c N`. The function `c_PL` of 005 (the
  maximum over such implications of the least DAG-size of an interpolant) is the least function
  with this property, so a bound proved for every `c` with `InterpBound c` is a bound in terms of
  `c_PL`.
* `PL.InterpBound.transfer`: the same holds for formulas over any type of variables, by renaming
  the finitely many variables that occur into `ℕ` and back.
-/

namespace OpenProblems

namespace UGF1

/-- Propositional formulas over the variables `α`. -/
inductive PL (α : Type) : Type
  | var (a : α)
  | top
  | bot
  | neg (F : PL α)
  | conj (F G : PL α)
  | disj (F G : PL α)

namespace PL

open scoped Classical

variable {α β γ : Type}

/-- Truth under a valuation. -/
def eval (v : α → Prop) : PL α → Prop
  | var a => v a
  | top => True
  | bot => False
  | neg F => ¬ eval v F
  | conj F G => eval v F ∧ eval v G
  | disj F G => eval v F ∨ eval v G

/-- The number of symbols. -/
def size : PL α → ℕ
  | var _ => 1
  | top => 1
  | bot => 1
  | neg F => F.size + 1
  | conj F G => F.size + G.size + 1
  | disj F G => F.size + G.size + 1

/-- The variables that occur. -/
noncomputable def vars : PL α → Finset α
  | var a => {a}
  | top => ∅
  | bot => ∅
  | neg F => F.vars
  | conj F G => F.vars ∪ G.vars
  | disj F G => F.vars ∪ G.vars

/-- The subformulas. -/
noncomputable def subF : PL α → Finset (PL α)
  | var a => {var a}
  | top => {top}
  | bot => {bot}
  | neg F => insert (neg F) F.subF
  | conj F G => insert (conj F G) (F.subF ∪ G.subF)
  | disj F G => insert (disj F G) (F.subF ∪ G.subF)

/-- **DAG-size** (005 §2): the nodes of the smallest DAG, one per distinct subformula, plus the
sizes of their labels, each of size one. -/
noncomputable def dag (F : PL α) : ℕ := F.subF.card + F.subF.card

/-- `F ⊨ G`. -/
def Entails (F G : PL α) : Prop := ∀ v : α → Prop, eval v F → eval v G

/-- `I` is a Craig interpolant for `F ⊨ G`. -/
def IsInterp (F G I : PL α) : Prop :=
  (∀ a ∈ I.vars, a ∈ F.vars ∧ a ∈ G.vars) ∧ Entails F I ∧ Entails I G

/-- Every valid implication between propositional formulas of combined size at most `N` has an
interpolant of DAG-size at most `c N`. The function `c_PL` of 005 is the least such `c`. -/
def InterpBound (c : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F G : PL ℕ), F.size + G.size ≤ N → Entails F G →
    ∃ I : PL ℕ, IsInterp F G I ∧ I.dag ≤ c N

/-! ### Basic facts -/

theorem eval_congr {v v' : α → Prop} :
    ∀ F : PL α, (∀ a ∈ F.vars, (v a ↔ v' a)) → (eval v F ↔ eval v' F)
  | var a, h => h a (by simp [vars])
  | top, _ => Iff.rfl
  | bot, _ => Iff.rfl
  | neg F, h => by
    simp only [eval]
    rw [eval_congr F h]
  | conj F G, h => by
    simp only [eval]
    rw [eval_congr F fun a ha => h a (by simp [vars, ha]),
      eval_congr G fun a ha => h a (by simp [vars, ha])]
  | disj F G, h => by
    simp only [eval]
    rw [eval_congr F fun a ha => h a (by simp [vars, ha]),
      eval_congr G fun a ha => h a (by simp [vars, ha])]

theorem self_mem_subF (F : PL α) : F ∈ F.subF := by
  cases F <;> simp [subF]

theorem mem_vars_conj {a : α} {F G : PL α} : a ∈ (conj F G).vars ↔ a ∈ F.vars ∨ a ∈ G.vars := by
  simp [vars]

theorem mem_vars_disj {a : α} {F G : PL α} : a ∈ (disj F G).vars ↔ a ∈ F.vars ∨ a ∈ G.vars := by
  simp [vars]

theorem one_le_size (F : PL α) : 1 ≤ F.size := by
  cases F <;> simp [size]

/-! ### Substitution of leaves -/

/-- Substitution of formulas for the variables. -/
def subst (σ : α → PL β) : PL α → PL β
  | var a => σ a
  | top => top
  | bot => bot
  | neg F => neg (subst σ F)
  | conj F G => conj (subst σ F) (subst σ G)
  | disj F G => disj (subst σ F) (subst σ G)

/-- A leaf: a variable or a truth constant. -/
def Leaf : PL β → Prop
  | var _ => True
  | top => True
  | bot => True
  | _ => False

theorem eval_subst (σ : α → PL β) (v : β → Prop) :
    ∀ F : PL α, eval v (subst σ F) ↔ eval (fun a => eval v (σ a)) F
  | var _ => Iff.rfl
  | top => Iff.rfl
  | bot => Iff.rfl
  | neg F => by simp only [subst, eval, eval_subst σ v F]
  | conj F G => by simp only [subst, eval, eval_subst σ v F, eval_subst σ v G]
  | disj F G => by simp only [subst, eval, eval_subst σ v F, eval_subst σ v G]

theorem vars_subst (σ : α → PL β) :
    ∀ F : PL α, ∀ b ∈ (subst σ F).vars, ∃ a ∈ F.vars, b ∈ (σ a).vars
  | var a, b, h => ⟨a, by simp [vars], h⟩
  | top, b, h => by simp [subst, vars] at h
  | bot, b, h => by simp [subst, vars] at h
  | neg F, b, h => vars_subst σ F b h
  | conj F G, b, h => by
    simp only [subst, vars, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨a, ha, hb⟩ := vars_subst σ F b h
      exact ⟨a, by simp [vars, ha], hb⟩
    · obtain ⟨a, ha, hb⟩ := vars_subst σ G b h
      exact ⟨a, by simp [vars, ha], hb⟩
  | disj F G, b, h => by
    simp only [subst, vars, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨a, ha, hb⟩ := vars_subst σ F b h
      exact ⟨a, by simp [vars, ha], hb⟩
    · obtain ⟨a, ha, hb⟩ := vars_subst σ G b h
      exact ⟨a, by simp [vars, ha], hb⟩

theorem size_leaf {L : PL β} (h : L.Leaf) : L.size = 1 := by
  cases L <;> simp_all [Leaf, size]

theorem subF_leaf {L : PL β} (h : L.Leaf) : L.subF = {L} := by
  cases L <;> simp_all [Leaf, subF]

theorem size_subst {σ : α → PL β} (hσ : ∀ a, (σ a).Leaf) : ∀ F : PL α, (subst σ F).size = F.size
  | var a => size_leaf (hσ a)
  | top => rfl
  | bot => rfl
  | neg F => by simp only [subst, size, size_subst hσ F]
  | conj F G => by simp only [subst, size, size_subst hσ F, size_subst hσ G]
  | disj F G => by simp only [subst, size, size_subst hσ F, size_subst hσ G]

theorem subF_subst {σ : α → PL β} (hσ : ∀ a, (σ a).Leaf) :
    ∀ F : PL α, (subst σ F).subF = F.subF.image (subst σ)
  | var a => by rw [subst, subF_leaf (hσ a)]; simp [subF, subst]
  | top => by simp [subst, subF]
  | bot => by simp [subst, subF]
  | neg F => by
    simp only [subst, subF, subF_subst hσ F, Finset.image_insert]
  | conj F G => by
    simp only [subst, subF, subF_subst hσ F, subF_subst hσ G, Finset.image_insert,
      Finset.image_union]
  | disj F G => by
    simp only [subst, subF, subF_subst hσ F, subF_subst hσ G, Finset.image_insert,
      Finset.image_union]

/-- Substituting leaves does not increase the DAG-size. -/
theorem dag_subst_le {σ : α → PL β} (hσ : ∀ a, (σ a).Leaf) (F : PL α) :
    (subst σ F).dag ≤ F.dag := by
  unfold dag
  rw [subF_subst hσ F]
  have := Finset.card_image_le (s := F.subF) (f := subst σ)
  omega

/-! ### Renaming into `ℕ` -/

/-- **Transfer.** `InterpBound c` gives interpolants of DAG-size at most `c N` for valid
implications of size at most `N` over any type of variables. -/
theorem InterpBound.transfer {c : ℕ → ℕ} (hc : InterpBound c) {N : ℕ} (F G : PL β)
    (hN : F.size + G.size ≤ N) (h : Entails F G) : ∃ I : PL β, IsInterp F G I ∧ I.dag ≤ c N := by
  set X : Finset β := F.vars ∪ G.vars with hX
  let e : X ≃ Fin X.card := X.equivFin
  let ρ : β → ℕ := fun b => if hb : b ∈ X then ((e ⟨b, hb⟩ : Fin X.card) : ℕ) else 0
  let back : ℕ → PL β := fun n => if hn : n < X.card then var (e.symm ⟨n, hn⟩).1 else bot
  have hρ : ∀ b (hb : b ∈ X), ρ b = ((e ⟨b, hb⟩ : Fin X.card) : ℕ) := fun b hb => by
    simp [ρ, hb]
  have hback : ∀ b (hb : b ∈ X), back (ρ b) = var b := fun b hb => by
    have hlt : ρ b < X.card := by rw [hρ b hb]; exact (e ⟨b, hb⟩).2
    simp only [back, hlt, dite_true]
    congr 1
    have : (⟨ρ b, hlt⟩ : Fin X.card) = e ⟨b, hb⟩ := Fin.ext (hρ b hb)
    rw [this, Equiv.symm_apply_apply]
  have hleafρ : ∀ b, (var (ρ b) : PL ℕ).Leaf := fun _ => trivial
  have hleafb : ∀ n, (back n).Leaf := fun n => by
    simp only [back]
    split_ifs <;> trivial
  set F' := subst (fun b => var (ρ b)) F with hF'
  set G' := subst (fun b => var (ρ b)) G with hG'
  have hsize : F'.size + G'.size ≤ N := by
    rw [hF', hG', size_subst hleafρ, size_subst hleafρ]
    exact hN
  have hent : Entails F' G' := by
    intro u hu
    rw [hG', eval_subst]
    rw [hF', eval_subst] at hu
    exact h _ hu
  obtain ⟨I', ⟨hv, h1, h2⟩, hd⟩ := hc N F' G' hsize hent
  refine ⟨subst back I', ⟨?_, ?_, ?_⟩, (dag_subst_le hleafb I').trans hd⟩
  · intro b hb
    obtain ⟨n, hn, hbn⟩ := vars_subst back I' b hb
    have hn' := hv n hn
    obtain ⟨b1, hb1, hn1⟩ := vars_subst _ F n hn'.1
    obtain ⟨b2, hb2, hn2⟩ := vars_subst _ G n hn'.2
    simp only [vars, Finset.mem_singleton] at hn1 hn2
    have hX1 : b1 ∈ X := Finset.mem_union_left _ hb1
    have hX2 : b2 ∈ X := Finset.mem_union_right _ hb2
    have e1 : b = b1 := by
      rw [hn1, hback b1 hX1] at hbn
      simpa [vars] using hbn
    have e2 : b = b2 := by
      rw [hn2, hback b2 hX2] at hbn
      simpa [vars] using hbn
    exact ⟨e1 ▸ hb1, e2 ▸ hb2⟩
  · intro v hF
    rw [eval_subst]
    refine h1 _ ?_
    rw [hF', eval_subst]
    refine (eval_congr F fun b hb => ?_).1 hF
    show v b ↔ eval v (back (ρ b))
    rw [hback b (Finset.mem_union_left _ hb)]
    rfl
  · intro v hI
    rw [eval_subst] at hI
    have := h2 _ hI
    rw [hG', eval_subst] at this
    refine (eval_congr G fun b hb => ?_).1 this
    show eval v (back (ρ b)) ↔ v b
    rw [hback b (Finset.mem_union_right _ hb)]
    rfl

/-! ### Conjunctions and disjunctions of lists -/

/-- The conjunction of a list (`⊤` for the empty list). -/
def conjL : List (PL α) → PL α
  | [] => top
  | F :: l => conj F (conjL l)

/-- The disjunction of a list (`⊥` for the empty list). -/
def disjL : List (PL α) → PL α
  | [] => bot
  | F :: l => disj F (disjL l)

theorem eval_conjL (v : α → Prop) : ∀ l : List (PL α), eval v (conjL l) ↔ ∀ F ∈ l, eval v F
  | [] => by simp [conjL, eval]
  | F :: l => by simp [conjL, eval, eval_conjL v l]

theorem eval_disjL (v : α → Prop) : ∀ l : List (PL α), eval v (disjL l) ↔ ∃ F ∈ l, eval v F
  | [] => by simp [disjL, eval]
  | F :: l => by simp [disjL, eval, eval_disjL v l]

theorem size_conjL : ∀ l : List (PL α), (conjL l).size = (l.map fun F => F.size + 1).sum + 1
  | [] => rfl
  | F :: l => by simp only [conjL, size, size_conjL l, List.map_cons, List.sum_cons]; omega

theorem size_disjL : ∀ l : List (PL α), (disjL l).size = (l.map fun F => F.size + 1).sum + 1
  | [] => rfl
  | F :: l => by simp only [disjL, size, size_disjL l, List.map_cons, List.sum_cons]; omega

theorem vars_conjL : ∀ (l : List (PL α)), ∀ a ∈ (conjL l).vars, ∃ F ∈ l, a ∈ F.vars
  | [], a, h => by simp [conjL, vars] at h
  | F :: l, a, h => by
    simp only [conjL, vars, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨F, List.mem_cons_self .., h⟩
    · obtain ⟨G, hG, ha⟩ := vars_conjL l a h
      exact ⟨G, List.mem_cons_of_mem _ hG, ha⟩

theorem vars_disjL : ∀ (l : List (PL α)), ∀ a ∈ (disjL l).vars, ∃ F ∈ l, a ∈ F.vars
  | [], a, h => by simp [disjL, vars] at h
  | F :: l, a, h => by
    simp only [disjL, vars, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨F, List.mem_cons_self .., h⟩
    · obtain ⟨G, hG, ha⟩ := vars_disjL l a h
      exact ⟨G, List.mem_cons_of_mem _ hG, ha⟩

theorem sum_map_le_mul {δ : Type} (f : δ → ℕ) (B : ℕ) :
    ∀ l : List δ, (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x (List.mem_cons_self ..)
    have h2 := sum_map_le_mul f B l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem size_conjL_le (l : List (PL α)) (B : ℕ) (h : ∀ F ∈ l, F.size ≤ B) :
    (conjL l).size ≤ l.length * (B + 1) + 1 := by
  rw [size_conjL]
  have := sum_map_le_mul (fun F : PL α => F.size + 1) (B + 1) l fun F hF => by
    have := h F hF
    omega
  omega

theorem size_disjL_le (l : List (PL α)) (B : ℕ) (h : ∀ F ∈ l, F.size ≤ B) :
    (disjL l).size ≤ l.length * (B + 1) + 1 := by
  rw [size_disjL]
  have := sum_map_le_mul (fun F : PL α => F.size + 1) (B + 1) l fun F hF => by
    have := h F hF
    omega
  omega

end PL

end UGF1

end OpenProblems
