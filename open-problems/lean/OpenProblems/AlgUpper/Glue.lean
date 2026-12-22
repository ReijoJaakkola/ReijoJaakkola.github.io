import OpenProblems.AlgUpper.Struct

/-!
# 001, upper bound: sections and the expansion lemma

Lemma `alg:lem:glue` of problem 001. For a normal system `S`, the section system `S.sec` consists of
the equations of `S` of arity at least three (an equation `P = ∃Q` counts with the arity of `Q`),
with every arity lowered by one. Its unary symbols are the binary boundary symbols of `S`.

* `section_model`: in a model `M` of `S`, the section `secM M a` at an element `a`
  (`R'(b̄) ↔ R(a, b̄)`) is a model of `S.sec`, and the number of elements of each cell `σ'` is the
  boundary marginal `(alg:quant:marg)` of the profile of `a`.
* `glue`: conversely, if `A` is countable and for every `a` there is a countable model of `S.sec` with
  the boundary marginals of the profile of `a`, then the relations of arity at least three can be
  redefined so that every higher-arity equation holds, keeping all relations of arity at most two.

The proof of `glue` transports each witness along a bijection that maps every cell `σ'` of the witness
onto the set of `b` with `σ(a, b)`; such bijections exist because both sets are countable and have
the same number of elements.
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

variable {S : Sys}

/-! ## Lists -/

section Lists

variable {A : Type*}

theorem forall_len_succ {n : ℕ} {P : List A → Prop} :
    (∀ l : List A, l.length = n + 1 → P l) ↔ ∀ a (l : List A), l.length = n → P (a :: l) := by
  constructor
  · intro h a l hl
    exact h (a :: l) (by simp [hl])
  · intro h l hl
    cases l with
    | nil => simp at hl
    | cons a l => exact h a l (by simpa using hl)

end Lists

/-! ## The section system -/

/-- The section of a structure at `a`: `R'(b̄) ↔ R(a, b̄)`. -/
def secM {A : Type*} (M : ℕ → List A → Prop) (a : A) : ℕ → List A → Prop :=
  fun p l => M p (a :: l)

theorem mem_higher {e : Eqn} : e ∈ S.higher ↔ e ∈ S.eqs ∧ 3 ≤ e.height S.ar := by
  simp [Sys.higher, List.mem_filter]

theorem mem_lower {e : Eqn} : e ∈ S.lower ↔ e ∈ S.eqs ∧ e.height S.ar ≤ 2 := by
  simp [Sys.lower, List.mem_filter]

theorem sec_ar (p : ℕ) : S.sec.ar p = S.ar p - 1 := rfl

theorem sec_eqs : S.sec.eqs = S.higher := rfl

theorem wf_sec_of {e : Eqn} (hwf : e.WF S.ar) (hh : 3 ≤ e.height S.ar) : e.WF S.sec.ar := by
  cases e <;> simp only [Eqn.WF, Eqn.height, sec_ar] at * <;> omega

theorem height_sec {e : Eqn} (hh : 3 ≤ e.height S.ar) : e.height S.sec.ar = e.height S.ar - 1 := by
  cases e <;> simp only [Eqn.height, sec_ar] at *

theorem sec_WF (hS : S.WF) : S.sec.WF :=
  ⟨fun e he => wf_sec_of (hS.1 e (mem_higher.mp he).1) (mem_higher.mp he).2,
    fun pb h => by simp [Sys.sec] at h⟩

/-- In an equation of arity at least three every symbol has arity at least two. -/
theorem two_le_ar_of_high {ar : ℕ → ℕ} {e : Eqn} (hwf : e.WF ar) (hh : 3 ≤ e.height ar) {p : ℕ}
    (hp : p ∈ e.preds) : 2 ≤ ar p := by
  cases e <;> simp only [Eqn.WF, Eqn.height, Eqn.preds, List.mem_cons, List.not_mem_nil,
    or_false] at hwf hh hp <;> rcases hp with rfl | rfl | rfl <;> omega

/-- In an equation of arity at most two every symbol has arity at most two. -/
theorem ar_le_two_of_low {ar : ℕ → ℕ} {e : Eqn} (hwf : e.WF ar) (hh : e.height ar ≤ 2) {p : ℕ}
    (hp : p ∈ e.preds) : ar p ≤ 2 := by
  cases e <;> simp only [Eqn.WF, Eqn.height, Eqn.preds, List.mem_cons, List.not_mem_nil,
    or_false] at hwf hh hp <;> rcases hp with rfl | rfl | rfl <;> omega

theorem sec_U1_sub_B2 {p : ℕ} (hp : p ∈ S.sec.U1) : p ∈ S.B2 := by
  unfold Sys.U1 at hp
  unfold Sys.B2
  rw [Finset.mem_filter] at hp ⊢
  obtain ⟨h1, h2⟩ := hp
  rw [List.mem_toFinset, List.mem_flatMap] at h1 ⊢
  obtain ⟨e, he, hpe⟩ := h1
  refine ⟨⟨e, (mem_higher.mp he).1, hpe⟩, ?_⟩
  rw [sec_ar] at h2
  omega

/-! ## Equations under congruence, transport and sections -/

/-- An equation only looks at its symbols at their arities. -/
theorem Eqn.holds_congr {A : Type*} {ar : ℕ → ℕ} {e : Eqn} (hwf : e.WF ar)
    {M₁ M₂ : ℕ → List A → Prop}
    (h : ∀ p ∈ e.preds, ∀ l : List A, l.length = ar p → (M₁ p l ↔ M₂ p l)) :
    e.Holds ar M₁ ↔ e.Holds ar M₂ := by
  cases e with
  | copy p q =>
    simp only [Eqn.WF] at hwf
    have hp := h p (by simp [Eqn.preds])
    have hq := h q (by simp [Eqn.preds])
    exact forall_congr' fun l => forall_congr' fun hl =>
      iff_congr (hp l hl) (hq l (by omega))
  | neg p q =>
    simp only [Eqn.WF] at hwf
    have hp := h p (by simp [Eqn.preds])
    have hq := h q (by simp [Eqn.preds])
    exact forall_congr' fun l => forall_congr' fun hl =>
      iff_congr (hp l hl) (not_congr (hq l (by omega)))
  | inter p q r =>
    simp only [Eqn.WF] at hwf
    have hp := h p (by simp [Eqn.preds])
    have hq := h q (by simp [Eqn.preds])
    have hr := h r (by simp [Eqn.preds])
    exact forall_congr' fun l => forall_congr' fun hl =>
      iff_congr (hp l hl) (and_congr (hq l (by omega)) (hr l (by omega)))
  | swap p q =>
    simp only [Eqn.WF] at hwf
    have hp := h p (by simp [Eqn.preds])
    have hq := h q (by simp [Eqn.preds])
    exact forall_congr' fun l => forall_congr' fun a => forall_congr' fun b =>
      forall_congr' fun hl => iff_congr (hp _ (by simp; omega)) (hq _ (by simp; omega))
  | eq p q =>
    simp only [Eqn.WF] at hwf
    have hp := h p (by simp [Eqn.preds])
    have hq := h q (by simp [Eqn.preds])
    exact forall_congr' fun l => forall_congr' fun a => forall_congr' fun b =>
      forall_congr' fun hl => iff_congr (hp _ (by simp; omega))
        (and_congr (hq _ (by simp; omega)) Iff.rfl)
  | proj p q =>
    simp only [Eqn.WF] at hwf
    have hp := h p (by simp [Eqn.preds])
    have hq := h q (by simp [Eqn.preds])
    exact forall_congr' fun l => forall_congr' fun hl =>
      iff_congr (hp l hl) (exists_congr fun a => hq _ (by simp; omega))

section Transport

variable {A B : Type*} (π : A ≃ B)

theorem map_symm_map (l : List B) : (l.map π.symm).map π = l := by
  simp [List.map_map, Function.comp_def]

/-- Equations are invariant under bijections. -/
theorem Eqn.holds_map_equiv {ar : ℕ → ℕ} {e : Eqn} (N : ℕ → List B → Prop) :
    e.Holds ar (fun p l => N p (l.map π)) ↔ e.Holds ar N := by
  cases e with
  | copy p q =>
    simp only [Eqn.Holds]
    constructor
    · intro H l hl
      have := H (l.map π.symm) (by simpa using hl)
      rwa [map_symm_map] at this
    · intro H l hl
      exact H (l.map π) (by simpa using hl)
  | neg p q =>
    simp only [Eqn.Holds]
    constructor
    · intro H l hl
      have := H (l.map π.symm) (by simpa using hl)
      rwa [map_symm_map] at this
    · intro H l hl
      exact H (l.map π) (by simpa using hl)
  | inter p q r =>
    simp only [Eqn.Holds]
    constructor
    · intro H l hl
      have := H (l.map π.symm) (by simpa using hl)
      rwa [map_symm_map] at this
    · intro H l hl
      exact H (l.map π) (by simpa using hl)
  | swap p q =>
    simp only [Eqn.Holds]
    constructor
    · intro H l a b hl
      have := H (l.map π.symm) (π.symm a) (π.symm b) (by simpa using hl)
      simpa [List.map_append, map_symm_map] using this
    · intro H l a b hl
      have := H (l.map π) (π a) (π b) (by simpa using hl)
      simpa [List.map_append] using this
  | eq p q =>
    simp only [Eqn.Holds]
    constructor
    · intro H l a b hl
      have := H (l.map π.symm) (π.symm a) (π.symm b) (by simpa using hl)
      simpa [List.map_append, map_symm_map] using this
    · intro H l a b hl
      have := H (l.map π) (π a) (π b) (by simpa using hl)
      simpa [List.map_append] using this
  | proj p q =>
    simp only [Eqn.Holds]
    constructor
    · intro H l hl
      have := H (l.map π.symm) (by simpa using hl)
      rw [map_symm_map] at this
      rw [this]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨π a, by simpa [List.map_append, map_symm_map] using ha⟩
      · rintro ⟨b, hb⟩
        exact ⟨π.symm b, by simpa [List.map_append, map_symm_map] using hb⟩
    · intro H l hl
      have := H (l.map π) (by simpa using hl)
      rw [this]
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨π.symm b, by simpa [List.map_append] using hb⟩
      · rintro ⟨a, ha⟩
        exact ⟨π a, by simpa [List.map_append] using ha⟩

end Transport

/-- A higher-arity equation holds iff it holds in every section, with the arities lowered. -/
theorem holds_iff_sections {A : Type*} {e : Eqn} (hwf : e.WF S.ar) (hh : 3 ≤ e.height S.ar)
    (M : ℕ → List A → Prop) :
    e.Holds S.ar M ↔ ∀ a, e.Holds S.sec.ar (secM M a) := by
  cases e with
  | copy p q =>
    simp only [Eqn.height] at hh
    obtain ⟨n, hn⟩ : ∃ n, S.ar p = n + 1 := ⟨S.ar p - 1, by omega⟩
    simp only [Eqn.Holds, secM, sec_ar, hn, Nat.add_sub_cancel]
    exact forall_len_succ (P := fun l => M p l ↔ M q l)
  | neg p q =>
    simp only [Eqn.height] at hh
    obtain ⟨n, hn⟩ : ∃ n, S.ar p = n + 1 := ⟨S.ar p - 1, by omega⟩
    simp only [Eqn.Holds, secM, sec_ar, hn, Nat.add_sub_cancel]
    exact forall_len_succ (P := fun l => M p l ↔ ¬ M q l)
  | inter p q r =>
    simp only [Eqn.height] at hh
    obtain ⟨n, hn⟩ : ∃ n, S.ar p = n + 1 := ⟨S.ar p - 1, by omega⟩
    simp only [Eqn.Holds, secM, sec_ar, hn, Nat.add_sub_cancel]
    exact forall_len_succ (P := fun l => M p l ↔ M q l ∧ M r l)
  | swap p q =>
    simp only [Eqn.height] at hh
    simp only [Eqn.Holds, secM, sec_ar]
    constructor
    · intro H c l a b hl
      exact H (c :: l) a b (by simp only [List.length_cons]; omega)
    · intro H l a b hl
      cases l with
      | nil => simp only [List.length_nil] at hl; omega
      | cons c l => exact H c l a b (by simp only [List.length_cons] at hl; omega)
  | eq p q =>
    simp only [Eqn.height] at hh
    simp only [Eqn.Holds, secM, sec_ar]
    constructor
    · intro H c l a b hl
      exact H (c :: l) a b (by simp only [List.length_cons]; omega)
    · intro H l a b hl
      cases l with
      | nil => simp only [List.length_nil] at hl; omega
      | cons c l => exact H c l a b (by simp only [List.length_cons] at hl; omega)
  | proj p q =>
    simp only [Eqn.height, Eqn.WF] at hh hwf
    obtain ⟨n, hn⟩ : ∃ n, S.ar p = n + 1 := ⟨S.ar p - 1, by omega⟩
    simp only [Eqn.Holds, secM, sec_ar, hn, Nat.add_sub_cancel]
    exact forall_len_succ (P := fun l => M p l ↔ ∃ a, M q (l ++ [a]))

/-! ## Counting cells -/

theorem encard_preimage_finset {α β : Type*} (f : α → β) (F : Finset β) :
    {a | f a ∈ F}.encard = ∑ b ∈ F, {a | f a = b}.encard := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert b F hb ih =>
    rw [Finset.sum_insert hb, ← ih]
    have : {a | f a ∈ insert b F} = {a | f a = b} ∪ {a | f a ∈ F} := by
      ext a
      simp
    rw [this, Set.encard_union_eq]
    rw [Set.disjoint_left]
    intro a h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    exact hb (h1 ▸ h2)

/-- The cells of a section count the boundary marginals of the profile. -/
theorem secExt {A : Type*} (M : ℕ → List A → Prop) (a : A) (σ : S.sec.U1 → Bool) :
    {b | (utOf S.sec (secM M a) b).un = σ}.encard = childExt S (prof S M a) σ := by
  have hset : {b | (utOf S.sec (secM M a) b).un = σ} =
      {b | tpOf S M a b ∈ Finset.univ.filter
        (fun τ : Ty S => ∀ R : S.sec.U1, τ.r12 R.1 = σ R)} := by
    ext b
    simp only [Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [funext_iff]
    refine forall_congr' fun R => ?_
    rw [r12_tpOf M (sec_U1_sub_B2 R.2)]
    rfl
  rw [hset, encard_preimage_finset]
  rfl

/-- **Lemma `alg:lem:glue`, the direction from a model to its sections.** -/
theorem section_model (hS : S.WF) {A : Type*} (M : ℕ → List A → Prop) (hM : S.Holds M) (a : A) :
    S.sec.Holds (secM M a) ∧ ExtHolds S.sec (secM M a) (some (childExt S (prof S M a))) := by
  refine ⟨⟨fun e he => ?_, fun pb h => by simp [Sys.sec] at h⟩, fun κ' hκ σ => ?_⟩
  · obtain ⟨he1, hh⟩ := mem_higher.mp he
    exact (holds_iff_sections (hS.1 e he1) hh M).mp (hM.1 e he1) a
  · obtain rfl := Option.some.inj hκ
    exact secExt M a σ

/-! ## Bijections between cells -/

theorem nonempty_equiv_of_card_eq {α β : Type} [Countable α] [Countable β]
    (h : ENat.card α = ENat.card β) : Nonempty (α ≃ β) := by
  rw [← Cardinal.eq]
  apply Cardinal.toENat_injOn Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0
  simpa [Cardinal.toENat_mk] using h

theorem exists_equiv_fibers {A B ι : Type} [Countable A] [Countable B] (f : A → ι) (g : B → ι)
    (h : ∀ i, {a | f a = i}.encard = {b | g b = i}.encard) :
    ∃ π : A ≃ B, ∀ a, g (π a) = f a := by
  let e : ∀ i, {a // f a = i} ≃ {b // g b = i} := fun i =>
    Classical.choice (nonempty_equiv_of_card_eq (h i))
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), fun a => (e (f a) ⟨a, rfl⟩).2⟩

/-! ## The expansion -/

/-- **Lemma `alg:lem:glue`, the direction from sections to a model.** The relations of arity at
least three are redefined from countable witnesses of the children; the relations of arity at most
two are kept. -/
theorem glue_higher (hS : S.WF) {A : Type} [Countable A] (M : ℕ → List A → Prop)
    (hch : ∀ a, ∃ (B : Type) (_ : Countable B) (N : ℕ → List B → Prop), S.sec.Holds N ∧
      ExtHolds S.sec N (some (childExt S (prof S M a)))) :
    ∃ M' : ℕ → List A → Prop, (∀ p (l : List A), l.length ≤ 2 → (M' p l ↔ M p l)) ∧
      ∀ e ∈ S.higher, e.Holds S.ar M' := by
  choose B hB N hN hE using hch
  have hcell : ∀ a, ∃ π : A ≃ B a,
      ∀ b, (utOf S.sec (N a) (π b)).un = (utOf S.sec (secM M a) b).un := by
    intro a
    haveI := hB a
    refine exists_equiv_fibers (fun b => (utOf S.sec (secM M a) b).un)
      (fun y => (utOf S.sec (N a) y).un) (fun σ => ?_)
    show {b | (utOf S.sec (secM M a) b).un = σ}.encard = {y | (utOf S.sec (N a) y).un = σ}.encard
    rw [hE a (childExt S (prof S M a)) rfl σ]
    exact secExt M a σ
  choose π hπ using hcell
  refine ⟨fun p l => if l.length ≤ 2 then M p l else
    (match l with | [] => False | a :: l' => N a p (l'.map (π a))), ?_, ?_⟩
  · intro p l hl
    simp [hl]
  · intro e he
    obtain ⟨he1, hh⟩ := mem_higher.mp he
    rw [holds_iff_sections (hS.1 e he1) hh]
    intro a
    have hwf' := wf_sec_of (hS.1 e he1) hh
    rw [Eqn.holds_congr hwf' (M₂ := fun p l => N a p (l.map (π a)))]
    · rw [Eqn.holds_map_equiv]
      exact (hN a).1 e he
    · intro p hp l hl
      have h2 := two_le_ar_of_high (hS.1 e he1) hh hp
      rw [sec_ar] at hl
      simp only [secM, List.length_cons]
      by_cases hl2 : l.length + 1 ≤ 2
      · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by omega : l.length = 1)
        have hpU : p ∈ S.sec.U1 := mem_U1 (S := S.sec) (by rw [sec_eqs]; exact he) hp
          (by rw [sec_ar]; omega)
        have := congrFun (hπ a b) ⟨p, hpU⟩
        simp only [utOf, secM] at this
        simp only [List.length_singleton, Nat.reduceAdd, le_refl, ite_true, List.map_cons,
          List.map_nil]
        exact decide_eq_decide.mp this.symm
      · simp [hl2]

/-- **Lemma `alg:lem:glue`** in the form used for soundness: a countable structure satisfying the
base equations whose profiles all have countable witnesses for their children expands to a model of
all equations, keeping the relations of arity at most two. -/
theorem glue (hS : S.WF) {A : Type} [Countable A] (M : ℕ → List A → Prop)
    (hlow : ∀ e ∈ S.lower, e.Holds S.ar M)
    (hch : ∀ a, ∃ (B : Type) (_ : Countable B) (N : ℕ → List B → Prop), S.sec.Holds N ∧
      ExtHolds S.sec N (some (childExt S (prof S M a)))) :
    ∃ M' : ℕ → List A → Prop, (∀ p (l : List A), l.length ≤ 2 → (M' p l ↔ M p l)) ∧
      ∀ e ∈ S.eqs, e.Holds S.ar M' := by
  obtain ⟨M', hagree, hhigh⟩ := glue_higher hS M hch
  refine ⟨M', hagree, fun e he => ?_⟩
  by_cases hh : 3 ≤ e.height S.ar
  · exact hhigh e (mem_higher.mpr ⟨he, hh⟩)
  · have hl := hlow e (mem_lower.mpr ⟨he, by omega⟩)
    refine (Eqn.holds_congr (hS.1 e he) fun p hp l hlen => ?_).mpr hl
    exact hagree p l (by rw [hlen]; exact ar_le_two_of_low (hS.1 e he) (by omega) hp)

end AlgUpper

end OpenProblems
