import Dissertation.SCL.Game
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod

/-!
# The control graph of an SCL formula

* `Formula.paths`: the subformula occurrences, one path per node, so there are `size φ` of them.
* The control states reachable from a valid one are valid; hence finitely many.
* `numReach φ c`: the number of control states reachable from `c`. It does not increase along
  reachability and strictly decreases when one cannot return.
* **Escape lemma** and its consequence for existentially looping formulas: a universal quantifier
  occurrence lies on no cycle of the control graph (manuscript 011, §1).
* In strong negation normal form, from polarity `+` only atoms are reached at polarity `−`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace SCL

open Formula

variable {τ : Vocab} {V : Type}

namespace Formula

/-- The paths of all subformula occurrences. -/
def paths : Formula τ V → List (List Bool)
  | rel _ _ => [[]]
  | eq _ _ => [[]]
  | claim _ => [[]]
  | neg φ => [] :: φ.paths.map (false :: ·)
  | ex _ φ => [] :: φ.paths.map (false :: ·)
  | all _ φ => [] :: φ.paths.map (false :: ·)
  | label _ φ => [] :: φ.paths.map (false :: ·)
  | conj φ ψ => [] :: (φ.paths.map (false :: ·) ++ ψ.paths.map (true :: ·))
  | disj φ ψ => [] :: (φ.paths.map (false :: ·) ++ ψ.paths.map (true :: ·))

theorem length_paths (φ : Formula τ V) : φ.paths.length = φ.size := by
  induction φ <;> simp [paths, size, *]

theorem mem_paths_iff {φ : Formula τ V} {p : List Bool} : p ∈ φ.paths ↔ (φ.subAt p).isSome := by
  induction φ generalizing p with
  | rel R xs => cases p <;> simp [paths, subAt, child]
  | eq x y => cases p <;> simp [paths, subAt, child]
  | claim L => cases p <;> simp [paths, subAt, child]
  | neg φ ih =>
    rcases p with _ | ⟨b, p⟩
    · simp [paths]
    · cases b <;> simp [paths, subAt, child, ih]
  | ex x φ ih =>
    rcases p with _ | ⟨b, p⟩
    · simp [paths]
    · cases b <;> simp [paths, subAt, child, ih]
  | all x φ ih =>
    rcases p with _ | ⟨b, p⟩
    · simp [paths]
    · cases b <;> simp [paths, subAt, child, ih]
  | label L φ ih =>
    rcases p with _ | ⟨b, p⟩
    · simp [paths]
    · cases b <;> simp [paths, subAt, child, ih]
  | conj φ ψ ih₁ ih₂ =>
    rcases p with _ | ⟨b, p⟩
    · simp [paths]
    · cases b <;> simp [paths, subAt, child, ih₁, ih₂]
  | disj φ ψ ih₁ ih₂ =>
    rcases p with _ | ⟨b, p⟩
    · simp [paths]
    · cases b <;> simp [paths, subAt, child, ih₁, ih₂]

end Formula

/-- A control state whose path addresses a subformula occurrence. -/
def ValidCtrl (φ : Formula τ V) (c : Ctrl) : Prop := (φ.subAt c.1).isSome

theorem validCtrl_iff {φ : Formula τ V} {c : Ctrl} : ValidCtrl φ c ↔ c.1 ∈ φ.paths :=
  mem_paths_iff.symm

/-- The valid control states, as a finset. -/
def validCtrls (φ : Formula τ V) : Finset Ctrl := φ.paths.toFinset ×ˢ Finset.univ

theorem mem_validCtrls {φ : Formula τ V} {c : Ctrl} : c ∈ validCtrls φ ↔ ValidCtrl φ c := by
  simp [validCtrls, validCtrl_iff]

theorem ctrlMove_valid {φ : Formula τ V} {c d : Ctrl} (hc : ValidCtrl φ c) (h : CtrlMove φ c d) :
    ValidCtrl φ d := by
  unfold ValidCtrl at hc ⊢
  unfold CtrlMove at h
  cases hs : φ.subAt c.1 with
  | none => simp [hs] at hc
  | some ψ =>
    simp only [hs] at h
    cases ψ with
    | rel R xs => exact h.elim
    | eq x y => exact h.elim
    | neg χ => subst h; simp [subAt_snoc, hs, child]
    | conj χ₁ χ₂ => obtain ⟨b, rfl⟩ := h; cases b <;> simp [subAt_snoc, hs, child]
    | disj χ₁ χ₂ => obtain ⟨b, rfl⟩ := h; cases b <;> simp [subAt_snoc, hs, child]
    | ex x χ => subst h; simp [subAt_snoc, hs, child]
    | all x χ => subst h; simp [subAt_snoc, hs, child]
    | label L χ => subst h; simp [subAt_snoc, hs, child]
    | claim L =>
      cases hr : ref φ L c.1 with
      | none => simp only [hr] at h; subst h; simp [hs]
      | some q =>
        simp only [hr] at h
        subst h
        obtain ⟨_, _, χ, hq⟩ := ref_spec hr
        simp [hq]

theorem reach_valid {φ : Formula τ V} {c d : Ctrl} (hc : ValidCtrl φ c) (h : Reach φ c d) :
    ValidCtrl φ d := by
  induction h with
  | refl => exact hc
  | tail _ hmv ih => exact ctrlMove_valid ih hmv

/-- The control states reachable from `c`. -/
def reachSet (φ : Formula τ V) (c : Ctrl) : Set Ctrl := {d | Reach φ c d}

theorem reachSet_finite {φ : Formula τ V} {c : Ctrl} (hc : ValidCtrl φ c) :
    (reachSet φ c).Finite :=
  (validCtrls φ).finite_toSet.subset fun d hd => mem_validCtrls.2 (reach_valid hc hd)

/-- The number of control states reachable from `c`. -/
noncomputable def numReach (φ : Formula τ V) (c : Ctrl) : ℕ := (reachSet φ c).ncard

theorem numReach_le {φ : Formula τ V} {c d : Ctrl} (hc : ValidCtrl φ c) (h : Reach φ c d) :
    numReach φ d ≤ numReach φ c :=
  Set.ncard_le_ncard (fun e he => Relation.ReflTransGen.trans h he) (reachSet_finite hc)

theorem numReach_lt {φ : Formula τ V} {c d : Ctrl} (hc : ValidCtrl φ c) (h : Reach φ c d)
    (hback : ¬ Reach φ d c) : numReach φ d < numReach φ c := by
  apply Set.ncard_lt_ncard _ (reachSet_finite hc)
  refine ⟨fun e he => Relation.ReflTransGen.trans h he, fun hsub => hback ?_⟩
  exact hsub (Relation.ReflTransGen.refl : Reach φ c c)

/-! ### The escape lemma -/

/-- If no claim occurrence below `c` refers to a label strictly above `c`, every control state
reachable from `c` lies below `c`. -/
theorem reach_prefix {φ : Formula τ V} {c d : Ctrl} (h : Reach φ c d)
    (hno : ∀ r L q, c.1 <+: r → φ.subAt r = some (claim L) → ref φ L r = some q → c.1 <+: q) :
    c.1 <+: d.1 := by
  induction h with
  | refl => exact List.prefix_refl _
  | @tail e d _ hmv ih =>
    unfold CtrlMove at hmv
    cases hs : φ.subAt e.1 with
    | none => simp only [hs] at hmv; subst hmv; exact ih
    | some ψ =>
      simp only [hs] at hmv
      cases ψ with
      | rel R xs => exact hmv.elim
      | eq x y => exact hmv.elim
      | neg χ => subst hmv; exact ih.trans (List.prefix_append _ _)
      | conj χ₁ χ₂ => obtain ⟨b, rfl⟩ := hmv; exact ih.trans (List.prefix_append _ _)
      | disj χ₁ χ₂ => obtain ⟨b, rfl⟩ := hmv; exact ih.trans (List.prefix_append _ _)
      | ex x χ => subst hmv; exact ih.trans (List.prefix_append _ _)
      | all x χ => subst hmv; exact ih.trans (List.prefix_append _ _)
      | label L χ => subst hmv; exact ih.trans (List.prefix_append _ _)
      | claim L =>
        cases hr : ref φ L e.1 with
        | none => simp only [hr] at hmv; subst hmv; exact ih
        | some q => simp only [hr] at hmv; subst hmv; exact hno e.1 L q ih hs hr

/-- In an existentially looping formula, the control graph cannot return from the body of a
universal quantifier occurrence to the occurrence itself. -/
theorem not_reach_of_all {φ : Formula τ V} (hφ : ExLoop φ) {q : List Bool} {x : V}
    {χ : Formula τ V} (hq : φ.subAt q = some (all x χ)) (pol pol' : Bool) :
    ¬ Reach φ (q ++ [false], pol) (q, pol') := by
  intro h
  have hpre := reach_prefix h ?_
  · have := hpre.length_le
    simp at this
  · intro r L q' hr hc hrf
    by_contra hne
    have hq'r := (ref_spec hrf).1
    rcases List.prefix_or_prefix_of_prefix hr hq'r with h1 | h1
    · exact hne h1
    · rcases List.prefix_concat_iff.1 h1 with h2 | h2
      · exact hne (h2 ▸ List.prefix_refl _)
      · exact hφ r L q' hc hrf q h2 ((List.prefix_append q [false]).trans hr) x χ hq

/-- A universal quantifier occurrence (at polarity `pol`) lies on no cycle. -/
theorem eq_of_reach_of_reach_all {φ : Formula τ V} (hφ : ExLoop φ) {q : List Bool} {x : V}
    {χ : Formula τ V} (hq : φ.subAt q = some (all x χ)) {pol : Bool} {d : Ctrl}
    (h1 : Reach φ (q, pol) d) (h2 : Reach φ d (q, pol)) : d = (q, pol) := by
  rcases Relation.ReflTransGen.cases_head h1 with h | ⟨e, he, hed⟩
  · exact h.symm
  · unfold CtrlMove at he
    simp only [hq] at he
    subst he
    exact absurd (hed.trans h2) (not_reach_of_all hφ hq pol pol)

/-! ### Polarities in strong negation normal form -/

theorem Formula.IsSNNF.child {ψ χ : Formula τ V} (h : ψ.IsSNNF) {b : Bool}
    (hc : ψ.child b = some χ) : χ.IsSNNF := by
  cases ψ with
  | rel R xs => simp [Formula.child] at hc
  | eq x y => simp [Formula.child] at hc
  | claim L => simp [Formula.child] at hc
  | neg θ =>
    cases b <;> simp only [Formula.child, Option.some.injEq, reduceCtorEq] at hc
    subst hc
    cases θ <;> simp_all [IsSNNF]
  | conj θ₁ θ₂ =>
    simp only [IsSNNF] at h
    cases b <;> simp only [Formula.child, Option.some.injEq] at hc <;> subst hc
    · exact h.1
    · exact h.2
  | disj θ₁ θ₂ =>
    simp only [IsSNNF] at h
    cases b <;> simp only [Formula.child, Option.some.injEq] at hc <;> subst hc
    · exact h.1
    · exact h.2
  | ex x θ =>
    cases b <;> simp only [Formula.child, Option.some.injEq, reduceCtorEq] at hc
    subst hc
    exact h
  | all x θ =>
    cases b <;> simp only [Formula.child, Option.some.injEq, reduceCtorEq] at hc
    subst hc
    exact h
  | label L θ =>
    cases b <;> simp only [Formula.child, Option.some.injEq, reduceCtorEq] at hc
    subst hc
    exact h

theorem Formula.IsSNNF.subAt {φ : Formula τ V} (h : φ.IsSNNF) {p : List Bool} {ψ : Formula τ V}
    (hs : φ.subAt p = some ψ) : ψ.IsSNNF := by
  induction p generalizing φ with
  | nil => simp only [subAt_nil, Option.some.injEq] at hs; exact hs ▸ h
  | cons b p ih =>
    simp only [Formula.subAt] at hs
    cases hc : φ.child b with
    | none => simp [hc] at hs
    | some χ =>
      simp only [hc, Option.bind_some] at hs
      exact ih (h.child hc) hs

/-- An atom occurrence. -/
def IsAtomAt (φ : Formula τ V) (p : List Bool) : Prop :=
  (∃ R xs, φ.subAt p = some (rel R xs)) ∨ ∃ x y, φ.subAt p = some (eq x y)

/-- In strong negation normal form, control states reached from polarity `+` have polarity `+`,
except atoms. -/
theorem pol_of_reach {φ : Formula τ V} (hφ : φ.IsSNNF) {p : List Bool} {d : Ctrl}
    (h : Reach φ (p, true) d) : d.2 = true ∨ IsAtomAt φ d.1 := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail e d _ hmv ih =>
    rcases ih with he | he
    · unfold CtrlMove at hmv
      cases hs : φ.subAt e.1 with
      | none => simp only [hs] at hmv; subst hmv; exact Or.inl he
      | some ψ =>
        simp only [hs] at hmv
        cases ψ with
        | rel R xs => exact hmv.elim
        | eq x y => exact hmv.elim
        | neg χ =>
          subst hmv
          right
          have hχ := (hφ.subAt hs)
          cases χ with
          | rel R xs => exact Or.inl ⟨R, xs, by simp [subAt_snoc, hs, Formula.child]⟩
          | eq x y => exact Or.inr ⟨x, y, by simp [subAt_snoc, hs, Formula.child]⟩
          | _ => simp [IsSNNF] at hχ
        | conj χ₁ χ₂ => obtain ⟨b, rfl⟩ := hmv; exact Or.inl he
        | disj χ₁ χ₂ => obtain ⟨b, rfl⟩ := hmv; exact Or.inl he
        | ex x χ => subst hmv; exact Or.inl he
        | all x χ => subst hmv; exact Or.inl he
        | label L χ => subst hmv; exact Or.inl he
        | claim L =>
          cases hr : ref φ L e.1 with
          | none => simp only [hr] at hmv; subst hmv; exact Or.inl he
          | some q => simp only [hr] at hmv; subst hmv; exact Or.inl he
    · exfalso
      unfold CtrlMove at hmv
      rcases he with ⟨R, xs, hs⟩ | ⟨x, y, hs⟩ <;> simp only [hs] at hmv

end SCL

end Dissertation
