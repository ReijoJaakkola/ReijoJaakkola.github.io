import Dissertation.SCL.Basic
import Mathlib.Logic.Relation

/-!
# Basic facts about SCL evaluation games

* The *control graph* of a formula: its subformula occurrences with polarities, with the moves of
  the evaluation game projected away from assignments (claim edges included).
* Moves out of positions that are not quantifiers keep the assignment.
* `holds_congr`: truth depends only on the values of the free variables. In particular a
  sentence is true under one assignment iff under every assignment (the dissertation evaluates
  sentences under the empty assignment).

**Not yet author-audited.**
-/

universe u v

namespace Dissertation

namespace SCL

open Formula

variable {τ : Vocab} {V : Type} {A : Type u}

/-- A control state: the path of a subformula occurrence and a polarity. -/
abbrev Ctrl := List Bool × Bool

/-- The control state of a position. -/
def Pos.ctrl (c : Pos V A) : Ctrl := (c.path, c.pol)

/-- Moves of the evaluation game, forgetting assignments. -/
def CtrlMove (φ : Formula τ V) (c d : Ctrl) : Prop :=
  match φ.subAt c.1 with
  | some (rel _ _) => False
  | some (eq _ _) => False
  | some (neg _) => d = (c.1 ++ [false], !c.2)
  | some (conj _ _) => ∃ b, d = (c.1 ++ [b], c.2)
  | some (disj _ _) => ∃ b, d = (c.1 ++ [b], c.2)
  | some (ex _ _) => d = (c.1 ++ [false], c.2)
  | some (all _ _) => d = (c.1 ++ [false], c.2)
  | some (claim L) =>
    match ref φ L c.1 with
    | some q => d = (q, c.2)
    | none => d = c
  | some (label _ _) => d = (c.1 ++ [false], c.2)
  | none => d = c

/-- Reachability in the control graph. -/
def Reach (φ : Formula τ V) : Ctrl → Ctrl → Prop := Relation.ReflTransGen (CtrlMove φ)

/-- The path of a quantifier occurrence. -/
def IsQuant (φ : Formula τ V) (p : List Bool) : Prop :=
  ∃ x χ, φ.subAt p = some (ex x χ) ∨ φ.subAt p = some (all x χ)

variable [DecidableEq V]

theorem ctrlMove_of_move {φ : Formula τ V} {c d : Pos V A} (h : Move φ c d) :
    CtrlMove φ c.ctrl d.ctrl := by
  unfold Move at h
  simp only [CtrlMove, Pos.ctrl]
  cases hs : φ.subAt c.path with
  | none => simp only [hs] at h; subst h; rfl
  | some ψ =>
    simp only [hs] at h ⊢
    cases ψ with
    | rel R xs => exact h.elim
    | eq x y => exact h.elim
    | neg χ => subst h; rfl
    | conj χ₁ χ₂ => obtain ⟨b, rfl⟩ := h; exact ⟨b, rfl⟩
    | disj χ₁ χ₂ => obtain ⟨b, rfl⟩ := h; exact ⟨b, rfl⟩
    | ex x χ => obtain ⟨a, rfl⟩ := h; rfl
    | all x χ => obtain ⟨a, rfl⟩ := h; rfl
    | claim L =>
      cases hr : ref φ L c.path with
      | none => simp only [hr] at h ⊢; subst h; rfl
      | some q => simp only [hr] at h ⊢; subst h; rfl
    | label L χ => subst h; rfl

/-- Moves out of positions that are not quantifier occurrences keep the assignment. -/
theorem move_asg_eq {φ : Formula τ V} {c d : Pos V A} (h : Move φ c d) (hq : ¬ IsQuant φ c.path) :
    d.asg = c.asg := by
  unfold Move at h
  cases hs : φ.subAt c.path with
  | none => simp only [hs] at h; subst h; rfl
  | some ψ =>
    simp only [hs] at h
    cases ψ with
    | rel R xs => exact h.elim
    | eq x y => exact h.elim
    | neg χ => subst h; rfl
    | conj χ₁ χ₂ => obtain ⟨b, rfl⟩ := h; rfl
    | disj χ₁ χ₂ => obtain ⟨b, rfl⟩ := h; rfl
    | ex x χ => exact absurd ⟨x, χ, Or.inl hs⟩ hq
    | all x χ => exact absurd ⟨x, χ, Or.inr hs⟩ hq
    | claim L =>
      cases hr : ref φ L c.path with
      | none => simp only [hr] at h; subst h; rfl
      | some q => simp only [hr] at h; subst h; rfl
    | label L χ => subst h; rfl

/-- Free moves (out of non-quantifier positions) keep the assignment and follow the control
graph. -/
theorem freeMove_reach {I : τ.Interp A} {φ : Formula τ V} {x y : Pos V A}
    (h : Relation.ReflTransGen ((arena I φ).FreeMove {c | IsQuant φ c.path}) x y) :
    y.asg = x.asg ∧ Reach φ x.ctrl y.ctrl := by
  induction h with
  | refl => exact ⟨rfl, Relation.ReflTransGen.refl⟩
  | tail _ hmv ih =>
    obtain ⟨hS, hmv⟩ := hmv
    exact ⟨(move_asg_eq hmv hS).trans ih.1, ih.2.tail (ctrlMove_of_move hmv)⟩

/-- At a position that is not a quantifier occurrence, the moves are the control moves with the
assignment kept. -/
theorem move_iff_of_not_quant {φ : Formula τ V} {p : List Bool} (hq : ¬ IsQuant φ p) (s : V → A)
    (pol : Bool) (d : Pos V A) :
    Move φ ⟨p, s, pol⟩ d ↔ CtrlMove φ (p, pol) d.ctrl ∧ d.asg = s := by
  constructor
  · intro h
    exact ⟨ctrlMove_of_move h, move_asg_eq h hq⟩
  · rintro ⟨h, hasg⟩
    obtain ⟨dp, da, dpol⟩ := d
    simp only [Pos.ctrl] at h hasg
    subst hasg
    unfold Move
    unfold CtrlMove at h
    cases hs : φ.subAt p with
    | none => simp only [hs] at h ⊢; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | some ψ =>
      simp only [hs] at h ⊢
      cases ψ with
      | rel R xs => exact h.elim
      | eq x y => exact h.elim
      | neg χ => simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
      | conj χ₁ χ₂ =>
        obtain ⟨b, hb⟩ := h
        simp only [Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨b, rfl⟩
      | disj χ₁ χ₂ =>
        obtain ⟨b, hb⟩ := h
        simp only [Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨b, rfl⟩
      | ex x χ => exact absurd ⟨x, χ, Or.inl hs⟩ hq
      | all x χ => exact absurd ⟨x, χ, Or.inr hs⟩ hq
      | claim L =>
        cases hr : ref φ L p with
        | none =>
          simp only [hr] at h ⊢
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
        | some q =>
          simp only [hr] at h ⊢
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
      | label L χ => simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-- The atoms of `φ` have the same truth values in `(I, σ)` and `(I', σ')`. -/
def AtomEquiv {B : Type v} (φ : Formula τ V) (I : τ.Interp A) (σ : V → A) (I' : τ.Interp B)
    (σ' : V → B) : Prop :=
  (∀ p R xs, φ.subAt p = some (rel R xs) → (I R (σ ∘ xs) ↔ I' R (σ' ∘ xs))) ∧
  (∀ p x y, φ.subAt p = some (eq x y) → (σ x = σ y ↔ σ' x = σ' y))

theorem owner_eq_of_atomEquiv {B : Type v} {I : τ.Interp A} {I' : τ.Interp B} {φ : Formula τ V}
    {σ : V → A} {σ' : V → B} (hat : AtomEquiv φ I σ I' σ') (p : List Bool) (pol : Bool) :
    owner I φ ⟨p, σ, pol⟩ = owner I' φ ⟨p, σ', pol⟩ := by
  unfold owner
  cases hs : φ.subAt p with
  | none => rfl
  | some ψ =>
    cases ψ with
    | rel R xs =>
      dsimp only
      have := hat.1 p R xs hs
      by_cases h1 : I R (σ ∘ xs) <;> by_cases h2 : pol = true <;> simp_all
    | eq x y =>
      dsimp only
      have := hat.2 p x y hs
      by_cases h1 : σ x = σ y <;> by_cases h2 : pol = true <;> simp_all
    | _ => rfl

/-- **Local transfer.** Suppose `(p, σ, pol)` is in the Verifier's attractor to `T` that stops at
quantifier occurrences. If `(I', σ')` agrees with `(I, σ)` on the atoms of `φ`, and every target
reached (with assignment `σ`, reachable from `(p, pol)`) is winning in `I'` with assignment `σ'`,
then `(p, σ', pol)` is winning in `I'`. This formalizes "follow the same choices until the next
quantifier". -/
theorem local_transfer {B : Type v} {I : τ.Interp A} {I' : τ.Interp B} {φ : Formula τ V}
    {σ : V → A} {σ' : V → B} (hat : AtomEquiv φ I σ I' σ') {T : Set (Pos V A)} {p : List Bool}
    {pol : Bool}
    (hx : (⟨p, σ, pol⟩ : Pos V A) ∈ (arena I φ).attrUntil .ver {c | IsQuant φ c.path} T)
    (hT : ∀ y ∈ T, y.asg = σ → Reach φ (p, pol) y.ctrl →
      (⟨y.path, σ', y.pol⟩ : Pos V B) ∈ (arena I' φ).attr .ver) :
    (⟨p, σ', pol⟩ : Pos V B) ∈ (arena I' φ).attr .ver := by
  have hx' := (arena I φ).attrUntil_restrict_reach .ver hx
  let Z : Pos V A → Pos V B → Prop := fun y y' =>
    y.path = y'.path ∧ y.pol = y'.pol ∧ y.asg = σ ∧ y'.asg = σ'
  refine Arena.attrUntil_transfer (G := arena I φ) (H := arena I' φ) (Z := Z) ?_ ?_ ?_ ?_
    ⟨p, σ, pol⟩ ⟨p, σ', pol⟩ ⟨rfl, rfl, rfl, rfl⟩ hx'
  · rintro ⟨yp, ya, ypol⟩ ⟨yp', ya', ypol'⟩ ⟨h1, h2, h3, h4⟩ _
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact owner_eq_of_atomEquiv hat yp ypol
  · rintro ⟨yp, ya, ypol⟩ ⟨yp', ya', ypol'⟩ ⟨h1, h2, h3, h4⟩ hS x' hmv
    simp only at h1 h2 h3 h4
    subst h1 h2
    have hq : ¬ IsQuant φ yp := hS
    change Move φ ⟨yp, ya, ypol⟩ x' at hmv
    rw [h3] at hmv
    obtain ⟨hc, ha⟩ := (move_iff_of_not_quant hq σ ypol x').1 hmv
    refine ⟨⟨x'.path, σ', x'.pol⟩, ?_, rfl, rfl, ha, rfl⟩
    change Move φ ⟨yp, ya', ypol⟩ _
    rw [h4]
    exact (move_iff_of_not_quant hq σ' ypol _).2 ⟨hc, rfl⟩
  · rintro ⟨yp, ya, ypol⟩ ⟨yp', ya', ypol'⟩ ⟨h1, h2, h3, h4⟩ hS y' hmv
    simp only at h1 h2 h3 h4
    subst h1 h2
    have hq : ¬ IsQuant φ yp := hS
    change Move φ ⟨yp, ya', ypol⟩ y' at hmv
    rw [h4] at hmv
    obtain ⟨hc, ha⟩ := (move_iff_of_not_quant hq σ' ypol y').1 hmv
    refine ⟨⟨y'.path, σ, y'.pol⟩, ?_, rfl, rfl, rfl, ha⟩
    change Move φ ⟨yp, ya, ypol⟩ _
    rw [h3]
    exact (move_iff_of_not_quant hq σ ypol _).2 ⟨hc, rfl⟩
  · rintro y ⟨yp', ya', ypol'⟩ ⟨h1, h2, h3, h4⟩ ⟨hyT, hyr⟩
    simp only at h1 h2 h4
    subst h1 h2 h4
    obtain ⟨_, hreach⟩ := freeMove_reach hyr
    exact hT y hyT h3 hreach

/-! ### Truth depends only on free variables -/

/-- Variables bound by a quantifier occurrence at a strict prefix of `p`. -/
def boundAlong (φ : Formula τ V) (p : List Bool) : Set V :=
  {x | ∃ r, r <+: p ∧ r ≠ p ∧ ∃ χ, φ.subAt r = some (ex x χ) ∨ φ.subAt r = some (all x χ)}

theorem boundAlong_mono {φ : Formula τ V} {p q : List Bool} (h : q <+: p) :
    boundAlong φ q ⊆ boundAlong φ p := by
  rintro x ⟨r, hr, hne, hq⟩
  refine ⟨r, hr.trans h, ?_, hq⟩
  rintro rfl
  exact hne (hr.eq_of_length (le_antisymm hr.length_le h.length_le))

theorem boundAlong_snoc_of_not_quant {φ : Formula τ V} {p : List Bool} (b : Bool) :
    boundAlong φ (p ++ [b]) ⊆ boundAlong φ p ∪
      {x | ∃ χ, φ.subAt p = some (ex x χ) ∨ φ.subAt p = some (all x χ)} := by
  rintro x ⟨r, hr, hne, hq⟩
  rcases List.prefix_concat_iff.1 hr with rfl | hr'
  · exact absurd rfl hne
  · by_cases hrp : r = p
    · subst hrp
      exact Or.inr hq
    · exact Or.inl ⟨r, hr', hrp, hq⟩

theorem subset_boundAlong_snoc {φ : Formula τ V} {p : List Bool} (b : Bool) :
    boundAlong φ p ∪ {x | ∃ χ, φ.subAt p = some (ex x χ) ∨ φ.subAt p = some (all x χ)} ⊆
      boundAlong φ (p ++ [b]) := by
  rintro x (hx | hx)
  · exact boundAlong_mono (List.prefix_append p [b]) hx
  · refine ⟨p, List.prefix_append p [b], ?_, hx⟩
    intro h
    have := congrArg List.length h
    simp at this

theorem freeVars_child {ψ χ : Formula τ V} {b : Bool} (h : ψ.child b = some χ) :
    χ.freeVars ⊆ ψ.freeVars ∪ {x | ∃ θ, ψ = ex x θ ∨ ψ = all x θ} := by
  intro x hx
  cases ψ <;> cases b <;> simp only [child, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp_all [freeVars]

theorem freeVars_subAt {φ : Formula τ V} {p : List Bool} {ψ : Formula τ V}
    (h : φ.subAt p = some ψ) : ψ.freeVars ⊆ boundAlong φ p ∪ φ.freeVars := by
  induction p using List.reverseRecOn generalizing ψ with
  | nil =>
    simp only [subAt_nil, Option.some.injEq] at h
    subst h
    exact Set.subset_union_right
  | append_singleton p b ih =>
    rw [subAt_snoc] at h
    cases hp : φ.subAt p with
    | none => simp [hp] at h
    | some θ =>
      simp only [hp, Option.bind_some] at h
      intro x hx
      rcases freeVars_child h hx with hx | ⟨θ', hθ⟩
      · rcases ih hp hx with hx | hx
        · exact Or.inl (boundAlong_mono (List.prefix_append p [b]) hx)
        · exact Or.inr hx
      · refine Or.inl (subset_boundAlong_snoc b (Or.inr ⟨θ', ?_⟩))
        rcases hθ with rfl | rfl
        · exact Or.inl hp
        · exact Or.inr hp

/-- Agreement on the variables that can still be read: the variables bound along the path and the
free variables of the formula. -/
def Agree (φ : Formula τ V) (c d : Pos V A) : Prop :=
  c.path = d.path ∧ c.pol = d.pol ∧ ∀ x ∈ boundAlong φ c.path ∪ φ.freeVars, c.asg x = d.asg x

theorem agree_symm {φ : Formula τ V} {c d : Pos V A} (h : Agree φ c d) : Agree φ d c :=
  ⟨h.1.symm, h.2.1.symm, fun x hx => (h.2.2 x (h.1 ▸ hx)).symm⟩

theorem agree_owner {I : τ.Interp A} {φ : Formula τ V} {c d : Pos V A} (h : Agree φ c d) :
    owner I φ c = owner I φ d := by
  obtain ⟨hp, hpol, hag⟩ := h
  unfold owner
  rw [← hp, ← hpol]
  cases hs : φ.subAt c.path with
  | none => rfl
  | some ψ =>
    have hfv := freeVars_subAt hs
    cases ψ with
    | rel R xs =>
      have : c.asg ∘ xs = d.asg ∘ xs := by
        funext k
        exact hag _ (hfv ⟨k, rfl⟩)
      dsimp only
      rw [this]
    | eq x y =>
      have hx : c.asg x = d.asg x := hag _ (hfv (by simp [freeVars]))
      have hy : c.asg y = d.asg y := hag _ (hfv (by simp [freeVars]))
      dsimp only
      rw [hx, hy]
    | _ => rfl

theorem agree_forth {φ : Formula τ V} {c d c' : Pos V A} (h : Agree φ c d)
    (hmv : Move φ c c') : ∃ d', Move φ d d' ∧ Agree φ c' d' := by
  obtain ⟨hp, hpol, hag⟩ := h
  unfold Move at hmv ⊢
  rw [← hp]
  cases hs : φ.subAt c.path with
  | none =>
    simp only [hs] at hmv ⊢
    subst hmv
    exact ⟨d, rfl, hp, hpol, hag⟩
  | some ψ =>
    simp only [hs] at hmv ⊢
    cases ψ with
    | rel R xs => exact hmv.elim
    | eq x y => exact hmv.elim
    | neg χ =>
      subst hmv
      refine ⟨⟨c.path ++ [false], d.asg, !d.pol⟩, rfl, rfl, by simp [hpol], ?_⟩
      intro x hx
      refine hag x ?_
      rcases hx with hx | hx
      · rcases boundAlong_snoc_of_not_quant false hx with hx | ⟨θ, hθ⟩
        · exact Or.inl hx
        · simp [hs] at hθ
      · exact Or.inr hx
    | conj χ₁ χ₂ =>
      obtain ⟨b, rfl⟩ := hmv
      refine ⟨⟨c.path ++ [b], d.asg, d.pol⟩, ⟨b, rfl⟩, rfl, hpol, ?_⟩
      intro x hx
      refine hag x ?_
      rcases hx with hx | hx
      · rcases boundAlong_snoc_of_not_quant b hx with hx | ⟨θ, hθ⟩
        · exact Or.inl hx
        · simp [hs] at hθ
      · exact Or.inr hx
    | disj χ₁ χ₂ =>
      obtain ⟨b, rfl⟩ := hmv
      refine ⟨⟨c.path ++ [b], d.asg, d.pol⟩, ⟨b, rfl⟩, rfl, hpol, ?_⟩
      intro x hx
      refine hag x ?_
      rcases hx with hx | hx
      · rcases boundAlong_snoc_of_not_quant b hx with hx | ⟨θ, hθ⟩
        · exact Or.inl hx
        · simp [hs] at hθ
      · exact Or.inr hx
    | ex y χ =>
      obtain ⟨a, rfl⟩ := hmv
      refine ⟨⟨c.path ++ [false], Function.update d.asg y a, d.pol⟩, ⟨a, rfl⟩, rfl, hpol, ?_⟩
      intro x hx
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [Function.update_of_ne hxy]
        refine hag x ?_
        rcases hx with hx | hx
        · rcases boundAlong_snoc_of_not_quant false hx with hx | ⟨θ, hθ⟩
          · exact Or.inl hx
          · simp [hs] at hθ
            exact absurd hθ.1.symm hxy
        · exact Or.inr hx
    | all y χ =>
      obtain ⟨a, rfl⟩ := hmv
      refine ⟨⟨c.path ++ [false], Function.update d.asg y a, d.pol⟩, ⟨a, rfl⟩, rfl, hpol, ?_⟩
      intro x hx
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [Function.update_of_ne hxy]
        refine hag x ?_
        rcases hx with hx | hx
        · rcases boundAlong_snoc_of_not_quant false hx with hx | ⟨θ, hθ⟩
          · exact Or.inl hx
          · simp [hs] at hθ
            exact absurd hθ.1.symm hxy
        · exact Or.inr hx
    | claim L =>
      cases hr : ref φ L c.path with
      | none =>
        simp only [hr] at hmv ⊢
        subst hmv
        exact ⟨d, rfl, hp, hpol, hag⟩
      | some q =>
        simp only [hr] at hmv ⊢
        subst hmv
        refine ⟨⟨q, d.asg, d.pol⟩, rfl, rfl, hpol, ?_⟩
        intro x hx
        refine hag x ?_
        rcases hx with hx | hx
        · exact Or.inl (boundAlong_mono (ref_spec hr).1 hx)
        · exact Or.inr hx
    | label L χ =>
      subst hmv
      refine ⟨⟨c.path ++ [false], d.asg, d.pol⟩, rfl, rfl, hpol, ?_⟩
      intro x hx
      refine hag x ?_
      rcases hx with hx | hx
      · rcases boundAlong_snoc_of_not_quant false hx with hx | ⟨θ, hθ⟩
        · exact Or.inl hx
        · simp [hs] at hθ
      · exact Or.inr hx

/-- **Truth depends only on the free variables.** -/
theorem holds_congr {I : τ.Interp A} {φ : Formula τ V} {s s' : V → A}
    (h : ∀ x ∈ φ.freeVars, s x = s' x) : Holds I φ s ↔ Holds I φ s' := by
  have key : ∀ s s' : V → A, (∀ x ∈ φ.freeVars, s x = s' x) → Holds I φ s → Holds I φ s' := by
    intro s s' h hs
    rw [holds_iff_mem_attr] at hs ⊢
    refine Arena.attr_transfer (G := arena I φ) (H := arena I φ) (Z := Agree φ)
      (fun c d hZ => agree_owner hZ) (fun c d hZ c' hmv => agree_forth hZ hmv)
      (fun c d hZ d' hmv => ?_) ⟨[], s, true⟩ ⟨[], s', true⟩ ⟨rfl, rfl, ?_⟩ hs
    · obtain ⟨c', hmv', hZ'⟩ := agree_forth (agree_symm hZ) hmv
      exact ⟨c', hmv', agree_symm hZ'⟩
    · intro x hx
      rcases hx with ⟨r, hr, hne, _⟩ | hx
      · exact absurd (List.prefix_nil.1 hr) hne
      · exact h x hx
  exact ⟨key s s' h, key s' s fun x hx => (h x hx).symm⟩

/-- A sentence is true under one assignment iff it is true under every assignment. -/
theorem holds_sentence {I : τ.Interp A} {φ : Formula τ V} (hφ : φ.IsSentence) (s s' : V → A) :
    Holds I φ s ↔ Holds I φ s' :=
  holds_congr fun x hx => by rw [IsSentence] at hφ; rw [hφ] at hx; exact hx.elim

end SCL

end Dissertation
