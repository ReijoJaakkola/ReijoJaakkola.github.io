import Dissertation.SCL.Complement.Compose
import Dissertation.SCL.Determined.Main

/-!
# Manuscript 010, complementing verifiability: race formulas

The complement of an SCL sentence `φ` is built from *race formulas*. `raceF φ c₁ c₂ t β₁ β₂`
plays the race (`Games/Race.lean`) of the evaluation game of `φ` against itself, from the position
at control state `c₁` whose assignment is read through the variables `β₁` (component `false`) and
the position at `c₂` read through `β₂` (component `true`), component `t` scheduled first. It is the
race sentence of manuscript 010 (`Construction.lean`) with `ψ := φ`, except that the registers are
not arbitrary: a copy guard forces the Verifier to load them from `β₁` and `β₂`.

* `AtomAgree`, `stage_atomAgree`: positions at the same control state whose assignments agree on
  the variables of atoms lie in the same attractor stages.
* `raceF_ver`, `raceF_fal`: a race won by a player gives that player the race formula (`lift`).
* `holds_raceF_of_stage`, `falsifierWins_raceF_of_stage`: the same in terms of stages, through
  the quantitative race lemma `race_wins_stage`. Verifier wins if the first position enters the
  attractor no later (`t = false`) or strictly earlier (`t = true`) than the second.

**Not yet author-audited** (`AtomAgree`, `copyGuard`, `raceF`).
-/

universe u

namespace Dissertation

namespace SCL

namespace Complement

open Formula Determined

variable {τ : Vocab}

/-! ### Agreement on the variables of atoms -/

section Agree

variable {A : Type u} (I : τ.Interp A)

/-- Same control state, and the assignments agree on the variables occurring in atoms. -/
def AtomAgree (φ : Formula τ ℕ) (x y : Pos ℕ A) : Prop :=
  x.path = y.path ∧ x.pol = y.pol ∧ ∀ v ∈ atomVars φ, x.asg v = y.asg v

theorem AtomAgree.symm {φ : Formula τ ℕ} {x y : Pos ℕ A} (h : AtomAgree φ x y) :
    AtomAgree φ y x :=
  ⟨h.1.symm, h.2.1.symm, fun v hv => (h.2.2 v hv).symm⟩

theorem AtomAgree.refl (φ : Formula τ ℕ) (x : Pos ℕ A) : AtomAgree φ x x :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem owner_atomAgree {φ : Formula τ ℕ} {x y : Pos ℕ A} (h : AtomAgree φ x y) :
    owner I φ x = owner I φ y := by
  obtain ⟨xp, xs, xpol⟩ := x
  obtain ⟨yp, ys, ypol⟩ := y
  obtain ⟨hp, hpol, hag⟩ := h
  simp only at hp hpol hag
  subst hp hpol
  unfold owner
  dsimp only
  cases hs : φ.subAt xp with
  | none => rfl
  | some ν =>
    cases ν with
    | rel R zs =>
      have hz : xs ∘ zs = ys ∘ zs := funext fun i =>
        hag _ (atomVars_subAt hs _ (by simp [atomVars, List.mem_ofFn]))
      dsimp only
      rw [hz]
    | eq a b =>
      have ha := hag a (atomVars_subAt hs _ (by simp [atomVars]))
      have hb := hag b (atomVars_subAt hs _ (by simp [atomVars]))
      dsimp only
      by_cases hc : (xs a = xs b ↔ xpol = true)
      · have hc' : (ys a = ys b ↔ xpol = true) := by rwa [← ha, ← hb]
        rw [ite_eq_left hc, ite_eq_left hc']
      · have hc' : ¬ (ys a = ys b ↔ xpol = true) := by rwa [← ha, ← hb]
        rw [ite_eq_right hc, ite_eq_right hc']
    | neg _ => rfl
    | conj _ _ => rfl
    | disj _ _ => rfl
    | ex _ _ => rfl
    | all _ _ => rfl
    | claim _ => rfl
    | label _ _ => rfl

theorem move_atomAgree {φ : Formula τ ℕ} {x y x' : Pos ℕ A} (h : AtomAgree φ x y)
    (hm : Move φ x x') : ∃ y', Move φ y y' ∧ AtomAgree φ x' y' := by
  obtain ⟨xp, xs, xpol⟩ := x
  obtain ⟨yp, ys, ypol⟩ := y
  obtain ⟨hp, hpol, hag⟩ := h
  simp only at hp hpol hag
  subst hp hpol
  cases hs : φ.subAt xp with
  | none =>
    simp only [Move, hs] at hm
    subst hm
    exact ⟨⟨xp, ys, xpol⟩, by simp [Move, hs], rfl, rfl, hag⟩
  | some ν =>
    cases ν with
    | rel R zs => simp [Move, hs] at hm
    | eq a b => simp [Move, hs] at hm
    | neg χ =>
      simp only [Move, hs] at hm
      subst hm
      exact ⟨⟨xp ++ [false], ys, !xpol⟩, by simp [Move, hs], rfl, rfl, hag⟩
    | conj χ₁ χ₂ =>
      simp only [Move, hs] at hm
      obtain ⟨b, rfl⟩ := hm
      exact ⟨⟨xp ++ [b], ys, xpol⟩, by simp [Move, hs], rfl, rfl, hag⟩
    | disj χ₁ χ₂ =>
      simp only [Move, hs] at hm
      obtain ⟨b, rfl⟩ := hm
      exact ⟨⟨xp ++ [b], ys, xpol⟩, by simp [Move, hs], rfl, rfl, hag⟩
    | ex v χ =>
      simp only [Move, hs] at hm
      obtain ⟨a, rfl⟩ := hm
      refine ⟨⟨xp ++ [false], Function.update ys v a, xpol⟩, by simp [Move, hs], rfl, rfl,
        fun w hw => ?_⟩
      by_cases hwv : w = v
      · subst hwv; simp
      · simp only [Function.update_of_ne hwv]
        exact hag w hw
    | all v χ =>
      simp only [Move, hs] at hm
      obtain ⟨a, rfl⟩ := hm
      refine ⟨⟨xp ++ [false], Function.update ys v a, xpol⟩, by simp [Move, hs], rfl, rfl,
        fun w hw => ?_⟩
      by_cases hwv : w = v
      · subst hwv; simp
      · simp only [Function.update_of_ne hwv]
        exact hag w hw
    | claim L =>
      cases hr : ref φ L xp with
      | none =>
        simp only [Move, hs, hr] at hm
        subst hm
        exact ⟨⟨xp, ys, xpol⟩, by simp [Move, hs, hr], rfl, rfl, hag⟩
      | some q =>
        simp only [Move, hs, hr] at hm
        subst hm
        exact ⟨⟨q, ys, xpol⟩, by simp [Move, hs, hr], rfl, rfl, hag⟩
    | label L χ =>
      simp only [Move, hs] at hm
      subst hm
      exact ⟨⟨xp ++ [false], ys, xpol⟩, by simp [Move, hs], rfl, rfl, hag⟩

/-- **Stages are invariant under agreement on the variables of atoms.** -/
theorem stage_atomAgree {φ : Formula τ ℕ} {x y : Pos ℕ A} (h : AtomAgree φ x y) (i : Player)
    (a : Ordinal.{u}) : x ∈ (arena I φ).stage i a ↔ y ∈ (arena I φ).stage i a := by
  have hT : ∀ (a : Ordinal.{u}) (x y : Pos ℕ A), AtomAgree φ x y →
      x ∈ (arena I φ).stage i a → y ∈ (arena I φ).stage i a :=
    Arena.stage_transfer (G := arena I φ) (H := arena I φ) (Z := AtomAgree φ)
      (fun _ _ h => owner_atomAgree I h)
      (fun _ _ h _ hm => move_atomAgree h hm)
      (fun _ _ h _ hm => (move_atomAgree h.symm hm).imp fun _ hx' => ⟨hx'.1, hx'.2.symm⟩)
  exact ⟨hT a x y h, hT a y x h.symm⟩

theorem cpre_stage_atomAgree {φ : Formula τ ℕ} {x y : Pos ℕ A} (h : AtomAgree φ x y)
    (i : Player) (a : Ordinal.{u}) :
    x ∈ (arena I φ).cpre i ((arena I φ).stage i a) ↔
      y ∈ (arena I φ).cpre i ((arena I φ).stage i a) := by
  rw [← (arena I φ).stage_succ]
  exact stage_atomAgree I h i _

theorem attr_atomAgree {φ : Formula τ ℕ} {x y : Pos ℕ A} (h : AtomAgree φ x y) (i : Player) :
    x ∈ (arena I φ).attr i ↔ y ∈ (arena I φ).attr i := by
  have hT : ∀ (x y : Pos ℕ A), AtomAgree φ x y → x ∈ (arena I φ).attr i → y ∈ (arena I φ).attr i :=
    Arena.attr_transfer (G := arena I φ) (H := arena I φ) (Z := AtomAgree φ)
      (fun _ _ h => owner_atomAgree I h)
      (fun _ _ h _ hm => move_atomAgree h hm)
      (fun _ _ h _ hm => (move_atomAgree h.symm hm).imp fun _ hx' => ⟨hx'.1, hx'.2.symm⟩)
  exact ⟨hT x y h, hT y x h.symm⟩

end Agree

/-! ### Claims of the dispatch -/

section Bound

theorem claimsBound_setBits {bt : ℕ → ℕ} {z o k : ℕ} {χ : Formula τ ℕ} {Ls : List ℕ}
    (h : χ.ClaimsBound Ls) : ∀ js : List ℕ, (setBits bt z o k js χ).ClaimsBound Ls
  | [] => h
  | _ :: js => ⟨trivial, claimsBound_setBits h js⟩

theorem claimsBound_binop {o : Player} {a b : Formula τ ℕ} {Ls : List ℕ} (ha : a.ClaimsBound Ls)
    (hb : b.ClaimsBound Ls) : (binop o a b).ClaimsBound Ls := by
  cases o <;> exact ⟨ha, hb⟩

theorem claimsBound_quant {o : Player} {x : ℕ} {a : Formula τ ℕ} {Ls : List ℕ}
    (ha : a.ClaimsBound Ls) : (quant o x a).ClaimsBound Ls := by
  cases o <;> exact ha

theorem claimsBound_stepF {χ : Formula τ ℕ} {rg : ℕ → ℕ} {flip : Bool} {Win : Formula τ ℕ}
    {J : Option Ctrl → Formula τ ℕ} {Ls : List ℕ} (hW : Win.ClaimsBound Ls)
    (hJ : ∀ c, (J c).ClaimsBound Ls) (p : List Bool) (pol : Bool) :
    (stepF χ rg flip Win J p pol).ClaimsBound Ls := by
  have hif : ∀ (b : Bool) (a c : Formula τ ℕ), a.ClaimsBound Ls → c.ClaimsBound Ls →
      (if b then a else c).ClaimsBound Ls := by
    intro b a c ha hc; cases b <;> simpa
  unfold stepF
  split
  · exact ⟨⟨trivial, hif _ _ _ hW (hJ _)⟩, ⟨trivial, hif _ _ _ (hJ _) hW⟩⟩
  · exact ⟨⟨trivial, hif _ _ _ hW (hJ _)⟩, ⟨trivial, hif _ _ _ (hJ _) hW⟩⟩
  · exact hJ _
  · exact claimsBound_binop (hJ _) (hJ _)
  · exact claimsBound_binop (hJ _) (hJ _)
  · exact claimsBound_quant (hJ _)
  · exact claimsBound_quant (hJ _)
  · exact hJ _
  · exact hJ _
  · exact hJ _

theorem claimsBound_F (φ ψ : Formula τ ℕ) (q : JCtrl) : (F φ ψ q).ClaimsBound [0] := by
  have hjump : ∀ q', (jump φ ψ q').ClaimsBound [0] := fun _ =>
    claimsBound_setBits (List.mem_singleton_self 0) _
  unfold F
  split
  · exact hjump _
  · exact claimsBound_stepF (claimsBound_of_claimFree (win_claimFree _) _) (fun _ => hjump _) _ _

theorem claimsBound_disjList {ff : Formula τ ℕ} {Ls : List ℕ} (hff : ff.ClaimsBound Ls) :
    ∀ ds : List (Formula τ ℕ), (∀ d ∈ ds, d.ClaimsBound Ls) → (disjList ff ds).ClaimsBound Ls
  | [], _ => hff
  | d :: ds, h => ⟨h d List.mem_cons_self,
      claimsBound_disjList hff ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

/-- Every claim of the dispatch is `C₀`. -/
theorem claimsBound_D (φ ψ : Formula τ ℕ) : (D φ ψ).ClaimsBound [0] := by
  refine claimsBound_disjList (ff := neg (eq zr zr)) trivial _ fun d hd => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd
  rw [getElem_disjuncts]
  exact ⟨trivial, claimsBound_F φ ψ _⟩

end Bound

/-! ### The race formula -/

section Formula

variable (φ : Formula τ ℕ)

/-- **The copy guard**: on the variables of atoms of `φ`, the registers of component `false`
hold the variables `β₁` and those of component `true` the variables `β₂`. -/
def copyGuard (β₁ β₂ : ℕ → ℕ) : Formula τ ℕ :=
  conjList (eq zr zr) ((atomVars φ).map (fun v => eq (reg (nK φ φ) false v) (β₁ v)) ++
    (atomVars φ).map (fun v => eq (reg (nK φ φ) true v) (β₂ v)))

/-- The joint control state of two active components at `c₁` and `c₂`, component `t` scheduled. -/
def jc (c₁ c₂ : Ctrl) (t : Bool) : JCtrl := (fun k => some (cond k c₂ c₁), t)

/-- **The race formula** `∃z ∃o ∃(registers) ((z ≠ o ∧ copy guard) ∧ setBits (L₀ D))`, with
`ψ := φ`: the race of the evaluation game of `φ` against itself, from the joint control state
`jc c₁ c₂ t`, with the registers loaded from `β₁` and `β₂`. -/
def raceF (c₁ c₂ : Ctrl) (t : Bool) (β₁ β₂ : ℕ → ℕ) : Formula τ ℕ :=
  exList (zr :: orr :: regList φ φ)
    (conj (conj (neg (eq zr orr)) (copyGuard φ β₁ β₂))
      (setBits bit zr orr ((ctrlList φ φ).idxOf (jc c₁ c₂ t)) (List.range (nK φ φ))
        (label 0 (D φ φ))))

/-- The path of the body of `raceF`. -/
def pB : List Bool := List.replicate (zr :: orr :: regList φ φ).length false

/-- The path of the label `0` in `raceF`. -/
def pR : List Bool := pB φ ++ [true] ++ sbPath (nK φ φ)

variable {φ} {c₁ c₂ : Ctrl} {t : Bool} {β₁ β₂ : ℕ → ℕ}

theorem raceF_subAt_pB :
    (raceF φ c₁ c₂ t β₁ β₂).subAt (pB φ) = some (conj (conj (neg (eq zr orr)) (copyGuard φ β₁ β₂))
      (setBits bit zr orr ((ctrlList φ φ).idxOf (jc c₁ c₂ t)) (List.range (nK φ φ))
        (label 0 (D φ φ)))) := by
  have h := subAt_exList (θ := raceF φ c₁ c₂ t β₁ β₂) (zr :: orr :: regList φ φ) [] rfl
  simpa [pB] using h

theorem raceF_subAt_guard :
    (raceF φ c₁ c₂ t β₁ β₂).subAt (pB φ ++ [false]) =
      some (conj (neg (eq zr orr)) (copyGuard φ β₁ β₂)) :=
  subAt_child raceF_subAt_pB rfl

theorem raceF_subAt_sb :
    (raceF φ c₁ c₂ t β₁ β₂).subAt (pB φ ++ [true]) =
      some (setBits bit zr orr ((ctrlList φ φ).idxOf (jc c₁ c₂ t)) (List.range (nK φ φ))
        (label 0 (D φ φ))) :=
  subAt_child raceF_subAt_pB rfl

theorem raceF_subAt_pR : (raceF φ c₁ c₂ t β₁ β₂).subAt (pR φ) = some (label 0 (D φ φ)) := by
  have h := subAt_setBits (List.range (nK φ φ)) _ (raceF_subAt_sb (φ := φ) (c₁ := c₁) (c₂ := c₂)
    (t := t) (β₁ := β₁) (β₂ := β₂))
  simpa [pR] using h

theorem copyGuard_claimFree (β₁ β₂ : ℕ → ℕ) : (copyGuard φ β₁ β₂).ClaimFree :=
  claimFree_conjList (tt := eq zr zr) trivial _ fun d hd => by
    simp only [List.mem_append, List.mem_map] at hd
    rcases hd with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ <;> trivial

theorem sat_copyGuard {A : Type u} (I : τ.Interp A) (β₁ β₂ : ℕ → ℕ) (S : ℕ → A) :
    (copyGuard φ β₁ β₂).Sat I S ↔ (∀ v ∈ atomVars φ, S (reg (nK φ φ) false v) = S (β₁ v)) ∧
      (∀ v ∈ atomVars φ, S (reg (nK φ φ) true v) = S (β₂ v)) := by
  rw [copyGuard, sat_conjList]
  simp only [Formula.Sat, true_and, List.mem_append, List.mem_map]
  constructor
  · intro h
    exact ⟨fun v hv => h _ (Or.inl ⟨v, hv, rfl⟩), fun v hv => h _ (Or.inr ⟨v, hv, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ d (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact h1 v hv
    · exact h2 v hv

/-- `raceF` is label-closed: its claims refer to its own label. -/
theorem labelClosed_raceF : (raceF φ c₁ c₂ t β₁ β₂).LabelClosed := by
  refine labelClosed_exList (labelClosed_conj
    (labelClosed_of_claimFree (φ := conj (neg (eq zr orr)) (copyGuard φ β₁ β₂))
      ⟨trivial, copyGuard_claimFree β₁ β₂⟩) ?_) _
  exact claimsBound_setBits (Ls := []) (labelClosed_label (claimsBound_D φ φ)) _

/-- Fill the registers of the race formula. -/
theorem exists_fill {A : Type u} (β₁ β₂ : ℕ → ℕ) (S : ℕ → A) (a b : A) :
    ∃ E : ℕ → A, E zr = a ∧ E orr = b ∧
      (∀ v ∈ atomVars φ, E (reg (nK φ φ) false v) = S (β₁ v)) ∧
      (∀ v ∈ atomVars φ, E (reg (nK φ φ) true v) = S (β₂ v)) ∧
      (∀ y, y ∉ zr :: orr :: regList φ φ → E y = S y) := by
  classical
  refine ⟨fun y => if y = zr then a else if y = orr then b else
    if h : ∃ v ∈ atomVars φ, reg (nK φ φ) false v = y then S (β₁ h.choose) else
    if h' : ∃ v ∈ atomVars φ, reg (nK φ φ) true v = y then S (β₂ h'.choose) else S y,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [zr, orr]
  · intro v hv
    have h : ∃ w ∈ atomVars φ, reg (nK φ φ) false w = reg (nK φ φ) false v := ⟨v, hv, rfl⟩
    simp only [ite_eq_right (reg_ne_zr _ _ _), ite_eq_right (reg_ne_orr _ _ _), dite_eq_left h]
    rw [reg_injective _ false h.choose_spec.2]
  · intro v hv
    have h0 : ¬ ∃ w ∈ atomVars φ, reg (nK φ φ) false w = reg (nK φ φ) true v :=
      fun ⟨w, _, hw⟩ => reg_ne_reg _ (by decide) w v hw
    have h : ∃ w ∈ atomVars φ, reg (nK φ φ) true w = reg (nK φ φ) true v := ⟨v, hv, rfl⟩
    simp only [ite_eq_right (reg_ne_zr _ _ _), ite_eq_right (reg_ne_orr _ _ _), dite_eq_right h0,
      dite_eq_left h]
    rw [reg_injective _ true h.choose_spec.2]
  · intro y hy
    simp only [List.mem_cons, not_or] at hy
    obtain ⟨hz, ho, hr⟩ := hy
    have h1 : ¬ ∃ v ∈ atomVars φ, reg (nK φ φ) false v = y := by
      rintro ⟨v, hv, rfl⟩
      exact hr (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨v, hv, rfl⟩)))
    have h2 : ¬ ∃ v ∈ atomVars φ, reg (nK φ φ) true v = y := by
      rintro ⟨v, hv, rfl⟩
      exact hr (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨v, hv, rfl⟩)))
    simp only [ite_eq_right hz, ite_eq_right ho, dite_eq_right h1, dite_eq_right h2]

/-- The race position held by the registers of `E`. -/
def racePos {A : Type u} (φ : Formula τ ℕ) (c₁ c₂ : Ctrl) (t : Bool) (E : ℕ → A) :
    (Bool → Option (Pos ℕ A)) × Bool :=
  (fun k => some ⟨(cond k c₂ c₁).1, E ∘ reg (nK φ φ) k, (cond k c₂ c₁).2⟩, t)

theorem ctrlOf_racePos {A : Type u} (E : ℕ → A) :
    ctrlOf (racePos φ c₁ c₂ t E) = jc c₁ c₂ t :=
  Prod.ext (funext fun k => by cases k <;> rfl) rfl

theorem Z_racePos {A : Type u} (hc₁ : (φ.subAt c₁.1).isSome) (hc₂ : (φ.subAt c₂.1).isSome)
    {E : ℕ → A} (hzo : E zr ≠ E orr) :
    Z φ φ (racePos φ c₁ c₂ t (enc φ φ E (jc c₁ c₂ t))) (enc φ φ E (jc c₁ c₂ t)) := by
  refine ⟨by rw [enc_zr, enc_orr]; exact hzo, ?_, ?_⟩
  · intro k x hx
    simp only [racePos, Option.some.injEq] at hx
    subst hx
    refine ⟨?_, rfl⟩
    cases k
    · exact hc₁
    · exact hc₂
  · rw [ctrlOf_racePos]
    exact enc_spec _ _

end Formula

/-! ### Winning the race formula -/

section Win

variable {φ : Formula τ ℕ} {A : Type u} (I : τ.Interp A) {c₁ c₂ : Ctrl} {t : Bool}
  {β₁ β₂ : ℕ → ℕ}

/-- **R1.** If the race is won by the Verifier whenever the registers are loaded from `β₁` and
`β₂`, the Verifier wins the race formula (on structures with two distinct elements). -/
theorem raceF_ver [Nonempty A] {a b : A} (hab : a ≠ b)
    (hβ₁ : ∀ v ∈ atomVars φ, β₁ v ∉ zr :: orr :: regList φ φ)
    (hβ₂ : ∀ v ∈ atomVars φ, β₂ v ∉ zr :: orr :: regList φ φ)
    (hc₁ : (φ.subAt c₁.1).isSome) (hc₂ : (φ.subAt c₂.1).isSome) (S : ℕ → A)
    (hwin : ∀ E : ℕ → A, (∀ v ∈ atomVars φ, E (reg (nK φ φ) false v) = S (β₁ v)) →
      (∀ v ∈ atomVars φ, E (reg (nK φ φ) true v) = S (β₂ v)) →
      racePos φ c₁ c₂ t E ∈ (raceG I φ φ).attr .ver) :
    Holds I (raceF φ c₁ c₂ t β₁ β₂) S := by
  obtain ⟨E, hEz, hEo, hE1, hE2, hEout⟩ := exists_fill (φ := φ) β₁ β₂ S a b
  have hzo : E zr ≠ E orr := by rw [hEz, hEo]; exact hab
  rw [holds_iff_mem_attr]
  refine mem_attr_exList_ver I (θ := raceF φ c₁ c₂ t β₁ β₂) (zr :: orr :: regList φ φ) [] rfl S E
    hEout ?_
  show (⟨pB φ, E, true⟩ : Pos ℕ A) ∈ _
  rw [mem_attr_conj I raceF_subAt_pB E .ver]
  refine Or.inr ⟨by decide, fun c => ?_⟩
  cases c
  · rw [mem_attr_claimFree_pos I raceF_subAt_guard ⟨trivial, copyGuard_claimFree β₁ β₂⟩ E .ver]
    refine iff_of_true ⟨hzo, (sat_copyGuard I β₁ β₂ E).2 ⟨fun v hv => ?_, fun v hv => ?_⟩⟩ rfl
    · rw [hE1 v hv, hEout _ (hβ₁ v hv)]
    · rw [hE2 v hv, hEout _ (hβ₂ v hv)]
  · rw [mem_attr_setBits I bit_ne_zr bit_ne_orr _ _ raceF_subAt_sb E .ver]
    have hpath : pB φ ++ [true] ++ sbPath (List.range (nK φ φ)).length = pR φ := by
      simp [pR]
    rw [hpath]
    exact lift I raceF_subAt_pR .ver _
      (hwin _ (fun v hv => by rw [enc_reg]; exact hE1 v hv)
        (fun v hv => by rw [enc_reg]; exact hE2 v hv)) _ (Z_racePos hc₁ hc₂ hzo)

/-- **R2.** If the race is won by the Falsifier whenever the registers are loaded from `β₁` and
`β₂`, the Falsifier wins the race formula. -/
theorem raceF_fal [Nonempty A]
    (hβ₁ : ∀ v ∈ atomVars φ, β₁ v ∉ zr :: orr :: regList φ φ)
    (hβ₂ : ∀ v ∈ atomVars φ, β₂ v ∉ zr :: orr :: regList φ φ)
    (hc₁ : (φ.subAt c₁.1).isSome) (hc₂ : (φ.subAt c₂.1).isSome) (S : ℕ → A)
    (hwin : ∀ E : ℕ → A, (∀ v ∈ atomVars φ, E (reg (nK φ φ) false v) = S (β₁ v)) →
      (∀ v ∈ atomVars φ, E (reg (nK φ φ) true v) = S (β₂ v)) →
      racePos φ c₁ c₂ t E ∈ (raceG I φ φ).attr .fal) :
    FalsifierWins I (raceF φ c₁ c₂ t β₁ β₂) S := by
  refine (Arena.wins_iff_mem_attr (arena I (raceF φ c₁ c₂ t β₁ β₂))).2 ?_
  refine mem_attr_exList_fal I (θ := raceF φ c₁ c₂ t β₁ β₂) (zr :: orr :: regList φ φ) [] rfl S
    fun E hE => ?_
  show (⟨pB φ, E, true⟩ : Pos ℕ A) ∈ _
  rw [mem_attr_conj I raceF_subAt_pB E .fal]
  refine Or.inl ⟨rfl, ?_⟩
  by_cases hg : (conj (neg (eq zr orr)) (copyGuard φ β₁ β₂) : Formula τ ℕ).Sat I E
  · obtain ⟨hzo, hcg⟩ := hg
    obtain ⟨h1, h2⟩ := (sat_copyGuard I β₁ β₂ E).1 hcg
    refine ⟨true, ?_⟩
    rw [mem_attr_setBits I bit_ne_zr bit_ne_orr _ _ raceF_subAt_sb E .fal]
    have hpath : pB φ ++ [true] ++ sbPath (List.range (nK φ φ)).length = pR φ := by
      simp [pR]
    rw [hpath]
    exact lift I raceF_subAt_pR .fal _
      (hwin _ (fun v hv => by rw [enc_reg, h1 v hv, hE _ (hβ₁ v hv)])
        (fun v hv => by rw [enc_reg, h2 v hv, hE _ (hβ₂ v hv)])) _ (Z_racePos hc₁ hc₂ hzo)
  · refine ⟨false, ?_⟩
    rw [mem_attr_claimFree_pos I raceF_subAt_guard ⟨trivial, copyGuard_claimFree β₁ β₂⟩ E .fal]
    exact iff_of_false hg (by decide)

/-- **R1 in terms of stages.** The Verifier wins the race formula if the first position lies in
`cpre S_o` and the second does not lie in `S_o` (`t = false`: ties go to the first position) or in
`cpre S_o` (`t = true`). -/
theorem holds_raceF_of_stage [Nonempty A] {a b : A} (hab : a ≠ b)
    (hβ₁ : ∀ v ∈ atomVars φ, β₁ v ∉ zr :: orr :: regList φ φ)
    (hβ₂ : ∀ v ∈ atomVars φ, β₂ v ∉ zr :: orr :: regList φ φ)
    (hc₁ : (φ.subAt c₁.1).isSome) (hc₂ : (φ.subAt c₂.1).isSome) (S : ℕ → A) (o : Ordinal.{u})
    (hx : (⟨c₁.1, S ∘ β₁, c₁.2⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver ((arena I φ).stage .ver o))
    (hy : t = false → (⟨c₂.1, S ∘ β₂, c₂.2⟩ : Pos ℕ A) ∉ (arena I φ).stage .ver o)
    (hy' : t = true →
      (⟨c₂.1, S ∘ β₂, c₂.2⟩ : Pos ℕ A) ∉ (arena I φ).cpre .ver ((arena I φ).stage .ver o)) :
    Holds I (raceF φ c₁ c₂ t β₁ β₂) S := by
  refine raceF_ver I hab hβ₁ hβ₂ hc₁ hc₂ S fun E hE1 hE2 => ?_
  have hag1 : AtomAgree φ (⟨c₁.1, S ∘ β₁, c₁.2⟩ : Pos ℕ A) ⟨c₁.1, E ∘ reg (nK φ φ) false, c₁.2⟩ :=
    ⟨rfl, rfl, fun v hv => (hE1 v hv).symm⟩
  have hag2 : AtomAgree φ (⟨c₂.1, S ∘ β₂, c₂.2⟩ : Pos ℕ A) ⟨c₂.1, E ∘ reg (nK φ φ) true, c₂.2⟩ :=
    ⟨rfl, rfl, fun v hv => (hE2 v hv).symm⟩
  refine race_wins_stage (own := fun k => owner I (fam φ φ k)) (mv := fun k => Move (fam φ φ k))
    false o (racePos φ c₁ c₂ t E).1 t _ rfl ((cpre_stage_atomAgree I hag1 .ver o).1 hx) ?_
  intro y hy0
  simp only [racePos, Bool.not_false, Option.some.injEq] at hy0
  subst hy0
  exact ⟨fun ht h => hy ht ((stage_atomAgree I hag2 .ver o).2 h),
    fun ht h => hy' ht ((cpre_stage_atomAgree I hag2 .ver o).2 h)⟩

/-- **R2 in terms of stages.** The Falsifier wins the race formula if the second position lies in
`cpre S_o` and the first does not lie in `S_o` (`t = true`) or in `cpre S_o` (`t = false`). -/
theorem falsifierWins_raceF_of_stage [Nonempty A]
    (hβ₁ : ∀ v ∈ atomVars φ, β₁ v ∉ zr :: orr :: regList φ φ)
    (hβ₂ : ∀ v ∈ atomVars φ, β₂ v ∉ zr :: orr :: regList φ φ)
    (hc₁ : (φ.subAt c₁.1).isSome) (hc₂ : (φ.subAt c₂.1).isSome) (S : ℕ → A) (o : Ordinal.{u})
    (hy : (⟨c₂.1, S ∘ β₂, c₂.2⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver ((arena I φ).stage .ver o))
    (hx : t = true → (⟨c₁.1, S ∘ β₁, c₁.2⟩ : Pos ℕ A) ∉ (arena I φ).stage .ver o)
    (hx' : t = false →
      (⟨c₁.1, S ∘ β₁, c₁.2⟩ : Pos ℕ A) ∉ (arena I φ).cpre .ver ((arena I φ).stage .ver o)) :
    FalsifierWins I (raceF φ c₁ c₂ t β₁ β₂) S := by
  refine raceF_fal I hβ₁ hβ₂ hc₁ hc₂ S fun E hE1 hE2 => ?_
  have hag1 : AtomAgree φ (⟨c₁.1, S ∘ β₁, c₁.2⟩ : Pos ℕ A) ⟨c₁.1, E ∘ reg (nK φ φ) false, c₁.2⟩ :=
    ⟨rfl, rfl, fun v hv => (hE1 v hv).symm⟩
  have hag2 : AtomAgree φ (⟨c₂.1, S ∘ β₂, c₂.2⟩ : Pos ℕ A) ⟨c₂.1, E ∘ reg (nK φ φ) true, c₂.2⟩ :=
    ⟨rfl, rfl, fun v hv => (hE2 v hv).symm⟩
  refine race_wins_stage (own := fun k => owner I (fam φ φ k)) (mv := fun k => Move (fam φ φ k))
    true o (racePos φ c₁ c₂ t E).1 t _ rfl ((cpre_stage_atomAgree I hag2 .ver o).1 hy) ?_
  intro y hy0
  simp only [racePos, Bool.not_true, Option.some.injEq] at hy0
  subst hy0
  exact ⟨fun ht h => hx ht ((stage_atomAgree I hag1 .ver o).2 h),
    fun ht h => hx' ht ((cpre_stage_atomAgree I hag1 .ver o).2 h)⟩

/-- A race formula won by the Verifier is not won by the Falsifier. -/
theorem not_holds_raceF_of_stage [Nonempty A]
    (hβ₁ : ∀ v ∈ atomVars φ, β₁ v ∉ zr :: orr :: regList φ φ)
    (hβ₂ : ∀ v ∈ atomVars φ, β₂ v ∉ zr :: orr :: regList φ φ)
    (hc₁ : (φ.subAt c₁.1).isSome) (hc₂ : (φ.subAt c₂.1).isSome) (S : ℕ → A) (o : Ordinal.{u})
    (hy : (⟨c₂.1, S ∘ β₂, c₂.2⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver ((arena I φ).stage .ver o))
    (hx : t = true → (⟨c₁.1, S ∘ β₁, c₁.2⟩ : Pos ℕ A) ∉ (arena I φ).stage .ver o)
    (hx' : t = false →
      (⟨c₁.1, S ∘ β₁, c₁.2⟩ : Pos ℕ A) ∉ (arena I φ).cpre .ver ((arena I φ).stage .ver o)) :
    ¬ Holds I (raceF φ c₁ c₂ t β₁ β₂) S := by
  intro h
  have hf := (Arena.wins_iff_mem_attr (arena I (raceF φ c₁ c₂ t β₁ β₂))).1
    (falsifierWins_raceF_of_stage I hβ₁ hβ₂ hc₁ hc₂ S o hy hx hx')
  rw [holds_iff_mem_attr] at h
  exact (arena I _).not_mem_attr_opp h hf

end Win

end Complement

end SCL

end Dissertation
