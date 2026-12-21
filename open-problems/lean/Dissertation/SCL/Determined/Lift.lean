import Dissertation.SCL.Determined.Construction
import Dissertation.Games.Race

/-!
# Manuscript 010: winning race strategies lift to the sentence

The race of the evaluation games of `φ` and `ψ` (`Games/Race.lean`) is simulated below the label
`0` of `theta φ ψ δ` (`Construction.lean`). `lift`: if a player wins the race from a position,
the same player wins the evaluation game of `θ` from the label, under any assignment that
encodes that race position (`Z`).

The proof is an induction over the race attractor. At each race position the simulation runs
through the guarded dispatch, one step gadget and a jump. Every gadget is transparent for both
players (`Gadgets.lean`): a wrong disjunct of the dispatch, a wrong value for a control bit and a
wrong literal guess can each be challenged by the opponent, who then wins at once. The manuscript
asserts this ("Hence each winning race strategy lifts to a winning SCL strategy of the same
player"); here it is checked case by case, for the Falsifier as well as the Verifier.

**Not yet author-audited** (`Z`, `StepCond`).
-/

universe u

namespace Dissertation

namespace SCL

namespace Determined

open Formula

variable {τ : Vocab} {A : Type u} (I : τ.Interp A) (φ ψ : Formula τ ℕ)

/-- The race of the evaluation games of `φ` (component `false`) and `ψ` (component `true`). -/
noncomputable abbrev raceG : Arena.{u} :=
  race (fun k => owner I (fam φ ψ k)) (fun k => Move (fam φ ψ k))

/-- The control bits hold the one-hot code of `k`. -/
def Enc (S : ℕ → A) (k : ℕ) : Prop := ∀ j < nK φ ψ, S (bit j) = if j = k then S orr else S zr

/-- The assignment after `Jump(q)`. -/
def enc (S : ℕ → A) (q : JCtrl) : ℕ → A :=
  setAsg bit zr orr ((ctrlList φ ψ).idxOf q) (List.range (nK φ ψ)) S

/-- The joint control state of a race position. -/
def ctrlOf (r : (Bool → Option (Pos ℕ A)) × Bool) : JCtrl := (fun k => (r.1 k).map Pos.ctrl, r.2)

/-- **The simulation relation.** The assignment `S` at the label encodes the race position `r`:
`z ≠ o`, the registers of each active component hold its assignment, and the control bits hold
the code of the joint control state. -/
def Z (r : (Bool → Option (Pos ℕ A)) × Bool) (S : ℕ → A) : Prop :=
  S zr ≠ S orr ∧
    (∀ k x, r.1 k = some x → ((fam φ ψ k).subAt x.path).isSome ∧ x.asg = S ∘ reg (nK φ ψ) k) ∧
    Enc φ ψ S ((ctrlList φ ψ).idxOf (ctrlOf r))

variable {φ ψ}

theorem enc_of_forall_ne {S : ℕ → A} {q : JCtrl} {y : ℕ} (hy : ∀ j < nK φ ψ, bit j ≠ y) :
    enc φ ψ S q y = S y :=
  setAsg_of_forall_ne _ _ _ fun j hj => hy j (List.mem_range.1 hj)

theorem enc_zr (S : ℕ → A) (q : JCtrl) : enc φ ψ S q zr = S zr :=
  enc_of_forall_ne fun j _ => bit_ne_zr j

theorem enc_orr (S : ℕ → A) (q : JCtrl) : enc φ ψ S q orr = S orr :=
  enc_of_forall_ne fun j _ => bit_ne_orr j

theorem enc_reg (S : ℕ → A) (q : JCtrl) (k : Bool) (x : ℕ) :
    enc φ ψ S q (reg (nK φ ψ) k x) = S (reg (nK φ ψ) k x) :=
  enc_of_forall_ne fun _ hj => (reg_ne_bit hj k x).symm

theorem enc_spec (S : ℕ → A) (q : JCtrl) : Enc φ ψ (enc φ ψ S q) ((ctrlList φ ψ).idxOf q) := by
  intro j hj
  rw [enc_zr, enc_orr]
  exact setAsg_bit bit_injective bit_ne_zr bit_ne_orr _ S j (List.mem_range.2 hj)

theorem ctrlOf_mem {r : (Bool → Option (Pos ℕ A)) × Bool} {S : ℕ → A} (hZ : Z φ ψ r S) :
    ctrlOf r ∈ ctrlList φ ψ := by
  rw [mem_ctrlList]
  intro k cc hcc
  simp only [ctrlOf, Option.map_eq_some_iff] at hcc
  obtain ⟨x, hx, rfl⟩ := hcc
  exact (hZ.2.1 k x hx).1

/-- **The relation survives a step of the scheduled component.** -/
theorem Z_succ {comps : Bool → Option (Pos ℕ A)} {t : Bool} {S S' : ℕ → A}
    (hZ : Z φ ψ (comps, t) S) {c : Option Ctrl} (hc : OptValid (fam φ ψ t) c)
    (hS' : S' = S ∨ ∃ y a, S' = Function.update S (reg (nK φ ψ) t y) a) :
    Z φ ψ (Function.update comps t
        (c.map fun cc => (⟨cc.1, S' ∘ reg (nK φ ψ) t, cc.2⟩ : Pos ℕ A)), !t)
      (enc φ ψ S' (Function.update (ctrlOf (comps, t)).1 t c, !t)) := by
  obtain ⟨hzo, hval, -⟩ := hZ
  have hzr : S' zr = S zr := by
    rcases hS' with rfl | ⟨y, a, rfl⟩
    · rfl
    · exact Function.update_of_ne (reg_ne_zr _ _ _).symm _ _
  have horr : S' orr = S orr := by
    rcases hS' with rfl | ⟨y, a, rfl⟩
    · rfl
    · exact Function.update_of_ne (reg_ne_orr _ _ _).symm _ _
  have hother : ∀ k, k ≠ t → S' ∘ reg (nK φ ψ) k = S ∘ reg (nK φ ψ) k := by
    intro k hk
    rcases hS' with rfl | ⟨y, a, rfl⟩
    · rfl
    · funext x
      exact Function.update_of_ne (reg_ne_reg _ hk x y) _ _
  have hencreg : ∀ k, enc φ ψ S' (Function.update (ctrlOf (comps, t)).1 t c, !t) ∘
      reg (nK φ ψ) k = S' ∘ reg (nK φ ψ) k := fun k => funext fun x => enc_reg _ _ k x
  refine ⟨?_, ?_, ?_⟩
  · rw [enc_zr, enc_orr, hzr, horr]; exact hzo
  · intro k x hx
    dsimp only at hx
    rw [hencreg k]
    by_cases hk : k = t
    · subst hk
      rw [Function.update_self, Option.map_eq_some_iff] at hx
      obtain ⟨cc, hcc, rfl⟩ := hx
      exact ⟨hc cc hcc, rfl⟩
    · rw [Function.update_of_ne hk] at hx
      obtain ⟨h1, h2⟩ := hval k x hx
      exact ⟨h1, h2.trans (hother k hk).symm⟩
  · have hctrl : ctrlOf (Function.update comps t
        (c.map fun cc => (⟨cc.1, S' ∘ reg (nK φ ψ) t, cc.2⟩ : Pos ℕ A)), !t) =
        (Function.update (ctrlOf (comps, t)).1 t c, !t) := by
      simp only [ctrlOf, Prod.mk.injEq, and_true]
      funext k
      by_cases hk : k = t
      · subst hk
        simp only [Function.update_self, Option.map_map]
        cases c <;> rfl
      · simp only [Function.update_of_ne hk]
    rw [hctrl]
    exact enc_spec _ _

/-! ### One step of a component -/

/-- The condition for winning one step of a component at control state `(p, pol)` of `χ`, with
assignment `S` of the simulation. `N c S'` is the condition after moving to control state `c`
(`none`: the component is deactivated) with assignment `S'`; `W` is the condition at a
Verifier-winning terminal. -/
def StepCond (χ : Formula τ ℕ) (rg : ℕ → ℕ) (flip : Bool) (p : List Bool) (pol : Bool)
    (i : Player) (S : ℕ → A) (N : Option Ctrl → (ℕ → A) → Prop) (W : Prop) : Prop :=
  match χ.subAt p with
  | some (rel R xs) =>
    ((I R ((S ∘ rg) ∘ xs) ↔ pol = true) → W) ∧ (¬ (I R ((S ∘ rg) ∘ xs) ↔ pol = true) → N none S)
  | some (eq x y) =>
    (((S ∘ rg) x = (S ∘ rg) y ↔ pol = true) → W) ∧
      (¬ ((S ∘ rg) x = (S ∘ rg) y ↔ pol = true) → N none S)
  | some (neg _) => N (some (p ++ [false], !pol)) S
  | some (conj _ _) =>
    (Player.flipIf flip (if pol then .fal else .ver) = i ∧ ∃ c, N (some (p ++ [c], pol)) S) ∨
      (Player.flipIf flip (if pol then .fal else .ver) ≠ i ∧ ∀ c, N (some (p ++ [c], pol)) S)
  | some (disj _ _) =>
    (Player.flipIf flip (if pol then .ver else .fal) = i ∧ ∃ c, N (some (p ++ [c], pol)) S) ∨
      (Player.flipIf flip (if pol then .ver else .fal) ≠ i ∧ ∀ c, N (some (p ++ [c], pol)) S)
  | some (ex x _) =>
    (Player.flipIf flip (if pol then .ver else .fal) = i ∧
        ∃ a, N (some (p ++ [false], pol)) (Function.update S (rg x) a)) ∨
      (Player.flipIf flip (if pol then .ver else .fal) ≠ i ∧
        ∀ a, N (some (p ++ [false], pol)) (Function.update S (rg x) a))
  | some (all x _) =>
    (Player.flipIf flip (if pol then .fal else .ver) = i ∧
        ∃ a, N (some (p ++ [false], pol)) (Function.update S (rg x) a)) ∨
      (Player.flipIf flip (if pol then .fal else .ver) ≠ i ∧
        ∀ a, N (some (p ++ [false], pol)) (Function.update S (rg x) a))
  | some (claim L) => N (some ((ref χ L p).getD p, pol)) S
  | some (label _ _) => N (some (p ++ [false], pol)) S
  | none => N (some (p, pol)) S

theorem StepCond.mono {χ : Formula τ ℕ} {rg : ℕ → ℕ} {flip : Bool} {p : List Bool} {pol : Bool}
    {i : Player} {S : ℕ → A} {N N' : Option Ctrl → (ℕ → A) → Prop} {W W' : Prop}
    (hp : (χ.subAt p).isSome) (h : StepCond I χ rg flip p pol i S N W) (hW : W → W')
    (hN : ∀ c S', OptValid χ c → (S' = S ∨ ∃ y a, S' = Function.update S (rg y) a) →
      N c S' → N' c S') :
    StepCond I χ rg flip p pol i S N' W' := by
  have hval : ∀ {ν : Formula τ ℕ} {b : Bool} {χ' : Formula τ ℕ} (pol' : Bool),
      χ.subAt p = some ν → ν.child b = some χ' → OptValid χ (some (p ++ [b], pol')) := by
    intro ν b χ' pol' hν hc cc hcc
    cases hcc
    simp [subAt_child hν hc]
  have hnone : OptValid χ none := fun _ h => by cases h
  cases hχ : χ.subAt p with
  | none => simp [hχ] at hp
  | some ν =>
    cases ν with
    | rel R xs =>
      simp only [StepCond, hχ] at h ⊢
      exact ⟨fun h1 => hW (h.1 h1), fun h2 => hN _ _ hnone (Or.inl rfl) (h.2 h2)⟩
    | eq x y =>
      simp only [StepCond, hχ] at h ⊢
      exact ⟨fun h1 => hW (h.1 h1), fun h2 => hN _ _ hnone (Or.inl rfl) (h.2 h2)⟩
    | neg χ' =>
      simp only [StepCond, hχ] at h ⊢
      exact hN _ _ (hval _ hχ (b := false) rfl) (Or.inl rfl) h
    | conj χ₁ χ₂ =>
      simp only [StepCond, hχ] at h ⊢
      have hv : ∀ c, OptValid χ (some (p ++ [c], pol)) := fun c => by
        cases c
        · exact hval _ hχ (b := false) rfl
        · exact hval _ hχ (b := true) rfl
      rcases h with ⟨ho, c, hc⟩ | ⟨ho, hall⟩
      · exact Or.inl ⟨ho, c, hN _ _ (hv c) (Or.inl rfl) hc⟩
      · exact Or.inr ⟨ho, fun c => hN _ _ (hv c) (Or.inl rfl) (hall c)⟩
    | disj χ₁ χ₂ =>
      simp only [StepCond, hχ] at h ⊢
      have hv : ∀ c, OptValid χ (some (p ++ [c], pol)) := fun c => by
        cases c
        · exact hval _ hχ (b := false) rfl
        · exact hval _ hχ (b := true) rfl
      rcases h with ⟨ho, c, hc⟩ | ⟨ho, hall⟩
      · exact Or.inl ⟨ho, c, hN _ _ (hv c) (Or.inl rfl) hc⟩
      · exact Or.inr ⟨ho, fun c => hN _ _ (hv c) (Or.inl rfl) (hall c)⟩
    | ex x χ' =>
      simp only [StepCond, hχ] at h ⊢
      have hv := hval pol hχ (b := false) rfl
      rcases h with ⟨ho, a, ha⟩ | ⟨ho, hall⟩
      · exact Or.inl ⟨ho, a, hN _ _ hv (Or.inr ⟨x, a, rfl⟩) ha⟩
      · exact Or.inr ⟨ho, fun a => hN _ _ hv (Or.inr ⟨x, a, rfl⟩) (hall a)⟩
    | all x χ' =>
      simp only [StepCond, hχ] at h ⊢
      have hv := hval pol hχ (b := false) rfl
      rcases h with ⟨ho, a, ha⟩ | ⟨ho, hall⟩
      · exact Or.inl ⟨ho, a, hN _ _ hv (Or.inr ⟨x, a, rfl⟩) ha⟩
      · exact Or.inr ⟨ho, fun a => hN _ _ hv (Or.inr ⟨x, a, rfl⟩) (hall a)⟩
    | claim L =>
      simp only [StepCond, hχ] at h ⊢
      refine hN _ _ ?_ (Or.inl rfl) h
      intro cc hcc
      cases hcc
      cases hr : ref χ L p with
      | none => simp [hχ]
      | some q =>
        obtain ⟨-, -, χ', hq⟩ := ref_spec hr
        simp [hq]
    | label L χ' =>
      simp only [StepCond, hχ] at h ⊢
      exact hN _ _ (hval pol hχ (b := false) rfl) (Or.inl rfl) h

theorem binop_child (o : Player) (a b : Formula τ ℕ) (c : Bool) :
    (binop o a b).child c = some (if c then b else a) := by
  cases o <;> cases c <;> rfl

theorem quant_child (o : Player) (x : ℕ) (a : Formula τ ℕ) :
    (quant o x a).child false = some a := by
  cases o <;> rfl

/-- The literal test, for either truth value of the literal. -/
theorem mem_attr_litTest {θ : Formula τ ℕ} {pg : List Bool} {α U W : Formula τ ℕ}
    (h : θ.subAt pg = some (litTest α U W)) (hα : α.ClaimFree) (S : ℕ → A) (i : Player) :
    (⟨pg, S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i ↔
      (α.Sat I S → (⟨pg ++ [false, true], S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i) ∧
      (¬ α.Sat I S → (⟨pg ++ [true, true], S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i) := by
  by_cases hs : α.Sat I S
  · rw [mem_attr_litTest_of_sat I h hα hs i]
    exact ⟨fun h' => ⟨fun _ => h', fun h'' => absurd hs h''⟩, fun h' => h'.1 hs⟩
  · rw [mem_attr_litTest_of_not_sat I h hα hs i]
    exact ⟨fun h' => ⟨fun h'' => absurd h'' hs, fun _ => h'⟩, fun h' => h'.2 hs⟩

/-- **The step gadget, on the side of the sentence.** -/
theorem mem_attr_stepF {θ : Formula τ ℕ} {pg : List Bool} {χ : Formula τ ℕ} {rg : ℕ → ℕ}
    {flip : Bool} {Win : Formula τ ℕ} {J : Option Ctrl → Formula τ ℕ} {p : List Bool} {pol : Bool}
    (hg : θ.subAt pg = some (stepF χ rg flip Win J p pol)) (hWcf : Win.ClaimFree) (i : Player)
    (N : Option Ctrl → (ℕ → A) → Prop)
    (hJ : ∀ c e S', θ.subAt (pg ++ e) = some (J c) →
      ((⟨pg ++ e, S', true⟩ : Pos ℕ A) ∈ (arena I θ).attr i ↔ N c S'))
    (S : ℕ → A) :
    (⟨pg, S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i ↔
      StepCond I χ rg flip p pol i S N (Win.Sat I S ↔ i = .ver) := by
  have hJ0 : ∀ c, θ.subAt pg = some (J c) →
      ((⟨pg, S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i ↔ N c S) := by
    intro c h
    have := hJ c [] S (by rw [List.append_nil]; exact h)
    rwa [List.append_nil] at this
  -- the literal test, for an atom `α` whose truth is `P`
  have hlit : ∀ (α : Formula τ ℕ) (P : Prop), α.ClaimFree → (α.Sat I S ↔ P) →
      θ.subAt pg = some (litTest α (if pol then Win else J none) (if pol then J none else Win)) →
      ((⟨pg, S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i ↔
        ((P ↔ pol = true) → (Win.Sat I S ↔ i = .ver)) ∧ (¬ (P ↔ pol = true) → N none S)) := by
    intro α P hα hP h
    have hU : θ.subAt (pg ++ [false, true]) = some (if pol then Win else J none) := by
      have := subAt_child (subAt_child h (b := false) rfl) (b := true) rfl
      simpa using this
    have hV : θ.subAt (pg ++ [true, true]) = some (if pol then J none else Win) := by
      have := subAt_child (subAt_child h (b := true) rfl) (b := true) rfl
      simpa using this
    rw [mem_attr_litTest I h hα S i, hP]
    cases pol
    · rw [if_neg (show ¬ (false = true) by decide)] at hU hV
      rw [hJ none [false, true] S hU, mem_attr_claimFree_pos I hV hWcf S i]
      have hf : (P ↔ false = true) ↔ ¬ P := by simp
      rw [hf, not_not]
      exact and_comm
    · rw [if_pos rfl] at hU hV
      rw [mem_attr_claimFree_pos I hU hWcf S i, hJ none [true, true] S hV]
      have ht : (P ↔ true = true) ↔ P := by simp
      rw [ht]
  cases hχ : χ.subAt p with
  | none =>
    simp only [stepF, hχ] at hg
    simp only [StepCond, hχ]
    exact hJ0 _ hg
  | some ν =>
    cases ν with
    | rel R xs =>
      simp only [stepF, hχ] at hg
      simp only [StepCond, hχ]
      exact hlit (rel R (rg ∘ xs)) (I R ((S ∘ rg) ∘ xs)) trivial Iff.rfl hg
    | eq x y =>
      simp only [stepF, hχ] at hg
      simp only [StepCond, hχ]
      exact hlit (eq (rg x) (rg y)) ((S ∘ rg) x = (S ∘ rg) y) trivial Iff.rfl hg
    | neg χ' =>
      simp only [stepF, hχ] at hg
      simp only [StepCond, hχ]
      exact hJ0 _ hg
    | conj χ₁ χ₂ =>
      simp only [stepF, hχ] at hg
      rw [mem_attr_binop I hg S i]
      have hc : ∀ c : Bool, ((⟨pg ++ [c], S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i ↔
          N (some (p ++ [c], pol)) S) := by
        intro c
        refine hJ _ [c] S ?_
        rw [subAt_child hg (binop_child _ _ _ c)]
        cases c <;> rfl
      simp only [StepCond, hχ, hc]
    | disj χ₁ χ₂ =>
      simp only [stepF, hχ] at hg
      rw [mem_attr_binop I hg S i]
      have hc : ∀ c : Bool, ((⟨pg ++ [c], S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i ↔
          N (some (p ++ [c], pol)) S) := by
        intro c
        refine hJ _ [c] S ?_
        rw [subAt_child hg (binop_child _ _ _ c)]
        cases c <;> rfl
      simp only [StepCond, hχ, hc]
    | ex x χ' =>
      simp only [stepF, hχ] at hg
      rw [mem_attr_quant I hg S i]
      have hc : ∀ a, ((⟨pg ++ [false], Function.update S (rg x) a, true⟩ : Pos ℕ A) ∈
          (arena I θ).attr i ↔ N (some (p ++ [false], pol)) (Function.update S (rg x) a)) :=
        fun a => hJ _ [false] _ (subAt_child hg (quant_child _ _ _))
      simp only [StepCond, hχ, hc]
    | all x χ' =>
      simp only [stepF, hχ] at hg
      rw [mem_attr_quant I hg S i]
      have hc : ∀ a, ((⟨pg ++ [false], Function.update S (rg x) a, true⟩ : Pos ℕ A) ∈
          (arena I θ).attr i ↔ N (some (p ++ [false], pol)) (Function.update S (rg x) a)) :=
        fun a => hJ _ [false] _ (subAt_child hg (quant_child _ _ _))
      simp only [StepCond, hχ, hc]
    | claim L =>
      simp only [stepF, hχ] at hg
      simp only [StepCond, hχ]
      exact hJ0 _ hg
    | label L χ' =>
      simp only [stepF, hχ] at hg
      simp only [StepCond, hχ]
      exact hJ0 _ hg

/-! ### The race, one step at a time -/

section RaceG

variable {comps : Bool → Option (Pos ℕ A)} {t : Bool}

theorem rg_cpre_none (hc : comps t = none) {i : Player} {X : Set (raceG I φ ψ).Pos} :
    (comps, t) ∈ (raceG I φ ψ).cpre i X ↔ (comps, !t) ∈ X :=
  race_cpre_none (own := fun k => owner I (fam φ ψ k)) (mv := fun k => Move (fam φ ψ k)) hc

theorem rg_cpre_live {x : Pos ℕ A} (hc : comps t = some x) (hd : ¬ ∀ y, ¬ Move (fam φ ψ t) x y)
    {i : Player} {X : Set (raceG I φ ψ).Pos} :
    (comps, t) ∈ (raceG I φ ψ).cpre i X ↔
      (Player.flipIf t (owner I (fam φ ψ t) x) = i ∧
          ∃ y, Move (fam φ ψ t) x y ∧ (Function.update comps t (some y), !t) ∈ X) ∨
      (Player.flipIf t (owner I (fam φ ψ t) x) ≠ i ∧
        ∀ y, Move (fam φ ψ t) x y → (Function.update comps t (some y), !t) ∈ X) :=
  race_cpre_live (own := fun k => owner I (fam φ ψ k)) (mv := fun k => Move (fam φ ψ k)) hc hd

theorem rg_cpre_dead_fal {x : Pos ℕ A} (hc : comps t = some x) (hd : ∀ y, ¬ Move (fam φ ψ t) x y)
    (ho : owner I (fam φ ψ t) x = .fal) {i : Player} {X : Set (raceG I φ ψ).Pos} :
    (comps, t) ∈ (raceG I φ ψ).cpre i X ↔ i = Player.flipIf t .ver :=
  race_cpre_dead_fal (own := fun k => owner I (fam φ ψ k)) (mv := fun k => Move (fam φ ψ k))
    hc hd ho

theorem rg_cpre_dead_ver {x : Pos ℕ A} (hc : comps t = some x) (hd : ∀ y, ¬ Move (fam φ ψ t) x y)
    (ho : owner I (fam φ ψ t) x = .ver) {i : Player} {X : Set (raceG I φ ψ).Pos} :
    (comps, t) ∈ (raceG I φ ψ).cpre i X ↔ (Function.update comps t none, !t) ∈ X :=
  race_cpre_dead_ver (own := fun k => owner I (fam φ ψ k)) (mv := fun k => Move (fam φ ψ k))
    hc hd ho

theorem rg_cpre_unique {x y₀ : Pos ℕ A} (hc : comps t = some x)
    (hmv : ∀ y, Move (fam φ ψ t) x y ↔ y = y₀) {X : Set (raceG I φ ψ).Pos} {i : Player} :
    (comps, t) ∈ (raceG I φ ψ).cpre i X ↔ (Function.update comps t (some y₀), !t) ∈ X := by
  have hd : ¬ ∀ y, ¬ Move (fam φ ψ t) x y := fun h => h y₀ ((hmv y₀).2 rfl)
  rw [rg_cpre_live I hc hd]
  constructor
  · rintro (⟨-, y, hy, hX⟩ | ⟨-, hall⟩)
    · rwa [(hmv y).1 hy] at hX
    · exact hall y₀ ((hmv y₀).2 rfl)
  · intro h
    by_cases ho : Player.flipIf t (owner I (fam φ ψ t) x) = i
    · exact Or.inl ⟨ho, y₀, (hmv y₀).2 rfl, h⟩
    · refine Or.inr ⟨ho, fun y hy => ?_⟩
      rwa [(hmv y).1 hy]

theorem rg_cpre_choice {x : Pos ℕ A} (hc : comps t = some x) {β : Type*} [Nonempty β]
    (f : β → Pos ℕ A) (hmv : ∀ y, Move (fam φ ψ t) x y ↔ ∃ b, y = f b)
    {X : Set (raceG I φ ψ).Pos} {i : Player} :
    (comps, t) ∈ (raceG I φ ψ).cpre i X ↔
      (Player.flipIf t (owner I (fam φ ψ t) x) = i ∧
          ∃ b, (Function.update comps t (some (f b)), !t) ∈ X) ∨
        (Player.flipIf t (owner I (fam φ ψ t) x) ≠ i ∧
          ∀ b, (Function.update comps t (some (f b)), !t) ∈ X) := by
  have hd : ¬ ∀ y, ¬ Move (fam φ ψ t) x y := by
    intro h
    obtain ⟨b⟩ := ‹Nonempty β›
    exact h (f b) ((hmv _).2 ⟨b, rfl⟩)
  rw [rg_cpre_live I hc hd]
  constructor
  · rintro (⟨ho, y, hy, hX⟩ | ⟨ho, hall⟩)
    · obtain ⟨b, rfl⟩ := (hmv y).1 hy
      exact Or.inl ⟨ho, b, hX⟩
    · exact Or.inr ⟨ho, fun b => hall _ ((hmv _).2 ⟨b, rfl⟩)⟩
  · rintro (⟨ho, b, hb⟩ | ⟨ho, hall⟩)
    · exact Or.inl ⟨ho, _, (hmv _).2 ⟨b, rfl⟩, hb⟩
    · refine Or.inr ⟨ho, fun y hy => ?_⟩
      obtain ⟨b, rfl⟩ := (hmv y).1 hy
      exact hall b

/-- **The step of a component, on the side of the race.** -/
theorem race_cpre_step [Nonempty A] {p : List Bool} {pol : Bool} {S : ℕ → A}
    (hc : comps t = some ⟨p, S ∘ reg (nK φ ψ) t, pol⟩)
    {X : Set (raceG I φ ψ).Pos} {i : Player} :
    (comps, t) ∈ (raceG I φ ψ).cpre i X ↔
      StepCond I (fam φ ψ t) (reg (nK φ ψ) t) t p pol i S
        (fun c S' => (Function.update comps t
          (c.map fun cc => (⟨cc.1, S' ∘ reg (nK φ ψ) t, cc.2⟩ : Pos ℕ A)), !t) ∈ X)
        (i = Player.flipIf t .ver) := by
  have hinj := reg_injective (nK φ ψ) t
  cases hχ : (fam φ ψ t).subAt p with
  | none =>
    simp only [StepCond, hχ, Option.map_some]
    exact rg_cpre_unique I hc (fun y => by simp [Move, hχ])
  | some ν =>
    cases ν with
    | rel R xs =>
      have hd : ∀ y, ¬ Move (fam φ ψ t) ⟨p, S ∘ reg (nK φ ψ) t, pol⟩ y := by
        intro y; simp [Move, hχ]
      simp only [StepCond, hχ]
      by_cases hP : (I R ((S ∘ reg (nK φ ψ) t) ∘ xs) ↔ pol = true)
      · have ho : owner I (fam φ ψ t) ⟨p, S ∘ reg (nK φ ψ) t, pol⟩ = .fal := by
          simp only [owner, hχ, if_pos hP]
        rw [rg_cpre_dead_fal I hc hd ho]
        exact ⟨fun h => ⟨fun _ => h, fun h' => absurd hP h'⟩, fun h => h.1 hP⟩
      · have ho : owner I (fam φ ψ t) ⟨p, S ∘ reg (nK φ ψ) t, pol⟩ = .ver := by
          simp only [owner, hχ, if_neg hP]
        rw [rg_cpre_dead_ver I hc hd ho]
        exact ⟨fun h => ⟨fun h' => absurd h' hP, fun _ => h⟩, fun h => h.2 hP⟩
    | eq x y =>
      have hd : ∀ y', ¬ Move (fam φ ψ t) ⟨p, S ∘ reg (nK φ ψ) t, pol⟩ y' := by
        intro y'; simp [Move, hχ]
      simp only [StepCond, hχ]
      by_cases hP : ((S ∘ reg (nK φ ψ) t) x = (S ∘ reg (nK φ ψ) t) y ↔ pol = true)
      · have ho : owner I (fam φ ψ t) ⟨p, S ∘ reg (nK φ ψ) t, pol⟩ = .fal := by
          simp only [owner, hχ, if_pos hP]
        rw [rg_cpre_dead_fal I hc hd ho]
        exact ⟨fun h => ⟨fun _ => h, fun h' => absurd hP h'⟩, fun h => h.1 hP⟩
      · have ho : owner I (fam φ ψ t) ⟨p, S ∘ reg (nK φ ψ) t, pol⟩ = .ver := by
          simp only [owner, hχ, if_neg hP]
        rw [rg_cpre_dead_ver I hc hd ho]
        exact ⟨fun h => ⟨fun h' => absurd h' hP, fun _ => h⟩, fun h => h.2 hP⟩
    | neg χ' =>
      simp only [StepCond, hχ, Option.map_some]
      exact rg_cpre_unique I hc (fun y => by simp [Move, hχ])
    | conj χ₁ χ₂ =>
      rw [rg_cpre_choice I hc (fun c : Bool => (⟨p ++ [c], S ∘ reg (nK φ ψ) t, pol⟩ : Pos ℕ A))
        (fun y => by simp only [Move, hχ])]
      have hown : owner I (fam φ ψ t) ⟨p, S ∘ reg (nK φ ψ) t, pol⟩ =
          if pol then .fal else .ver := by
        simp only [owner, hχ]
      simp only [StepCond, hχ, hown, Option.map_some]
    | disj χ₁ χ₂ =>
      rw [rg_cpre_choice I hc (fun c : Bool => (⟨p ++ [c], S ∘ reg (nK φ ψ) t, pol⟩ : Pos ℕ A))
        (fun y => by simp only [Move, hχ])]
      have hown : owner I (fam φ ψ t) ⟨p, S ∘ reg (nK φ ψ) t, pol⟩ =
          if pol then .ver else .fal := by
        simp only [owner, hχ]
      simp only [StepCond, hχ, hown, Option.map_some]
    | ex x χ' =>
      rw [rg_cpre_choice I hc
        (fun a : A => (⟨p ++ [false], Function.update S (reg (nK φ ψ) t x) a ∘ reg (nK φ ψ) t,
          pol⟩ : Pos ℕ A))
        (fun y => by simp only [Move, hχ, Function.update_comp_eq_of_injective _ hinj])]
      have hown : owner I (fam φ ψ t) ⟨p, S ∘ reg (nK φ ψ) t, pol⟩ =
          if pol then .ver else .fal := by
        simp only [owner, hχ]
      simp only [StepCond, hχ, hown, Option.map_some]
    | all x χ' =>
      rw [rg_cpre_choice I hc
        (fun a : A => (⟨p ++ [false], Function.update S (reg (nK φ ψ) t x) a ∘ reg (nK φ ψ) t,
          pol⟩ : Pos ℕ A))
        (fun y => by simp only [Move, hχ, Function.update_comp_eq_of_injective _ hinj])]
      have hown : owner I (fam φ ψ t) ⟨p, S ∘ reg (nK φ ψ) t, pol⟩ =
          if pol then .fal else .ver := by
        simp only [owner, hχ]
      simp only [StepCond, hχ, hown, Option.map_some]
    | claim L =>
      simp only [StepCond, hχ, Option.map_some]
      refine rg_cpre_unique I hc (fun y => ?_)
      cases hr : ref (fam φ ψ t) L p with
      | none => simp [Move, hχ, hr]
      | some q => simp [Move, hχ, hr]
    | label L χ' =>
      simp only [StepCond, hχ, Option.map_some]
      exact rg_cpre_unique I hc (fun y => by simp [Move, hχ])

end RaceG

/-! ### Jumps and the dispatch -/

/-- The path of `F` for the joint control state with index `k`, below the label at `pL`. -/
def pF (pL : List Bool) (k : ℕ) : List Bool := pL ++ false :: (List.replicate k true ++ [false, true])

theorem subAt_pF {θ : Formula τ ℕ} {pL : List Bool} (hL : θ.subAt pL = some (label 0 (D φ ψ)))
    {k : ℕ} (hk : k < nK φ ψ) :
    θ.subAt (pF pL k) = some (F φ ψ ((ctrlList φ ψ)[k]'hk)) := by
  have hD : θ.subAt (pL ++ [false]) = some (D φ ψ) := subAt_child hL rfl
  have hd := subAt_disjList _ _ hD k (by rw [length_disjuncts]; exact hk)
  rw [getElem_disjuncts] at hd
  have := subAt_child hd (b := true) rfl
  simpa [pF, List.append_assoc] using this

/-- **Jumps are transparent.** -/
theorem jump_attr {θ : Formula τ ℕ} {pL : List Bool} (hL : θ.subAt pL = some (label 0 (D φ ψ)))
    {w : List Bool} {q : JCtrl} (hw : θ.subAt (pL ++ false :: w) = some (jump φ ψ q))
    (S : ℕ → A) (i : Player) :
    (⟨pL ++ false :: w, S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i ↔
      (⟨pL, enc φ ψ S q, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i := by
  rw [mem_attr_setBits I bit_ne_zr bit_ne_orr _ _ hw S i]
  have hcl := subAt_setBits _ _ hw
  have hr : ref θ 0 (pL ++ false :: w ++ sbPath (List.range (nK φ ψ)).length) = some pL := by
    have := ref_of_labelFree hL labelFree_D (w ++ sbPath (List.range (nK φ ψ)).length)
    simpa [List.append_assoc] using this
  rw [mem_attr_claim I hcl hr]
  rfl

/-- **The dispatch is transparent**: from the label, the play proceeds to `F` of the encoded
joint control state. -/
theorem dispatch_attr {θ : Formula τ ℕ} {pL : List Bool}
    (hL : θ.subAt pL = some (label 0 (D φ ψ))) {S : ℕ → A} {k : ℕ} (hk : k < nK φ ψ)
    (henc : Enc φ ψ S k) (hzo : S zr ≠ S orr) (i : Player) :
    (⟨pL, S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i ↔
      (⟨pF pL k, S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i := by
  have hD : θ.subAt (pL ++ [false]) = some (D φ ψ) := subAt_child hL rfl
  -- each disjunct
  have hdis : ∀ j (hj : j < nK φ ψ),
      ((⟨pL ++ [false] ++ List.replicate j true ++ [false], S, true⟩ : Pos ℕ A) ∈
        (arena I θ).attr i ↔ if j = k then
          (⟨pF pL k, S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i else i = .fal) := by
    intro j hj
    have hd := subAt_disjList _ _ hD j (by rw [length_disjuncts]; exact hj)
    rw [getElem_disjuncts] at hd
    by_cases hjk : j = k
    · rw [if_pos hjk, mem_attr_conjTest_of_sat I hd trivial (by
        simp only [Formula.Sat]; rw [henc j hj, if_pos hjk]) i, hjk]
      simp [pF, List.append_assoc]
    · rw [if_neg hjk, mem_attr_conjTest_of_not_sat I hd trivial (by
        simp only [Formula.Sat]; rw [henc j hj, if_neg hjk]; exact hzo) i]
  rw [mem_attr_label I hL S true i,
    mem_attr_disjList I (ff := neg (eq zr zr)) trivial (fun S' => by simp [Formula.Sat]) _ _ hD S i,
    length_disjuncts]
  constructor
  · rintro (⟨rfl, j, hj, h⟩ | ⟨rfl, hall⟩)
    · rw [hdis j hj] at h
      by_cases hjk : j = k
      · rwa [if_pos hjk] at h
      · rw [if_neg hjk] at h; cases h
    · have := (hdis k hk).1 (hall k hk)
      rwa [if_pos rfl] at this
  · intro h
    cases i with
    | ver => exact Or.inl ⟨rfl, k, hk, (hdis k hk).2 (by rw [if_pos rfl]; exact h)⟩
    | fal =>
      refine Or.inr ⟨rfl, fun j hj => (hdis j hj).2 ?_⟩
      by_cases hjk : j = k
      · rw [if_pos hjk]; exact h
      · rw [if_neg hjk]

theorem win_claimFree (k : Bool) : (win k : Formula τ ℕ).ClaimFree := by
  cases k <;> trivial

theorem win_sat (k : Bool) (S : ℕ → A) (i : Player) (hi : i = Player.flipIf k .ver) :
    ((win k : Formula τ ℕ).Sat I S ↔ i = .ver) := by
  subst hi
  cases k <;> simp [win, Formula.Sat, Player.opp]

/-! ### The lift -/

/-- **Winning race strategies lift to the sentence.** If player `i` wins the race from `r`, then
`i` wins the evaluation game of `θ` from the label `0`, under every assignment that encodes `r`. -/
theorem lift [Nonempty A] {θ : Formula τ ℕ} {pL : List Bool}
    (hL : θ.subAt pL = some (label 0 (D φ ψ))) (i : Player) :
    ∀ r ∈ (raceG I φ ψ).attr i, ∀ S : ℕ → A, Z φ ψ r S →
      (⟨pL, S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i := by
  intro r hr
  suffices key : (raceG I φ ψ).attr i ⊆
      {r | ∀ S : ℕ → A, Z φ ψ r S → (⟨pL, S, true⟩ : Pos ℕ A) ∈ (arena I θ).attr i} from key hr
  apply Arena.attr_induction
  rintro ⟨comps, t⟩ hcp S hZ
  obtain ⟨hzo, hval, henc⟩ := hZ
  have hqmem : ctrlOf (comps, t) ∈ ctrlList φ ψ := ctrlOf_mem ⟨hzo, hval, henc⟩
  have hk : (ctrlList φ ψ).idxOf (ctrlOf (comps, t)) < nK φ ψ :=
    List.idxOf_lt_length_iff.2 hqmem
  rw [dispatch_attr I hL hk henc hzo i]
  have hF := subAt_pF hL hk
  rw [List.getElem_idxOf hk] at hF
  -- the jumps out of `F`
  have hJ : ∀ (c : Option Ctrl) (e : List Bool) (S' : ℕ → A),
      θ.subAt (pF pL ((ctrlList φ ψ).idxOf (ctrlOf (comps, t))) ++ e) =
        some (jump φ ψ (Function.update (ctrlOf (comps, t)).1 t c, !t)) →
      ((⟨pF pL ((ctrlList φ ψ).idxOf (ctrlOf (comps, t))) ++ e, S', true⟩ : Pos ℕ A) ∈
          (arena I θ).attr i ↔
        (⟨pL, enc φ ψ S' (Function.update (ctrlOf (comps, t)).1 t c, !t), true⟩ : Pos ℕ A) ∈
          (arena I θ).attr i) := by
    intro c e S' h
    have hpath : pF pL ((ctrlList φ ψ).idxOf (ctrlOf (comps, t))) ++ e =
        pL ++ false :: (List.replicate ((ctrlList φ ψ).idxOf (ctrlOf (comps, t))) true ++
          [false, true] ++ e) := by
      simp [pF]
    rw [hpath] at h ⊢
    exact jump_attr I hL h S' i
  cases hc : comps t with
  | none =>
    have hqt : (ctrlOf (comps, t)).1 t = none := by simp [ctrlOf, hc]
    have hFq : F φ ψ (ctrlOf (comps, t)) =
        jump φ ψ (Function.update (ctrlOf (comps, t)).1 t none, !t) := by
      rw [Function.update_eq_self_iff.2 hqt.symm]
      exact F_of_none φ ψ hqt
    rw [hFq] at hF
    have h1 := hJ none [] S (by rw [List.append_nil]; exact hF)
    rw [List.append_nil] at h1
    rw [h1]
    have hr' := (rg_cpre_none I hc).1 hcp
    have hZ' := Z_succ (comps := comps) (t := t) (S := S) (S' := S) ⟨hzo, hval, henc⟩
      (c := none) (fun _ h => by cases h) (Or.inl rfl)
    simp only [Option.map_none] at hZ'
    rw [Function.update_eq_self_iff.2 hc.symm] at hZ'
    exact hr'.1 _ hZ'
  | some x =>
    obtain ⟨hvx, hx⟩ := hval t x hc
    obtain ⟨p, s, pol⟩ := x
    simp only at hx hvx
    subst hx
    have hqt : (ctrlOf (comps, t)).1 t = some (p, pol) := by simp [ctrlOf, hc, Pos.ctrl]
    have hFq : F φ ψ (ctrlOf (comps, t)) =
        stepF (fam φ ψ t) (reg (nK φ ψ) t) t (win t)
          (fun c' => jump φ ψ (Function.update (ctrlOf (comps, t)).1 t c', !t)) p pol :=
      F_of_some φ ψ hqt
    rw [hFq] at hF
    rw [mem_attr_stepF I hF (win_claimFree t) i
      (fun c S' => (⟨pL, enc φ ψ S' (Function.update (ctrlOf (comps, t)).1 t c, !t), true⟩ :
        Pos ℕ A) ∈ (arena I θ).attr i)
      (fun c e S' h => hJ c e S' h) S]
    have hR := (race_cpre_step I hc).1 hcp
    refine StepCond.mono I hvx hR (win_sat I t S i) ?_
    intro c S' hcv hS' hN
    exact hN.1 _ (Z_succ (comps := comps) (t := t) (S := S) ⟨hzo, hval, henc⟩ hcv hS')

end Determined

end SCL

end Dissertation
