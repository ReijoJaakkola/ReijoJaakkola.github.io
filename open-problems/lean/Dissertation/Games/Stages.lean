import Dissertation.Games.Race

/-!
# Stages of attractors and the quantitative race lemma

Stages of the attractor (`Arena.stage`, ordinal-indexed, `Reachability.lean`) and how they
control the race of two games (`Race.lean`).

* `stage_mono`, `stage_succ`, `stage_zero`: `S_0 = ∅`, `S_{a+1} = cpre S_a`, monotone.
* `exists_exact_stage`: a position of the attractor enters it at a successor stage: it lies in
  `cpre S_a` but not in `S_a`.
* `stage_transfer`: stages are invariant under bisimulations.
* `race_wins_stage`, **the quantitative race lemma**: if component `k` is at a position of
  `cpre S_a` and component `!k` is inactive or at a position outside `S_a` (when component `k` is
  scheduled) or outside `cpre S_a` (when component `!k` is scheduled), then the player who profits
  from component `k` wins the race. In rank terms: component `k` wins a tie exactly when it moves
  first. This is the stage comparison of Moschovakis and Immerman, played as a race; manuscript 012
  (Lemma `ord:compare`) states it with relations `L` (`≤`) and `S` (`<`).

**Not yet author-audited.**
-/

universe u v

namespace Dissertation

namespace Arena

variable (G : Arena.{u})

theorem stage_mono (i : Player) {a b : Ordinal.{u}} (h : a ≤ b) : G.stage i a ⊆ G.stage i b := by
  intro w hw
  obtain ⟨c, hc, hw⟩ := G.mem_stage.1 hw
  exact G.mem_stage.2 ⟨c, hc.trans_le h, hw⟩

theorem cpre_stage_subset (i : Player) {a b : Ordinal.{u}} (h : a < b) :
    G.cpre i (G.stage i a) ⊆ G.stage i b :=
  fun _ hw => G.mem_stage.2 ⟨a, h, hw⟩

/-- `S_{a+1} = cpre S_a`. -/
theorem stage_succ (i : Player) (a : Ordinal.{u}) :
    G.stage i (Order.succ a) = G.cpre i (G.stage i a) := by
  ext w
  constructor
  · intro hw
    obtain ⟨c, hc, hw⟩ := G.mem_stage.1 hw
    exact G.cpre_mono i (G.stage_mono i (Order.lt_succ_iff.1 hc)) hw
  · intro hw
    exact G.cpre_stage_subset i (Order.lt_succ a) hw

theorem stage_zero (i : Player) : G.stage i 0 = ∅ := by
  ext w
  simp only [G.mem_stage, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro b hb
  rw [← Ordinal.bot_eq_zero] at hb
  exact absurd hb not_lt_bot

theorem cpre_stage_subset_attr (i : Player) (a : Ordinal.{u}) :
    G.cpre i (G.stage i a) ⊆ G.attr i :=
  (G.cpre_stage_subset i (Order.lt_succ a)).trans (G.stage_subset_attr i _)

/-- A position of the attractor enters it at a successor stage. -/
theorem exists_exact_stage {i : Player} {w : G.Pos} (h : w ∈ G.attr i) :
    ∃ a, w ∈ G.cpre i (G.stage i a) ∧ w ∉ G.stage i a := by
  obtain ⟨b, hb, hw⟩ := G.mem_stage.1 (G.mem_stage_rank h)
  exact ⟨b, hw, fun hb' => absurd (G.rank_le_of_mem_stage hb') (not_le.2 hb)⟩

/-- If `w` is not in `S_a` but in `S_c`, then `S_{a+1} ⊆ S_c`. -/
theorem stage_succ_subset_of_mem {i : Player} {w : G.Pos} {a c : Ordinal.{u}}
    (hwa : w ∉ G.stage i a) (hwc : w ∈ G.stage i c) : G.stage i (Order.succ a) ⊆ G.stage i c := by
  apply G.stage_mono
  rw [Order.succ_le_iff]
  by_contra h
  exact hwa (G.stage_mono i (not_lt.1 h) hwc)

/-- **Stages are invariant under bisimulations.** -/
theorem stage_transfer {G H : Arena.{u}} {i : Player} {Z : G.Pos → H.Pos → Prop}
    (howner : ∀ x y, Z x y → G.owner x = H.owner y)
    (hforth : ∀ x y, Z x y → ∀ x', G.Move x x' → ∃ y', H.Move y y' ∧ Z x' y')
    (hback : ∀ x y, Z x y → ∀ y', H.Move y y' → ∃ x', G.Move x x' ∧ Z x' y') :
    ∀ (a : Ordinal.{u}) x y, Z x y → x ∈ G.stage i a → y ∈ H.stage i a := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a IH =>
    intro x y hZ hx
    obtain ⟨b, hb, hx⟩ := G.mem_stage.1 hx
    refine H.mem_stage.2 ⟨b, hb, ?_⟩
    have ho := howner x y hZ
    rcases hx with ⟨hxo, x', hmv, hx'⟩ | ⟨hxo, hall⟩
    · obtain ⟨y', hmv', hZ'⟩ := hforth x y hZ x' hmv
      exact Or.inl ⟨ho ▸ hxo, y', hmv', IH b hb x' y' hZ' hx'⟩
    · refine Or.inr ⟨ho ▸ hxo, fun y' hmv' => ?_⟩
      obtain ⟨x', hmv, hZ'⟩ := hback x y hZ y' hmv'
      exact IH b hb x' y' hZ' (hall x' hmv)

/-- Stages and their `cpre` are invariant under bisimulations. -/
theorem cpre_stage_transfer {G H : Arena.{u}} {i : Player} {Z : G.Pos → H.Pos → Prop}
    (howner : ∀ x y, Z x y → G.owner x = H.owner y)
    (hforth : ∀ x y, Z x y → ∀ x', G.Move x x' → ∃ y', H.Move y y' ∧ Z x' y')
    (hback : ∀ x y, Z x y → ∀ y', H.Move y y' → ∃ x', G.Move x x' ∧ Z x' y')
    (a : Ordinal.{u}) (x : G.Pos) (y : H.Pos) (hZ : Z x y) (hx : x ∈ G.cpre i (G.stage i a)) :
    y ∈ H.cpre i (H.stage i a) := by
  rw [← H.stage_succ]
  rw [← G.stage_succ] at hx
  exact stage_transfer howner hforth hback _ x y hZ hx

end Arena

/-! ### The quantitative race lemma -/

section RaceStage

variable {P : Type u} {own : Bool → P → Player} {mv : Bool → P → P → Prop}

/-- **The quantitative race lemma.** Let component `k` be at `x ∈ cpre S_a`. If component `!k` is
inactive, or at a position outside `S_a` when component `k` is scheduled, or outside `cpre S_a`
when component `!k` is scheduled, then the player who profits from component `k` (the new
Verifier for `k = false`, the new Falsifier for `k = true`) wins the race. That player follows the
stage-decreasing strategy in component `k` and keeps component `!k` outside the current stage. -/
theorem race_wins_stage (k : Bool) (a : Ordinal.{u}) :
    ∀ (comps : Bool → Option P) (t : Bool) (x : P), comps k = some x →
      x ∈ (compArena own mv k).cpre .ver ((compArena own mv k).stage .ver a) →
      (∀ y, comps (!k) = some y →
        (t = k → y ∉ (compArena own mv (!k)).stage .ver a) ∧
        (t = !k → y ∉ (compArena own mv (!k)).cpre .ver ((compArena own mv (!k)).stage .ver a))) →
      (comps, t) ∈ (race own mv).attr (Player.flipIf k .ver) := by
  induction a using WellFoundedLT.induction with
  | ind a IH =>
  have hkk : (!k) ≠ k := by cases k <;> decide
  -- the turns of component `k`
  have hk : ∀ (comps : Bool → Option P) (x : P), comps k = some x →
      x ∈ (compArena own mv k).cpre .ver ((compArena own mv k).stage .ver a) →
      (∀ y, comps (!k) = some y → y ∉ (compArena own mv (!k)).stage .ver a) →
      (comps, k) ∈ (race own mv).attr (Player.flipIf k .ver) := by
    intro comps x hck hx hcnk
    have hsucc : ∀ x', x' ∈ (compArena own mv k).stage .ver a →
        (Function.update comps k (some x'), !k) ∈ (race own mv).attr (Player.flipIf k .ver) := by
      intro x' hx'
      obtain ⟨a', ha', hx'⟩ := (compArena own mv k).mem_stage.1 hx'
      refine IH a' ha' _ _ x' (by simp) hx' ?_
      intro y hy
      rw [Function.update_of_ne hkk] at hy
      refine ⟨fun h => absurd h hkk, fun _ hyc => hcnk y hy ?_⟩
      exact (compArena own mv (!k)).cpre_stage_subset .ver ha' hyc
    rw [← (race own mv).cpre_attr]
    rcases hx with ⟨ho, x', hmv, hx'⟩ | ⟨ho, hall⟩
    · have hd : ¬ ∀ y, ¬ mv k x y := fun h => h x' hmv
      refine (race_cpre_live hck hd).2 (Or.inl ⟨?_, x', hmv, hsucc x' hx'⟩)
      change own k x = .ver at ho
      rw [ho]
    · have ho' : own k x = .fal := by
        change own k x ≠ .ver at ho
        cases h : own k x
        · exact absurd h ho
        · rfl
      by_cases hd : ∀ y, ¬ mv k x y
      · exact (race_cpre_dead_fal hck hd ho').2 rfl
      · refine (race_cpre_live hck hd).2 (Or.inr ⟨?_, fun x' hmv => hsucc x' (hall x' hmv)⟩)
        rw [ho', Player.flipIf_fal]
        exact (Player.ne_opp _).symm
  intro comps t x hck hx hcnk
  by_cases htk : t = k
  · subst htk
    exact hk comps x hck hx fun y hy => (hcnk y hy).1 rfl
  have ht : t = !k := by cases t <;> cases k <;> simp_all
  subst ht
  rw [← (race own mv).cpre_attr]
  cases hc : comps (!k) with
  | none =>
    rw [race_cpre_none hc, Bool.not_not]
    exact hk comps x hck hx fun y hy => by rw [hc] at hy; cases hy
  | some y =>
    have hy := (hcnk y hc).2 rfl
    have hsucc : ∀ o : Option P,
        (∀ y', o = some y' → y' ∉ (compArena own mv (!k)).stage .ver a) →
        (Function.update comps (!k) o, !!k) ∈ (race own mv).attr (Player.flipIf k .ver) := by
      intro o ho
      rw [Bool.not_not]
      refine hk _ x (by rw [Function.update_of_ne hkk.symm]; exact hck) hx ?_
      intro y' hy'
      rw [Function.update_self] at hy'
      exact ho y' hy'
    by_cases hd : ∀ y', ¬ mv (!k) y y'
    · -- a terminal of component `!k` outside `cpre S_a`: it is not Verifier-winning
      have ho : own (!k) y = .ver := by
        cases h : own (!k) y
        · rfl
        · exact absurd (Or.inr ⟨by change own (!k) y ≠ .ver; rw [h]; decide,
            fun y' hmv => absurd hmv (hd y')⟩) hy
      rw [race_cpre_dead_ver hc hd ho]
      exact hsucc none (fun _ h => by cases h)
    · rw [race_cpre_live hc hd]
      cases h : own (!k) y
      · -- the original Verifier moves in component `!k`: every move leaves `S_a`
        refine Or.inr ⟨?_, fun y' hmv => hsucc (some y') fun y'' h' => ?_⟩
        · rw [Player.flipIf_not_ver]
          exact (Player.ne_opp _).symm
        · cases h'
          intro hy'
          exact hy (Or.inl ⟨h, y', hmv, hy'⟩)
      · -- the original Falsifier moves in component `!k`: some move leaves `S_a`
        have hex : ∃ y', mv (!k) y y' ∧ y' ∉ (compArena own mv (!k)).stage .ver a := by
          by_contra hcon
          push Not at hcon
          exact hy (Or.inr ⟨by change own (!k) y ≠ .ver; rw [h]; decide, hcon⟩)
        obtain ⟨y', hmv, hy'⟩ := hex
        refine Or.inl ⟨?_, y', hmv, hsucc (some y') fun y'' h' => ?_⟩
        · exact Player.flipIf_not_fal k
        · cases h'; exact hy'

end RaceStage

end Dissertation
