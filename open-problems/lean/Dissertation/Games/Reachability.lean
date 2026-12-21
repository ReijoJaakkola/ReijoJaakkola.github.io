import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.Order.FixedPoints
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation

/-!
# Reachability games

Dissertation §4.1 (printed pp. 85–90).

An arena `(V₀, V₁, E)` has positions owned by one of two players and a move relation. A play is a
maximal walk, a positional strategy chooses a move at each non-dead-end position of its player,
and a *winning strategy* of player `i` makes every consistent play finite and end in a dead end
not owned by `i`. A *survival strategy* makes every consistent play infinite or end in a dead end
not owned by `i` (both p. 86).

Main results:
* `Arena.wins_iff_mem_attr`: player `i` has a winning strategy from `v` iff `v` lies in the
  *attractor*, the least fixed point of the controllable-predecessor operator `cpre`.
* `Arena.survives_opp_of_not_mem_attr`: otherwise the opponent has a survival strategy (the
  determinacy statement quoted on p. 86).
* `Arena.rank_descent`: ordinal ranks (stages of the attractor) strictly decrease along a move
  chosen by `i` and along every move of the opponent. These ranks play the role of the
  strategy-tree ranks of §4.1.1; only this descent property (cf. Proposition 4.3) is used later.
* `Arena.attrUntil_transfer`: winning transfers along a simulation of arenas, which is how the
  manuscripts' "follow the same strategy in another structure" steps are formalized.

**Not yet author-audited.** One choice is made explicit here: the dissertation calls any function
`V_i → V` a strategy; we require that it picks a legal move at each non-dead-end position.
Otherwise a strategy choosing a non-move would vacuously "win", since no play could continue.
-/

universe u v

namespace Dissertation

/-- The two players. In evaluation games, the Verifier is player 0 and the Falsifier player 1. -/
inductive Player
  | ver
  | fal
  deriving DecidableEq, Inhabited

namespace Player

/-- The other player (`i + 1 mod 2` in §4.1). -/
def opp : Player → Player
  | ver => fal
  | fal => ver

@[simp] theorem opp_opp (i : Player) : i.opp.opp = i := by cases i <;> rfl

@[simp] theorem opp_ne_self (i : Player) : i.opp ≠ i := by cases i <;> simp [opp]

@[simp] theorem self_ne_opp (i : Player) : i ≠ i.opp := (opp_ne_self i).symm

theorem eq_opp_of_ne {i j : Player} (h : j ≠ i) : j = i.opp := by
  cases i <;> cases j <;> simp_all [opp]

end Player

/-- A game arena `(V₀, V₁, E)` (p. 86). -/
structure Arena : Type (u + 1) where
  /-- The positions `V = V₀ ∪ V₁`. -/
  Pos : Type u
  /-- The player who moves at a position: `owner v = i` iff `v ∈ V_i`. -/
  owner : Pos → Player
  /-- The edge relation `E`. -/
  Move : Pos → Pos → Prop

namespace Arena

variable (G : Arena.{u})

/-- A dead end has no outgoing move (p. 85). -/
def DeadEnd (v : G.Pos) : Prop := ∀ w, ¬ G.Move v w

/-- A positional strategy of player `i` (p. 86). It picks a legal move at every position of `i`
that is not a dead end. -/
structure Strategy (i : Player) where
  /-- The chosen successor. -/
  next : G.Pos → G.Pos
  /-- The choice is a move whenever a move exists. -/
  legal : ∀ v, G.owner v = i → ¬ G.DeadEnd v → G.Move v (next v)

variable {G}

/-- Step `k → k + 1` of the walk `w` is a move, and it follows `σ` if `w k` belongs to `i`. -/
def Strategy.Step {i : Player} (σ : G.Strategy i) (w : ℕ → G.Pos) (k : ℕ) : Prop :=
  G.Move (w k) (w (k + 1)) ∧ (G.owner (w k) = i → w (k + 1) = σ.next (w k))

variable (G)

/-- `σ` is a survival strategy for `i` from `v` (p. 86): every finite play from `v` consistent
with `σ` ends in a dead end that is not owned by `i`. (Infinite plays are allowed.) -/
def IsSurvival (i : Player) (σ : G.Strategy i) (v : G.Pos) : Prop :=
  ∀ (w : ℕ → G.Pos) (n : ℕ), w 0 = v → (∀ k < n, σ.Step w k) → G.DeadEnd (w n) →
    G.owner (w n) ≠ i

/-- `σ` is a winning strategy for `i` from `v` (p. 86): no infinite play from `v` is consistent
with `σ`, and every finite consistent play ends in a dead end that is not owned by `i`. -/
def IsWinning (i : Player) (σ : G.Strategy i) (v : G.Pos) : Prop :=
  (∀ w : ℕ → G.Pos, w 0 = v → ¬ ∀ k, σ.Step w k) ∧ G.IsSurvival i σ v

/-- Player `i` has a winning strategy from `v`. -/
def Wins (i : Player) (v : G.Pos) : Prop := ∃ σ : G.Strategy i, G.IsWinning i σ v

/-- Player `i` has a survival strategy from `v`. -/
def Survives (i : Player) (v : G.Pos) : Prop := ∃ σ : G.Strategy i, G.IsSurvival i σ v

/-! ### The attractor -/

/-- Controllable predecessors: positions of `i` with a move into `S`, and positions of the
opponent all of whose moves lead into `S` (including the opponent's dead ends). -/
def cpre (i : Player) (S : Set G.Pos) : Set G.Pos :=
  {v | (G.owner v = i ∧ ∃ w, G.Move v w ∧ w ∈ S) ∨ (G.owner v ≠ i ∧ ∀ w, G.Move v w → w ∈ S)}

theorem cpre_mono (i : Player) : Monotone (G.cpre i) := by
  intro S T h v hv
  rcases hv with ⟨ho, w, hw, hS⟩ | ⟨ho, hall⟩
  · exact Or.inl ⟨ho, w, hw, h hS⟩
  · exact Or.inr ⟨ho, fun w hw => h (hall w hw)⟩

/-- `cpre` as an order homomorphism. -/
def cpreHom (i : Player) : Set G.Pos →o Set G.Pos := ⟨G.cpre i, G.cpre_mono i⟩

/-- The attractor of player `i`: the least fixed point of `cpre i`. -/
def attr (i : Player) : Set G.Pos := (G.cpreHom i).lfp

theorem cpre_attr (i : Player) : G.cpre i (G.attr i) = G.attr i := (G.cpreHom i).map_lfp

theorem mem_attr_iff {i : Player} {v : G.Pos} : v ∈ G.attr i ↔ v ∈ G.cpre i (G.attr i) := by
  rw [G.cpre_attr]

/-- At a position of `i`: winning iff some move leads to a winning position. -/
theorem mem_attr_of_owner_eq {i : Player} {v : G.Pos} (ho : G.owner v = i) :
    v ∈ G.attr i ↔ ∃ w, G.Move v w ∧ w ∈ G.attr i := by
  rw [G.mem_attr_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · exact absurd ho h
  · intro h
    exact Or.inl ⟨ho, h⟩

/-- At a position of the opponent: winning iff every move leads to a winning position. -/
theorem mem_attr_of_owner_ne {i : Player} {v : G.Pos} (ho : G.owner v ≠ i) :
    v ∈ G.attr i ↔ ∀ w, G.Move v w → w ∈ G.attr i := by
  rw [G.mem_attr_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact absurd h ho
    · exact h
  · intro h
    exact Or.inr ⟨ho, h⟩

theorem attr_subset_of_cpre_subset (i : Player) {S : Set G.Pos} (h : G.cpre i S ⊆ S) :
    G.attr i ⊆ S :=
  OrderHom.lfp_le (G.cpreHom i) h

/-- Induction principle for the attractor. -/
theorem attr_induction (i : Player) {S : Set G.Pos} (h : G.cpre i (S ∩ G.attr i) ⊆ S) :
    G.attr i ⊆ S := by
  have key : G.attr i ⊆ S ∩ G.attr i := by
    apply G.attr_subset_of_cpre_subset i
    intro v hv
    refine ⟨h hv, ?_⟩
    rw [← G.cpre_attr i]
    exact G.cpre_mono i Set.inter_subset_right hv
  exact fun v hv => (key hv).1

/-- An opponent's dead end lies in the attractor. -/
theorem mem_attr_of_deadEnd {i : Player} {v : G.Pos} (hd : G.DeadEnd v) (ho : G.owner v ≠ i) :
    v ∈ G.attr i :=
  G.mem_attr_iff.2 (Or.inr ⟨ho, fun w hw => absurd hw (hd w)⟩)

/-- A dead end of `i` is not in the attractor. -/
theorem not_mem_attr_of_deadEnd {i : Player} {v : G.Pos} (hd : G.DeadEnd v) (ho : G.owner v = i) :
    v ∉ G.attr i := by
  intro hv
  rcases G.mem_attr_iff.1 hv with ⟨_, w, hw, _⟩ | ⟨ho', _⟩
  · exact hd w hw
  · exact ho' ho

/-! ### Ordinal stages and ranks -/

/-- The `a`-th stage of the attractor: `stage a = ⋃_{b < a} cpre (stage b)`. -/
noncomputable def stage (i : Player) (a : Ordinal.{u}) : Set G.Pos :=
  OrdinalApprox.lfpApprox (G.cpreHom i) ⊥ a

theorem mem_stage {i : Player} {a : Ordinal.{u}} {v : G.Pos} :
    v ∈ G.stage i a ↔ ∃ b < a, v ∈ G.cpre i (G.stage i b) := by
  unfold stage
  rw [OrdinalApprox.lfpApprox]
  simp [cpreHom]

theorem stage_subset_attr (i : Player) (a : Ordinal.{u}) : G.stage i a ⊆ G.attr i :=
  OrdinalApprox.lfpApprox_le_of_mem_fixedPoints _ (OrderHom.isFixedPt_lfp _) bot_le a

theorem attr_eq_stage (i : Player) :
    G.attr i = G.stage i (Order.succ (Cardinal.mk (Set G.Pos))).ord :=
  (OrdinalApprox.lfpApprox_ord_eq_lfp _).symm

theorem exists_mem_stage {i : Player} {v : G.Pos} (h : v ∈ G.attr i) : ∃ a, v ∈ G.stage i a :=
  ⟨_, G.attr_eq_stage i ▸ h⟩

/-- The rank of a position: the least stage containing it (junk value `0` outside the
attractor). -/
noncomputable def rank (i : Player) (v : G.Pos) : Ordinal.{u} := sInf {a | v ∈ G.stage i a}

theorem mem_stage_rank {i : Player} {v : G.Pos} (h : v ∈ G.attr i) :
    v ∈ G.stage i (G.rank i v) := by
  have hne : Set.Nonempty {a | v ∈ G.stage i a} := G.exists_mem_stage h
  exact csInf_mem hne

theorem rank_le_of_mem_stage {i : Player} {v : G.Pos} {a : Ordinal.{u}} (h : v ∈ G.stage i a) :
    G.rank i v ≤ a :=
  csInf_le' h

/-- **Rank descent** (cf. Proposition 4.3). A position of `i` in the attractor has a move to a
position of the attractor of smaller rank; every move from an opponent's position in the
attractor leads to a position of the attractor of smaller rank. -/
theorem rank_descent {i : Player} {v : G.Pos} (h : v ∈ G.attr i) :
    (G.owner v = i ∧ ∃ w, G.Move v w ∧ w ∈ G.attr i ∧ G.rank i w < G.rank i v) ∨
    (G.owner v ≠ i ∧ ∀ w, G.Move v w → w ∈ G.attr i ∧ G.rank i w < G.rank i v) := by
  obtain ⟨b, hb, hv⟩ := G.mem_stage.1 (G.mem_stage_rank h)
  rcases hv with ⟨ho, w, hw, hws⟩ | ⟨ho, hall⟩
  · exact Or.inl ⟨ho, w, hw, G.stage_subset_attr i b hws,
      (G.rank_le_of_mem_stage hws).trans_lt hb⟩
  · exact Or.inr ⟨ho, fun w hw => ⟨G.stage_subset_attr i b (hall w hw),
      (G.rank_le_of_mem_stage (hall w hw)).trans_lt hb⟩⟩

theorem exists_descent_move {i : Player} {v : G.Pos} (h : v ∈ G.attr i) (ho : G.owner v = i) :
    ∃ w, G.Move v w ∧ w ∈ G.attr i ∧ G.rank i w < G.rank i v := by
  rcases G.rank_descent h with ⟨_, hw⟩ | ⟨ho', _⟩
  · exact hw
  · exact absurd ho ho'

theorem descent_of_ne {i : Player} {v : G.Pos} (h : v ∈ G.attr i) (ho : G.owner v ≠ i) :
    ∀ w, G.Move v w → w ∈ G.attr i ∧ G.rank i w < G.rank i v := by
  rcases G.rank_descent h with ⟨ho', _⟩ | ⟨_, hall⟩
  · exact absurd ho' ho
  · exact hall

/-- Positions with the same owner and the same moves lie in the same stages. -/
theorem mem_stage_congr {i : Player} {v v' : G.Pos} (ho : G.owner v = G.owner v')
    (hm : ∀ w, G.Move v w ↔ G.Move v' w) (a : Ordinal.{u}) :
    v ∈ G.stage i a ↔ v' ∈ G.stage i a := by
  have hc : ∀ S : Set G.Pos, v ∈ G.cpre i S ↔ v' ∈ G.cpre i S := by
    intro S
    change ((G.owner v = i ∧ ∃ w, G.Move v w ∧ w ∈ S) ∨ (G.owner v ≠ i ∧ ∀ w, G.Move v w → w ∈ S)) ↔
      ((G.owner v' = i ∧ ∃ w, G.Move v' w ∧ w ∈ S) ∨ (G.owner v' ≠ i ∧ ∀ w, G.Move v' w → w ∈ S))
    simp only [ho, hm]
  rw [G.mem_stage, G.mem_stage]
  simp only [hc]

theorem mem_attr_congr {i : Player} {v v' : G.Pos} (ho : G.owner v = G.owner v')
    (hm : ∀ w, G.Move v w ↔ G.Move v' w) : v ∈ G.attr i ↔ v' ∈ G.attr i := by
  rw [G.attr_eq_stage i]
  exact G.mem_stage_congr ho hm _

theorem rank_congr {i : Player} {v v' : G.Pos} (ho : G.owner v = G.owner v')
    (hm : ∀ w, G.Move v w ↔ G.Move v' w) : G.rank i v = G.rank i v' := by
  unfold rank
  congr 1
  ext a
  exact G.mem_stage_congr ho hm a

/-! ### Winning strategies and the attractor -/

open Classical in
/-- The rank-decreasing strategy. -/
noncomputable def attrStrategy (i : Player) : G.Strategy i where
  next v :=
    if h : v ∈ G.attr i ∧ G.owner v = i then Classical.choose (G.exists_descent_move h.1 h.2)
    else if h' : ∃ w, G.Move v w then Classical.choose h' else v
  legal v ho hd := by
    have hex : ∃ w, G.Move v w := _root_.not_forall_not.1 hd
    by_cases h : v ∈ G.attr i ∧ G.owner v = i
    · rw [dif_pos h]
      exact (Classical.choose_spec (G.exists_descent_move h.1 h.2)).1
    · rw [dif_neg h, dif_pos hex]
      exact Classical.choose_spec hex

theorem attrStrategy_step {i : Player} {w : ℕ → G.Pos} {k : ℕ} (hk : (G.attrStrategy i).Step w k)
    (hmem : w k ∈ G.attr i) :
    w (k + 1) ∈ G.attr i ∧ G.rank i (w (k + 1)) < G.rank i (w k) := by
  by_cases ho : G.owner (w k) = i
  · have hnext := hk.2 ho
    have h : w k ∈ G.attr i ∧ G.owner (w k) = i := ⟨hmem, ho⟩
    simp only [attrStrategy, dif_pos h] at hnext
    rw [hnext]
    exact (Classical.choose_spec (G.exists_descent_move h.1 h.2)).2
  · exact G.descent_of_ne hmem ho _ hk.1

/-- The rank-decreasing strategy wins from every position of the attractor. -/
theorem attrStrategy_isWinning {i : Player} {v : G.Pos} (h : v ∈ G.attr i) :
    G.IsWinning i (G.attrStrategy i) v := by
  refine ⟨?_, ?_⟩
  · intro w hw0 hall
    have hmem : ∀ k, w k ∈ G.attr i := by
      intro k
      induction k with
      | zero => exact hw0 ▸ h
      | succ k ih => exact (G.attrStrategy_step (hall k) ih).1
    have hdec : ∀ k, G.rank i (w (k + 1)) < G.rank i (w k) :=
      fun k => (G.attrStrategy_step (hall k) (hmem k)).2
    have key : ∀ (o : Ordinal.{u}) (k : ℕ), G.rank i (w k) ≠ o := by
      intro o
      induction o using WellFoundedLT.induction with
      | ind o IH => exact fun k hk => IH _ (hk ▸ hdec k) (k + 1) rfl
    exact key _ 0 rfl
  · intro w n hw0 hsteps hdead
    have hmem : ∀ k, k ≤ n → w k ∈ G.attr i := by
      intro k
      induction k with
      | zero => exact fun _ => hw0 ▸ h
      | succ k ih =>
        intro hk
        exact (G.attrStrategy_step (hsteps k hk) (ih (Nat.le_of_succ_le hk))).1
    intro ho
    exact G.not_mem_attr_of_deadEnd hdead ho (hmem n le_rfl)

/-- A position of the attractor is winning. -/
theorem wins_of_mem_attr {i : Player} {v : G.Pos} (h : v ∈ G.attr i) : G.Wins i v :=
  ⟨G.attrStrategy i, G.attrStrategy_isWinning h⟩

/-- A winning position lies in the attractor. -/
theorem mem_attr_of_wins {i : Player} {v : G.Pos} (h : G.Wins i v) : v ∈ G.attr i := by
  classical
  by_contra hv
  obtain ⟨σ, hinf, hsurv⟩ := h
  -- outside the attractor, positions of `i` only have moves out of it, and the opponent has one
  have hown : ∀ x, x ∉ G.attr i → G.owner x = i → ∀ y, G.Move x y → y ∉ G.attr i := by
    intro x hx ho y hy hyA
    exact hx (G.mem_attr_iff.2 (Or.inl ⟨ho, y, hy, hyA⟩))
  have hopp : ∀ x, x ∉ G.attr i → G.owner x ≠ i → ∃ y, G.Move x y ∧ y ∉ G.attr i := by
    intro x hx ho
    by_contra hcon
    push Not at hcon
    exact hx (G.mem_attr_iff.2 (Or.inr ⟨ho, hcon⟩))
  let nxt : G.Pos → G.Pos := fun x =>
    if G.owner x = i then σ.next x
    else if hx : ∃ y, G.Move x y ∧ y ∉ G.attr i then Classical.choose hx else x
  let w : ℕ → G.Pos := fun k => nxt^[k] v
  have hw0 : w 0 = v := rfl
  have hwS : ∀ k, w (k + 1) = nxt (w k) := fun k => Function.iterate_succ_apply' nxt k v
  -- one step from a non-dead-end position outside the attractor
  have hstep : ∀ k, w k ∉ G.attr i → ¬ G.DeadEnd (w k) → σ.Step w k ∧ w (k + 1) ∉ G.attr i := by
    intro k hk hd
    rw [Strategy.Step, hwS k]
    by_cases ho : G.owner (w k) = i
    · have hmv := σ.legal (w k) ho hd
      have hnx : nxt (w k) = σ.next (w k) := if_pos ho
      rw [hnx]
      exact ⟨⟨hmv, fun _ => rfl⟩, hown _ hk ho _ hmv⟩
    · have hex := hopp _ hk ho
      have hnx : nxt (w k) = Classical.choose hex := (if_neg ho).trans (dif_pos hex)
      rw [hnx]
      exact ⟨⟨(Classical.choose_spec hex).1, fun h => absurd h ho⟩, (Classical.choose_spec hex).2⟩
  have hout : ∀ k, (∀ j < k, ¬ G.DeadEnd (w j)) → w k ∉ G.attr i := by
    intro k
    induction k with
    | zero => exact fun _ => hv
    | succ k ih =>
      intro hj
      have hk := ih (fun j hj' => hj j (Nat.lt_succ_of_lt hj'))
      exact (hstep k hk (hj k (Nat.lt_succ_self k))).2
  by_cases hfin : ∃ n, G.DeadEnd (w n)
  · let n := Nat.find hfin
    have hn : G.DeadEnd (w n) := Nat.find_spec hfin
    have hbefore : ∀ j < n, ¬ G.DeadEnd (w j) := fun j hj => Nat.find_min hfin hj
    have hsteps : ∀ k < n, σ.Step w k := by
      intro k hk
      exact (hstep k (hout k (fun j hj => hbefore j (hj.trans hk))) (hbefore k hk)).1
    have ho := hsurv w n hw0 hsteps hn
    exact hout n hbefore (G.mem_attr_of_deadEnd hn ho)
  · push Not at hfin
    apply hinf w hw0
    intro k
    exact (hstep k (hout k (fun j _ => hfin j)) (hfin k)).1

/-- **Attractor characterization.** Player `i` has a winning strategy from `v` iff `v` is in the
attractor of `i`. -/
theorem wins_iff_mem_attr {i : Player} {v : G.Pos} : G.Wins i v ↔ v ∈ G.attr i :=
  ⟨G.mem_attr_of_wins, G.wins_of_mem_attr⟩

/-- Outside the attractor of `i`, the opponent has a survival strategy. -/
theorem survives_opp_of_not_mem_attr {i : Player} {v : G.Pos} (h : v ∉ G.attr i) :
    G.Survives i.opp v := by
  classical
  let τ : G.Strategy i.opp :=
    { next := fun x =>
        if hx : ∃ y, G.Move x y ∧ y ∉ G.attr i then Classical.choose hx
        else if hx' : ∃ y, G.Move x y then Classical.choose hx' else x
      legal := by
        intro x _ hd
        by_cases hx : ∃ y, G.Move x y ∧ y ∉ G.attr i
        · simp only [dif_pos hx]
          exact (Classical.choose_spec hx).1
        · have hx' : ∃ y, G.Move x y := not_forall_not.1 hd
          simp only [dif_neg hx, dif_pos hx']
          exact Classical.choose_spec hx' }
  refine ⟨τ, ?_⟩
  intro w n hw0 hsteps hdead
  have hout : ∀ k, k ≤ n → w k ∉ G.attr i := by
    intro k
    induction k with
    | zero => exact fun _ => hw0 ▸ h
    | succ k ih =>
      intro hk hmem
      have hk' := ih (Nat.le_of_succ_le hk)
      obtain ⟨hmv, hfol⟩ := hsteps k hk
      by_cases ho : G.owner (w k) = i
      · exact hk' (G.mem_attr_iff.2 (Or.inl ⟨ho, _, hmv, hmem⟩))
      · have ho' : G.owner (w k) = i.opp := Player.eq_opp_of_ne ho
        have hex : ∃ y, G.Move (w k) y ∧ y ∉ G.attr i := by
          by_contra hcon
          push Not at hcon
          exact hk' (G.mem_attr_iff.2 (Or.inr ⟨ho, hcon⟩))
        have hnext := hfol ho'
        simp only [τ, dif_pos hex] at hnext
        exact (Classical.choose_spec hex).2 (hnext ▸ hmem)
  intro ho
  have hne : G.owner (w n) ≠ i := by rw [ho]; exact Player.opp_ne_self i
  exact hout n le_rfl (G.mem_attr_of_deadEnd hdead hne)

/-- **Determinacy of reachability games** (p. 86): either `i` has a winning strategy or the
opponent has a survival strategy. -/
theorem wins_or_survives (i : Player) (v : G.Pos) : G.Wins i v ∨ G.Survives i.opp v := by
  by_cases h : v ∈ G.attr i
  · exact Or.inl (G.wins_of_mem_attr h)
  · exact Or.inr (G.survives_opp_of_not_mem_attr h)

/-! ### Attractors that stop at a set of positions -/

/-- One step of the attractor to `T` that may not pass through positions of `Stop`. -/
def attrUntilHom (i : Player) (Stop T : Set G.Pos) : Set G.Pos →o Set G.Pos :=
  ⟨fun S => T ∪ (G.cpre i S \ Stop),
    fun _ _ h => Set.union_subset_union_right _ (Set.diff_subset_diff_left (G.cpre_mono i h))⟩

/-- Positions from which `i` can force reaching `T` without passing through `Stop` first. -/
def attrUntil (i : Player) (Stop T : Set G.Pos) : Set G.Pos := (G.attrUntilHom i Stop T).lfp

theorem attrUntil_eq (i : Player) (Stop T : Set G.Pos) :
    T ∪ (G.cpre i (G.attrUntil i Stop T) \ Stop) = G.attrUntil i Stop T :=
  (G.attrUntilHom i Stop T).map_lfp

theorem subset_attrUntil (i : Player) (Stop T : Set G.Pos) : T ⊆ G.attrUntil i Stop T := by
  intro v hv
  rw [← G.attrUntil_eq]
  exact Or.inl hv

theorem cpre_diff_subset_attrUntil (i : Player) (Stop T : Set G.Pos) :
    G.cpre i (G.attrUntil i Stop T) \ Stop ⊆ G.attrUntil i Stop T := by
  intro v hv
  rw [← G.attrUntil_eq]
  exact Or.inr hv

theorem attrUntil_induction (i : Player) {Stop T P : Set G.Pos} (hT : T ⊆ P)
    (hstep : G.cpre i (P ∩ G.attrUntil i Stop T) \ Stop ⊆ P) : G.attrUntil i Stop T ⊆ P := by
  have key : G.attrUntil i Stop T ⊆ P ∩ G.attrUntil i Stop T := by
    apply OrderHom.lfp_le
    rintro v (hv | hv)
    · exact ⟨hT hv, G.subset_attrUntil i Stop T hv⟩
    · refine ⟨hstep hv, G.cpre_diff_subset_attrUntil i Stop T ?_⟩
      exact ⟨G.cpre_mono i Set.inter_subset_right hv.1, hv.2⟩
  exact fun v hv => (key hv).1

theorem attrUntil_mono_target (i : Player) (Stop : Set G.Pos) {T T' : Set G.Pos} (h : T ⊆ T') :
    G.attrUntil i Stop T ⊆ G.attrUntil i Stop T' := by
  apply OrderHom.lfp_le
  rintro v (hv | hv)
  · exact G.subset_attrUntil i Stop T' (h hv)
  · exact G.cpre_diff_subset_attrUntil i Stop T' hv

/-- Reaching targets that are winning is winning. -/
theorem attrUntil_subset_attr (i : Player) (Stop : Set G.Pos) {T : Set G.Pos}
    (hT : T ⊆ G.attr i) : G.attrUntil i Stop T ⊆ G.attr i := by
  apply OrderHom.lfp_le
  rintro v (hv | hv)
  · exact hT hv
  · rw [← G.cpre_attr i]
    exact hv.1

/-- **Local rank descent.** From a winning position, `i` can force reaching, without passing
through `Stop`, a winning position of `Stop` whose rank is at most the starting rank. -/
theorem mem_attrUntil_of_mem_attr {i : Player} (Stop : Set G.Pos) {v : G.Pos}
    (h : v ∈ G.attr i) :
    v ∈ G.attrUntil i Stop {w | w ∈ Stop ∧ w ∈ G.attr i ∧ G.rank i w ≤ G.rank i v} := by
  suffices key : ∀ (o : Ordinal.{u}) (v : G.Pos), v ∈ G.attr i → G.rank i v = o →
      v ∈ G.attrUntil i Stop {w | w ∈ Stop ∧ w ∈ G.attr i ∧ G.rank i w ≤ o} from
    key _ v h rfl
  intro o
  induction o using WellFoundedLT.induction with
  | ind o IH =>
    intro v hv hvo
    by_cases hS : v ∈ Stop
    · exact G.subset_attrUntil i Stop _ ⟨hS, hv, hvo.le⟩
    · -- targets of smaller rank are targets of rank `≤ o`
      have hmono : ∀ w, w ∈ G.attr i → G.rank i w < o →
          w ∈ G.attrUntil i Stop {w | w ∈ Stop ∧ w ∈ G.attr i ∧ G.rank i w ≤ o} := by
        intro w hw hlt
        refine G.attrUntil_mono_target i Stop ?_ (IH _ hlt w hw rfl)
        rintro x ⟨hx1, hx2, hx3⟩
        exact ⟨hx1, hx2, hx3.trans hlt.le⟩
      refine G.cpre_diff_subset_attrUntil i Stop _ ⟨?_, hS⟩
      rcases G.rank_descent hv with ⟨ho, w, hw, hwA, hlt⟩ | ⟨ho, hall⟩
      · exact Or.inl ⟨ho, w, hw, hmono w hwA (hvo ▸ hlt)⟩
      · exact Or.inr ⟨ho, fun w hw => hmono w (hall w hw).1 (hvo ▸ (hall w hw).2)⟩

/-- Moves out of positions not in `Stop`. -/
def FreeMove (Stop : Set G.Pos) (x y : G.Pos) : Prop := x ∉ Stop ∧ G.Move x y

/-- The targets of an attractor avoiding `Stop` can be taken among the positions reachable
by moves out of positions not in `Stop`. -/
theorem attrUntil_restrict_reach (i : Player) {Stop T : Set G.Pos} {x : G.Pos}
    (hx : x ∈ G.attrUntil i Stop T) :
    x ∈ G.attrUntil i Stop (T ∩ {y | Relation.ReflTransGen (G.FreeMove Stop) x y}) := by
  have key : G.attrUntil i Stop T ⊆
      {x | x ∈ G.attrUntil i Stop (T ∩ {y | Relation.ReflTransGen (G.FreeMove Stop) x y})} := by
    apply G.attrUntil_induction i
    · intro y hy
      exact G.subset_attrUntil i Stop _ ⟨hy, Relation.ReflTransGen.refl⟩
    · rintro y ⟨hy, hS⟩
      -- targets reachable from a successor are reachable from `y`
      have hmono : ∀ y', G.Move y y' →
          G.attrUntil i Stop (T ∩ {z | Relation.ReflTransGen (G.FreeMove Stop) y' z}) ⊆
          G.attrUntil i Stop (T ∩ {z | Relation.ReflTransGen (G.FreeMove Stop) y z}) := by
        intro y' hmv
        apply G.attrUntil_mono_target i Stop
        rintro z ⟨hz, hr⟩
        exact ⟨hz, Relation.ReflTransGen.head ⟨hS, hmv⟩ hr⟩
      refine G.cpre_diff_subset_attrUntil i Stop _ ⟨?_, hS⟩
      rcases hy with ⟨ho, y', hmv, hy'⟩ | ⟨ho, hall⟩
      · exact Or.inl ⟨ho, y', hmv, hmono y' hmv hy'.1⟩
      · exact Or.inr ⟨ho, fun y' hmv => hmono y' hmv (hall y' hmv).1⟩
  exact key hx

/-- **Transfer along a simulation.** Let `Z` relate positions of `G` and `H` so that, away from
`Stop`, related positions have the same owner and their moves match in both directions. If `x`
is in the `G`-attractor to `T` avoiding `Stop`, and positions related to targets are winning in
`H`, then every position related to `x` is winning in `H`. -/
theorem attrUntil_transfer {G : Arena.{u}} {H : Arena.{v}} {i : Player} {Stop T : Set G.Pos}
    {Z : G.Pos → H.Pos → Prop}
    (howner : ∀ x y, Z x y → x ∉ Stop → G.owner x = H.owner y)
    (hforth : ∀ x y, Z x y → x ∉ Stop → ∀ x', G.Move x x' → ∃ y', H.Move y y' ∧ Z x' y')
    (hback : ∀ x y, Z x y → x ∉ Stop → ∀ y', H.Move y y' → ∃ x', G.Move x x' ∧ Z x' y')
    (hT : ∀ x y, Z x y → x ∈ T → y ∈ H.attr i) :
    ∀ x y, Z x y → x ∈ G.attrUntil i Stop T → y ∈ H.attr i := by
  intro x y hZ hx
  have key : G.attrUntil i Stop T ⊆ {x | ∀ y, Z x y → y ∈ H.attr i} := by
    apply G.attrUntil_induction i
    · exact fun x hx y hZ => hT x y hZ hx
    · rintro x ⟨hx, hS⟩ y hZ
      have ho := howner x y hZ hS
      rw [H.mem_attr_iff]
      rcases hx with ⟨hxo, x', hmv, hx'⟩ | ⟨hxo, hall⟩
      · obtain ⟨y', hmv', hZ'⟩ := hforth x y hZ hS x' hmv
        exact Or.inl ⟨ho ▸ hxo, y', hmv', hx'.1 y' hZ'⟩
      · refine Or.inr ⟨ho ▸ hxo, fun y' hmv' => ?_⟩
        obtain ⟨x', hmv, hZ'⟩ := hback x y hZ hS y' hmv'
        exact (hall x' hmv).1 y' hZ'
  exact key hx y hZ

/-- The attractor is the attractor to the empty set that never stops. -/
theorem attr_subset_attrUntil (i : Player) : G.attr i ⊆ G.attrUntil i ∅ ∅ := by
  intro v hv
  have := G.mem_attrUntil_of_mem_attr (∅ : Set G.Pos) hv
  simpa using this

/-- **Transfer along a bisimulation.** -/
theorem attr_transfer {G : Arena.{u}} {H : Arena.{v}} {i : Player} {Z : G.Pos → H.Pos → Prop}
    (howner : ∀ x y, Z x y → G.owner x = H.owner y)
    (hforth : ∀ x y, Z x y → ∀ x', G.Move x x' → ∃ y', H.Move y y' ∧ Z x' y')
    (hback : ∀ x y, Z x y → ∀ y', H.Move y y' → ∃ x', G.Move x x' ∧ Z x' y') :
    ∀ x y, Z x y → x ∈ G.attr i → y ∈ H.attr i := by
  intro x y hZ hx
  refine attrUntil_transfer (Stop := ∅) (T := ∅) (fun x y h _ => howner x y h)
    (fun x y h _ => hforth x y h) (fun x y h _ => hback x y h) (fun _ _ _ h => absurd h id)
    x y hZ (G.attr_subset_attrUntil i hx)

end Arena

end Dissertation
