import Dissertation.Games.Stages
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Ranks of strategies

Dissertation §4.1.1 (printed pp. 86–88) and slide 13 of `BoundednessInSCL.pdf`.

For a strategy `σ` of player `i` and a position `v`, `T(σ)` is the tree of finite plays from `v`
in which `i` follows `σ`. Here a node is the list of positions of a play, most recent first, so
the root is `[v]` and the children of `w` are the lists `x :: w` with `x` a move from the last
position of `w` that `σ` allows. If `σ` is winning, the tree is well-founded and its rank is
`Acc.rank`: a leaf has rank `0`, any other node the supremum of `rank y + 1` over its children
(p. 86). `rank_i(𝒢, v)` is the least rank of a winning strategy of `i` from `v`, or `∞` (p. 87).

* `Arena.RankLT i v α`: `rank_i(𝒢, v) < α`, i.e. some winning strategy of `i` from `v` has rank
  `< α`. This is the notion of slides 13–14, with terminal rank `0` as in Proposition 4.3.
* `Arena.rankLT_iff_mem_stage`: `RankLT i v α ↔ v ∈ stage i α`. So the stage index of
  `Reachability.lean` is the strategy rank plus one.

**Not yet author-audited** (`Strategy.Child`, `RankLT`). As in `Reachability.lean`, strategies
are positional (the dissertation's strategies are functions `V_i → V`).
-/

universe u

namespace Dissertation

namespace Arena

variable {G : Arena.{u}} {i : Player}

/-- `x` is a move from `u` that is allowed when `i` follows `σ`. -/
def Strategy.StepTo (σ : G.Strategy i) (u x : G.Pos) : Prop :=
  G.Move u x ∧ (G.owner u = i → x = σ.next u)

/-- The child relation of the tree `T(σ)` of plays in which `i` follows `σ`: the child `w'` of
the node `w` extends the play `w` (most recent position first) by one allowed move. -/
def Strategy.Child (σ : G.Strategy i) (w' w : List G.Pos) : Prop :=
  ∃ u x, w.head? = some u ∧ σ.StepTo u x ∧ w' = x :: w

variable (G)

/-- `rank_i(𝒢, v) < α` (pp. 86–87, slides 13–14): some winning strategy `σ` of `i` from `v` has a
play tree `T(σ)` (rooted at the play `[v]`) of rank `< α`. -/
def RankLT (i : Player) (v : G.Pos) (α : Ordinal.{u}) : Prop :=
  ∃ σ : G.Strategy i, G.IsWinning i σ v ∧ ∃ h : Acc σ.Child [v], h.rank < α

variable {G}

theorem Strategy.step_iff_stepTo (σ : G.Strategy i) (f : ℕ → G.Pos) (k : ℕ) :
    σ.Step f k ↔ σ.StepTo (f k) (f (k + 1)) := Iff.rfl

/-- A node of `T(σ)` is a finite play from `v` in which `i` follows `σ`. -/
theorem exists_walk_of_reach {σ : G.Strategy i} {v : G.Pos} {w : List G.Pos}
    (h : Relation.ReflTransGen (fun a b => σ.Child b a) [v] w) :
    ∃ (n : ℕ) (f : ℕ → G.Pos), f 0 = v ∧ (∀ k < n, σ.Step f k) ∧ w.head? = some (f n) := by
  induction h with
  | refl => exact ⟨0, fun _ => v, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), rfl⟩
  | tail _ hc ih =>
    obtain ⟨n, f, hf0, hsteps, hhead⟩ := ih
    obtain ⟨u, x, hu, hs, rfl⟩ := hc
    rw [hhead, Option.some.injEq] at hu
    subst hu
    refine ⟨n + 1, fun k => if k ≤ n then f k else x, by simpa using hf0, ?_, by simp⟩
    intro k hk
    rw [Strategy.step_iff_stepTo]
    by_cases hkn : k < n
    · have h1 : k ≤ n := hkn.le
      have h2 : k + 1 ≤ n := hkn
      simp only [h1, h2, ite_true]
      exact hsteps k hkn
    · have hk' : k = n := by omega
      subst hk'
      simpa using hs

/-- The rank-decreasing strategy: an allowed move from a position of the attractor stays in the
attractor and lowers the stage index. -/
theorem attrStrategy_stepTo {u x : G.Pos} (hu : u ∈ G.attr i)
    (hs : (G.attrStrategy i).StepTo u x) : x ∈ G.attr i ∧ G.rank i x < G.rank i u := by
  by_cases ho : G.owner u = i
  · have hnext := hs.2 ho
    have h : u ∈ G.attr i ∧ G.owner u = i := ⟨hu, ho⟩
    simp only [attrStrategy, dite_eq_left h] at hnext
    rw [hnext]
    exact (Classical.choose_spec (G.exists_descent_move h.1 h.2)).2
  · exact G.descent_of_ne hu ho _ hs.1

/-- The rank of the tree of a winning strategy bounds the stage: the root of a tree of rank
`r` lies in stage `r + 1`. -/
theorem mem_stage_of_rankLT {v : G.Pos} {α : Ordinal.{u}} (h : G.RankLT i v α) :
    v ∈ G.stage i α := by
  obtain ⟨σ, ⟨_, hsurv⟩, hacc, hlt⟩ := h
  have key : ∀ (w : List G.Pos) (hw : Acc σ.Child w),
      Relation.ReflTransGen (fun a b => σ.Child b a) [v] w →
      ∀ u, w.head? = some u → u ∈ G.stage i (Order.succ hw.rank) := by
    intro w hw
    induction hw with
    | intro w hacc' ih =>
      intro hreach u hu
      have hR : (Acc.intro w hacc').rank = ⨆ b : { b // σ.Child b w },
          Order.succ (hacc' b.1 b.2).rank := Acc.rank_eq _
      -- every allowed move leads into the stage given by the rank
      have hchild : ∀ x, σ.StepTo u x → x ∈ G.stage i (Acc.intro w hacc').rank := by
        intro x hs
        have hc : σ.Child (x :: w) w := ⟨u, x, hu, hs, rfl⟩
        have hx := ih (x :: w) hc (hreach.tail hc) x rfl
        refine G.stage_mono i ?_ hx
        rw [Order.succ_le_iff]
        exact Acc.rank_lt_of_rel (Acc.intro w hacc') hc
      refine G.cpre_stage_subset i (Order.lt_succ _) ?_
      by_cases ho : G.owner u = i
      · -- `u` is not a dead end: a play ending there would be lost by `i`
        have hnd : ¬ G.DeadEnd u := by
          intro hd
          obtain ⟨n, f, hf0, hsteps, hhead⟩ := exists_walk_of_reach hreach
          rw [hu, Option.some.injEq] at hhead
          subst hhead
          exact hsurv f n hf0 hsteps hd ho
        have hmv := σ.legal u ho hnd
        exact Or.inl ⟨ho, σ.next u, hmv, hchild _ ⟨hmv, fun _ => rfl⟩⟩
      · exact Or.inr ⟨ho, fun x hmv => hchild x ⟨hmv, fun h => absurd h ho⟩⟩
  have hv := key [v] hacc Relation.ReflTransGen.refl v rfl
  exact G.stage_mono i (Order.succ_le_of_lt hlt) hv

/-- The tree of the rank-decreasing strategy is well-founded below positions of the attractor. -/
theorem acc_attrStrategy :
    ∀ (o : Ordinal.{u}) (u : G.Pos), u ∈ G.attr i → G.rank i u = o →
      ∀ w : List G.Pos, w.head? = some u → Acc (G.attrStrategy i).Child w := by
  intro o
  induction o using WellFoundedLT.induction with
  | ind o IH =>
    intro u hu hro w hw
    refine Acc.intro w fun y hy => ?_
    obtain ⟨u', x, hu', hs, rfl⟩ := hy
    rw [hw, Option.some.injEq] at hu'
    subst hu'
    obtain ⟨hx, hlt⟩ := attrStrategy_stepTo hu hs
    exact IH _ (hro ▸ hlt) x hx rfl (x :: w) rfl

/-- The tree of the rank-decreasing strategy below a position `u` of the attractor has rank less
than the stage index of `u`. -/
theorem rank_attrStrategy_lt :
    ∀ (w : List G.Pos) (hw : Acc (G.attrStrategy i).Child w) (u : G.Pos), w.head? = some u →
      u ∈ G.attr i → hw.rank < G.rank i u := by
  intro w hw
  induction hw with
  | intro w hacc' ih =>
    intro u hu humem
    rw [Acc.rank_eq]
    -- the bound for one child
    have hone : ∀ y (hy : (G.attrStrategy i).Child y w),
        ∃ x, (G.attrStrategy i).StepTo u x ∧ x ∈ G.attr i ∧
          Order.succ (hacc' y hy).rank ≤ G.rank i x := by
      intro y hy
      obtain ⟨u', x, hu', hs, rfl⟩ := hy
      rw [hu, Option.some.injEq] at hu'
      subst hu'
      have hx := (attrStrategy_stepTo humem hs).1
      exact ⟨x, hs, hx, Order.succ_le_of_lt (ih (x :: w) ⟨u, x, hu, hs, rfl⟩ x rfl hx)⟩
    by_cases ho : G.owner u = i
    · -- one child, the chosen descent move
      have h : u ∈ G.attr i ∧ G.owner u = i := ⟨humem, ho⟩
      have hspec := Classical.choose_spec (G.exists_descent_move h.1 h.2)
      have hnext : (G.attrStrategy i).next u = Classical.choose (G.exists_descent_move h.1 h.2) := by
        simp only [attrStrategy, dite_eq_left h]
      refine lt_of_le_of_lt (ciSup_le' fun y => ?_) (hnext ▸ hspec.2.2)
      obtain ⟨x, hs, -, hle⟩ := hone y.1 y.2
      rw [← hs.2 ho]
      exact hle
    · -- every move leads into a common earlier stage
      obtain ⟨b, hb, hub⟩ := G.mem_stage.1 (G.mem_stage_rank humem)
      have hall : ∀ x, G.Move u x → x ∈ G.stage i b := by
        rcases hub with ⟨ho', -⟩ | ⟨-, hall⟩
        · exact absurd ho' ho
        · exact hall
      refine lt_of_le_of_lt (ciSup_le' fun y => ?_) hb
      obtain ⟨x, hs, -, hle⟩ := hone y.1 y.2
      exact hle.trans (G.rank_le_of_mem_stage (hall x hs.1))

/-- A position of stage `α` has a winning strategy of rank `< α`. -/
theorem rankLT_of_mem_stage {v : G.Pos} {α : Ordinal.{u}} (h : v ∈ G.stage i α) :
    G.RankLT i v α := by
  have hv : v ∈ G.stage i α := h
  have hvA : v ∈ G.attr i := G.stage_subset_attr i α h
  have hacc := acc_attrStrategy _ v hvA rfl [v] rfl
  refine ⟨G.attrStrategy i, G.attrStrategy_isWinning hvA, hacc, ?_⟩
  exact lt_of_lt_of_le (rank_attrStrategy_lt [v] hacc v rfl hvA) (G.rank_le_of_mem_stage hv)

/-- **Strategy ranks and stages.** `rank_i(𝒢, v) < α` iff `v` lies in stage `α` of the attractor
of `i`. -/
theorem rankLT_iff_mem_stage {v : G.Pos} {α : Ordinal.{u}} : G.RankLT i v α ↔ v ∈ G.stage i α :=
  ⟨mem_stage_of_rankLT, rankLT_of_mem_stage⟩

theorem RankLT.mono {v : G.Pos} {α β : Ordinal.{u}} (h : G.RankLT i v α) (hαβ : α ≤ β) :
    G.RankLT i v β :=
  rankLT_of_mem_stage (G.stage_mono i hαβ (mem_stage_of_rankLT h))

/-- A winning position has some finite or infinite rank. -/
theorem wins_iff_exists_rankLT {v : G.Pos} : G.Wins i v ↔ ∃ α, G.RankLT i v α := by
  rw [G.wins_iff_mem_attr]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := G.exists_mem_stage h
    exact ⟨a, rankLT_of_mem_stage ha⟩
  · rintro ⟨a, ha⟩
    exact G.stage_subset_attr i a (mem_stage_of_rankLT ha)

end Arena

end Dissertation
