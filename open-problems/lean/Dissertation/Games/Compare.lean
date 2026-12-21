import Dissertation.Games.Stages

/-!
# Comparing ranks in a reachability game (manuscript 012, Lemma `ord:compare`)

For the attractor `W` of player `i`, `rk i v` is the least `a` with `v ∈ cpre (stage a)`. This is
the rank of the manuscript, where terminal positions have rank `0`. `stage a` consists of the
winning positions of rank `< a` (`mem_stage_iff_rk`).

* `SLt u v` is the manuscript's `S(u, v)`: `u` is winning, and `v` is losing or of larger rank.
  `SLe u v` is `L(u, v)`: `u` is winning, and `v` is losing or of rank at least that of `u`.
* `SLt` is the least relation `T`, on a set of positions closed under moves, such that `u ∈ W` and
  `v ∈ cpre_F {v' | u ∈ cpre_V {u' | T u' v'}}` imply `T u v` (`slt_pre`, `slt_least`).
  `SLe u v` holds iff `u ∈ cpre_V {u' | SLt u' v}` (`sle_iff_cpre`). These are the manuscript's
  simultaneous equations, with `L` substituted into `S`.
* Every rank below a realized rank is realized (`exists_rk_eq`). This is the manuscript's "rank
  realization observation".

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace Arena

variable (G : Arena.{u})

/-! ### Controllable predecessors -/

/-- `cpre` depends only on the successors. -/
theorem cpre_of_moves {i : Player} {v : G.Pos} {S S' : Set G.Pos}
    (h : ∀ w, G.Move v w → w ∈ S → w ∈ S') (hv : v ∈ G.cpre i S) : v ∈ G.cpre i S' := by
  rcases hv with ⟨ho, w, hw, hS⟩ | ⟨ho, hall⟩
  · exact Or.inl ⟨ho, w, hw, h w hw hS⟩
  · exact Or.inr ⟨ho, fun w hw => h w hw (hall w hw)⟩

/-- **Duality**: the Falsifier forces `Z` iff the Verifier does not force the complement. -/
theorem mem_cpre_fal_iff {v : G.Pos} {Z : Set G.Pos} :
    v ∈ G.cpre .fal Z ↔ v ∉ G.cpre .ver Zᶜ := by
  unfold cpre
  cases h : G.owner v <;> simp [h]

theorem exists_move_of_cpre_diff {i : Player} {v : G.Pos} {S T : Set G.Pos}
    (hS : v ∈ G.cpre i S) (hT : v ∉ G.cpre i T) : ∃ w, G.Move v w ∧ w ∈ S ∧ w ∉ T := by
  rcases hS with ⟨ho, w, hw, hwS⟩ | ⟨ho, hall⟩
  · exact ⟨w, hw, hwS, fun hwT => hT (Or.inl ⟨ho, w, hw, hwT⟩)⟩
  · by_contra hne
    push Not at hne
    exact hT (Or.inr ⟨ho, fun w hw => hne w hw (hall w hw)⟩)

/-! ### The rank -/

/-- The rank of a position for player `i` (manuscript 012): the least `a` with
`v ∈ cpre (stage a)`. Terminal winning positions have rank `0`. -/
noncomputable def rk (i : Player) (v : G.Pos) : Ordinal.{u} :=
  sInf {a | v ∈ G.cpre i (G.stage i a)}


theorem mem_cpre_rk {i : Player} {v : G.Pos} (h : v ∈ G.attr i) :
    v ∈ G.cpre i (G.stage i (G.rk i v)) := by
  obtain ⟨a, ha, -⟩ := G.exists_exact_stage h
  exact csInf_mem (⟨a, ha⟩ : Set.Nonempty {a | v ∈ G.cpre i (G.stage i a)})

theorem rk_le {i : Player} {v : G.Pos} {a : Ordinal.{u}} (h : v ∈ G.cpre i (G.stage i a)) :
    G.rk i v ≤ a :=
  csInf_le' h

theorem mem_cpre_stage_iff {i : Player} {v : G.Pos} {a : Ordinal.{u}} :
    v ∈ G.cpre i (G.stage i a) ↔ v ∈ G.attr i ∧ G.rk i v ≤ a := by
  constructor
  · intro h
    exact ⟨G.cpre_stage_subset_attr i a h, G.rk_le h⟩
  · rintro ⟨hv, hle⟩
    exact G.cpre_mono i (G.stage_mono i hle) (G.mem_cpre_rk hv)

/-- `stage a` is the set of winning positions of rank `< a`. -/
theorem mem_stage_iff_rk {i : Player} {v : G.Pos} {a : Ordinal.{u}} :
    v ∈ G.stage i a ↔ v ∈ G.attr i ∧ G.rk i v < a := by
  rw [G.mem_stage]
  constructor
  · rintro ⟨b, hb, hv⟩
    obtain ⟨hW, hle⟩ := G.mem_cpre_stage_iff.1 hv
    exact ⟨hW, hle.trans_lt hb⟩
  · rintro ⟨hW, hlt⟩
    exact ⟨_, hlt, G.mem_cpre_rk hW⟩

/-! ### The comparison relations -/

/-- `S(u, v)`: `u` is winning, and `v` is losing or of larger rank. -/
def SLt (u v : G.Pos) : Prop :=
  u ∈ G.attr .ver ∧ (v ∉ G.attr .ver ∨ G.rk .ver u < G.rk .ver v)

/-- `L(u, v)`: `u` is winning, and `v` is losing or of rank at least that of `u`. -/
def SLe (u v : G.Pos) : Prop :=
  u ∈ G.attr .ver ∧ (v ∉ G.attr .ver ∨ G.rk .ver u ≤ G.rk .ver v)

theorem slt_iff_mem_stage {u v : G.Pos} (hv : v ∈ G.attr .ver) :
    G.SLt u v ↔ u ∈ G.stage .ver (G.rk .ver v) := by
  rw [G.mem_stage_iff_rk]
  simp [SLt, hv]

theorem slt_iff_rk {u v : G.Pos} (hu : u ∈ G.attr .ver) (hv : v ∈ G.attr .ver) :
    G.SLt u v ↔ G.rk .ver u < G.rk .ver v := by
  simp [SLt, hu, hv]

theorem sle_iff_rk {u v : G.Pos} (hu : u ∈ G.attr .ver) (hv : v ∈ G.attr .ver) :
    G.SLe u v ↔ G.rk .ver u ≤ G.rk .ver v := by
  simp [SLe, hu, hv]

theorem slt_irrefl (u : G.Pos) : ¬ G.SLt u u := fun h => by
  rcases h.2 with h' | h'
  · exact h' h.1
  · exact lt_irrefl _ h'

theorem not_sle_of_slt {u v : G.Pos} (h : G.SLt u v) : ¬ G.SLe v u := fun h' => by
  rcases h.2 with h1 | h1
  · exact h1 h'.1
  · rcases h'.2 with h2 | h2
    · exact h2 h.1
    · exact absurd h1 (not_lt.2 h2)

theorem sle_of_not_slt {u v : G.Pos} (hv : v ∈ G.attr .ver) (h : ¬ G.SLt u v) : G.SLe v u := by
  refine ⟨hv, ?_⟩
  by_cases hu : u ∈ G.attr .ver
  · exact Or.inr (not_lt.1 fun hlt => h ⟨hu, Or.inr hlt⟩)
  · exact Or.inl hu

/-- **`L` from `S`**: `L(u, v)` iff `u ∈ cpre_V {u' | S(u', v)}`. -/
theorem sle_iff_cpre {u v : G.Pos} : G.SLe u v ↔ u ∈ G.cpre .ver {u' | G.SLt u' v} := by
  by_cases hv : v ∈ G.attr .ver
  · have h : {u' | G.SLt u' v} = G.stage .ver (G.rk .ver v) :=
      Set.ext fun u' => G.slt_iff_mem_stage hv
    rw [h, G.mem_cpre_stage_iff]
    simp [SLe, hv]
  · have h : {u' | G.SLt u' v} = G.attr .ver := Set.ext fun u' => by simp [SLt, hv]
    rw [h, ← G.mem_attr_iff]
    simp [SLe, hv]

/-- **`S` is closed under its operator.** -/
theorem slt_pre {u v : G.Pos} (hu : u ∈ G.attr .ver)
    (hv : v ∈ G.cpre .fal {v' | u ∈ G.cpre .ver {u' | G.SLt u' v'}}) : G.SLt u v := by
  have hsub : {v' | u ∈ G.cpre .ver {u' | G.SLt u' v'}} ⊆ (G.stage .ver (G.rk .ver u))ᶜ := by
    intro v' hv' hmem
    obtain ⟨hW', hlt⟩ := G.mem_stage_iff_rk.1 hmem
    rcases (G.sle_iff_cpre.2 hv').2 with h | h
    · exact h hW'
    · exact absurd h (not_le.2 hlt)
  have h2 := G.mem_cpre_fal_iff.1 (G.cpre_mono .fal hsub hv)
  rw [compl_compl, ← G.stage_succ, G.mem_stage_iff_rk] at h2
  refine ⟨hu, ?_⟩
  by_contra hcon
  push Not at hcon
  exact h2 ⟨hcon.1, Order.lt_succ_iff.2 hcon.2⟩

/-- **`S` is the least relation closed under its operator**, on a set of positions closed under
moves. -/
theorem slt_least (V : Set G.Pos) (hV : ∀ v ∈ V, ∀ w, G.Move v w → w ∈ V)
    (T : G.Pos → G.Pos → Prop)
    (hT : ∀ u ∈ V, ∀ v ∈ V, u ∈ G.attr .ver →
      v ∈ G.cpre .fal {v' | u ∈ G.cpre .ver {u' | T u' v'}} → T u v) :
    ∀ u ∈ V, ∀ v ∈ V, G.SLt u v → T u v := by
  suffices h : ∀ β : Ordinal.{u}, ∀ u ∈ V, G.rk .ver u = β → ∀ v ∈ V, G.SLt u v → T u v from
    fun u hu v hv hs => h _ u hu rfl v hv hs
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro u hu hβ v hv hs
    obtain ⟨hW, hlt⟩ := hs
    refine hT u hu v hv hW ?_
    have hv1 : v ∉ G.cpre .ver (G.stage .ver (G.rk .ver u)) := by
      rw [G.mem_cpre_stage_iff]
      rintro ⟨hvW, hle⟩
      rcases hlt with h | h
      · exact h hvW
      · exact absurd h (not_lt.2 hle)
    have hv2 : v ∈ G.cpre .fal (G.stage .ver (G.rk .ver u))ᶜ := by
      rw [G.mem_cpre_fal_iff, compl_compl]
      exact hv1
    refine G.cpre_of_moves (fun v' hmv hv' => ?_) hv2
    refine G.cpre_of_moves (fun u' hmu hu' => ?_) (G.mem_cpre_rk hW)
    obtain ⟨hu'W, hu'lt⟩ := G.mem_stage_iff_rk.1 hu'
    have hβ' : G.rk .ver u' < β := by
      rw [← hβ]
      exact hu'lt
    refine ih _ hβ' u' (hV u hu u' hmu) rfl v' (hV v hv v' hmv) ⟨hu'W, ?_⟩
    by_cases hv'W : v' ∈ G.attr .ver
    · right
      have : ¬ (G.rk .ver v' < G.rk .ver u) := fun h => hv' (G.mem_stage_iff_rk.2 ⟨hv'W, h⟩)
      exact hu'lt.trans_le (not_lt.1 this)
    · exact Or.inl hv'W

/-! ### Rank realization -/

/-- **Rank realization**: on a set of positions closed under moves, every ordinal below the rank
of a winning position is the rank of a winning position. -/
theorem exists_rk_eq (V : Set G.Pos) (hV : ∀ v ∈ V, ∀ w, G.Move v w → w ∈ V)
    {γ : Ordinal.{u}} :
    ∀ v ∈ V, v ∈ G.attr .ver → γ ≤ G.rk .ver v → ∃ w ∈ V, w ∈ G.attr .ver ∧ G.rk .ver w = γ := by
  suffices h : ∀ β : Ordinal.{u}, ∀ v ∈ V, v ∈ G.attr .ver → G.rk .ver v = β → γ ≤ β →
      ∃ w ∈ V, w ∈ G.attr .ver ∧ G.rk .ver w = γ from
    fun v hv hW hle => h _ v hv hW rfl hle
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro v hv hW hβ hle
    rcases hle.lt_or_eq with hlt | heq
    · have hlt' : γ < G.rk .ver v := by
        rw [hβ]
        exact hlt
      have hn : v ∉ G.cpre .ver (G.stage .ver γ) := fun h =>
        absurd (G.rk_le h) (not_le.2 hlt')
      obtain ⟨w, hmv, hw1, hw2⟩ := G.exists_move_of_cpre_diff (G.mem_cpre_rk hW) hn
      obtain ⟨hwW, hwlt⟩ := G.mem_stage_iff_rk.1 hw1
      have hγw : γ ≤ G.rk .ver w := by
        by_contra hc
        exact hw2 (G.mem_stage_iff_rk.2 ⟨hwW, not_le.1 hc⟩)
      have hwβ : G.rk .ver w < β := by
        rw [← hβ]
        exact hwlt
      exact ih _ hwβ w (hV v hv w hmv) hwW rfl hγw
    · exact ⟨v, hv, hW, hβ.trans heq.symm⟩

end Arena

end Dissertation
