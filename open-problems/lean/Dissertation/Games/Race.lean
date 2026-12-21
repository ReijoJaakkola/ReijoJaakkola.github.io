import Dissertation.Games.Reachability

/-!
# Racing two reachability games

Manuscript 010 (*Determined representations over finite structures*), paragraph "Interleaved
reachability games". Two component games are played in alternation. In component `false` the
players keep their roles; in component `true` the roles are reversed. A Verifier-winning terminal
of component `false` wins the race for the new Verifier, a Verifier-winning terminal of component
`true` wins it for the new Falsifier, and any other terminal deactivates its component.

Both components live on one type of positions `P`, with owners `own k` and moves `mv k`. Terminals
are dead ends owned by the loser, as in `Reachability.lean`. A component that loops (for instance
at a free claim, which `Basic.lean` encodes as a self-loop) keeps taking its turns; the
manuscript deactivates it instead. This changes no winner below.

* `race_wins`: if component `k` is Verifier-winning and component `!k` is not, the player who
  profits from component `k` wins the race (the manuscript's two cases at once).

The file also proves general facts about attractors: no position is won by both players
(`not_mem_attr_opp`), and a position whose moves all lead to determined positions is determined
(`determined_of_moves`).

**Not yet author-audited** (the definitions `race`, `Player.flipIf`).
-/

universe u

namespace Dissertation

namespace Player

/-- `flipIf b i` is `i` for `b = false` and the opponent of `i` for `b = true`. -/
def flipIf : Bool → Player → Player
  | false, i => i
  | true, i => i.opp

@[simp] theorem flipIf_false (i : Player) : flipIf false i = i := rfl
@[simp] theorem flipIf_true (i : Player) : flipIf true i = i.opp := rfl

theorem flipIf_not_fal (k : Bool) : flipIf (!k) .fal = flipIf k .ver := by cases k <;> rfl

theorem flipIf_not_ver (k : Bool) : flipIf (!k) .ver = (flipIf k .ver).opp := by cases k <;> rfl

theorem flipIf_fal (k : Bool) : flipIf k .fal = (flipIf k .ver).opp := by cases k <;> rfl

theorem ne_opp (i : Player) : i ≠ i.opp := fun h => opp_ne_self i h.symm

theorem eq_or_eq_opp (i j : Player) : j = i ∨ j = i.opp := by
  cases i <;> cases j <;> simp [opp]

end Player

namespace Arena

variable (G : Arena.{u})

/-! ### General facts about attractors -/

/-- **No position is won by both players.** -/
theorem not_mem_attr_opp {i : Player} {v : G.Pos} (h : v ∈ G.attr i) : v ∉ G.attr i.opp := by
  have key : G.attr i ⊆ {v | v ∉ G.attr i.opp} := by
    apply G.attr_induction i
    rintro v (⟨ho, w, hmv, hw, -⟩ | ⟨ho, hall⟩) hv
    · have ho' : G.owner v ≠ i.opp := by rw [ho]; exact Player.ne_opp i
      exact hw ((G.mem_attr_of_owner_ne ho').1 hv w hmv)
    · have ho' : G.owner v = i.opp := Player.eq_opp_of_ne ho
      obtain ⟨w, hmv, hw⟩ := (G.mem_attr_of_owner_eq ho').1 hv
      exact (hall w hmv).1 hw
  exact key h

/-- A position whose moves all lead to positions won by one of the players is itself won by one
of the players. -/
theorem determined_of_moves (i : Player) {v : G.Pos}
    (h : ∀ w, G.Move v w → w ∈ G.attr i ∨ w ∈ G.attr i.opp) :
    v ∈ G.attr i ∨ v ∈ G.attr i.opp := by
  have hdet : ∀ w, G.Move v w → w ∈ G.attr (G.owner v) ∨ w ∈ G.attr (G.owner v).opp := by
    intro w hw
    rcases Player.eq_or_eq_opp i (G.owner v) with ho | ho <;> rw [ho]
    · exact h w hw
    · rw [Player.opp_opp]; exact (h w hw).symm
  have hv : v ∈ G.attr (G.owner v) ∨ v ∈ G.attr (G.owner v).opp := by
    by_cases hex : ∃ w, G.Move v w ∧ w ∈ G.attr (G.owner v)
    · exact Or.inl ((G.mem_attr_of_owner_eq rfl).2 hex)
    · refine Or.inr ((G.mem_attr_of_owner_ne (Player.ne_opp _)).2 fun w hw => ?_)
      rcases hdet w hw with h1 | h1
      · exact absurd ⟨w, hw, h1⟩ hex
      · exact h1
  rcases Player.eq_or_eq_opp i (G.owner v) with ho | ho <;> rw [ho] at hv
  · exact hv
  · rw [Player.opp_opp] at hv; exact hv.symm

/-- At a position with a single move, the attractor is entered iff it is entered at the
successor. -/
theorem mem_attr_of_unique {i : Player} {v v' : G.Pos} (h : ∀ w, G.Move v w ↔ w = v') :
    v ∈ G.attr i ↔ v' ∈ G.attr i := by
  by_cases ho : G.owner v = i
  · rw [G.mem_attr_of_owner_eq ho]
    simp only [h, exists_eq_left]
  · rw [G.mem_attr_of_owner_ne ho]
    simp only [h, forall_eq]

/-- `cpre` at a position with a single move. -/
theorem mem_cpre_of_unique {i : Player} {v v' : G.Pos} {S : Set G.Pos}
    (h : ∀ w, G.Move v w ↔ w = v') : v ∈ G.cpre i S ↔ v' ∈ S := by
  simp only [cpre, Set.mem_setOf_eq, h, exists_eq_left, forall_eq]
  by_cases ho : G.owner v = i <;> simp [ho]

/-- The attractor at a position whose moves are indexed by `β`. -/
theorem mem_attr_iff_of_moves {i : Player} {v : G.Pos} {β : Sort*} (f : β → G.Pos)
    (h : ∀ w, G.Move v w ↔ ∃ b, w = f b) :
    v ∈ G.attr i ↔ (G.owner v = i ∧ ∃ b, f b ∈ G.attr i) ∨ (G.owner v ≠ i ∧ ∀ b, f b ∈ G.attr i) := by
  by_cases ho : G.owner v = i
  · rw [G.mem_attr_of_owner_eq ho]
    simp only [h, ho, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨w, ⟨b, rfl⟩, hw⟩; exact ⟨b, hw⟩
    · rintro ⟨b, hb⟩; exact ⟨_, ⟨b, rfl⟩, hb⟩
  · rw [G.mem_attr_of_owner_ne ho]
    simp only [h, ho, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    constructor
    · intro hall b; exact hall _ ⟨b, rfl⟩
    · rintro hall w ⟨b, rfl⟩; exact hall b

/-- `cpre` at a position whose moves are indexed by `β`. -/
theorem mem_cpre_iff_of_moves {i : Player} {v : G.Pos} {S : Set G.Pos} {β : Sort*}
    (f : β → G.Pos) (h : ∀ w, G.Move v w ↔ ∃ b, w = f b) :
    v ∈ G.cpre i S ↔ (G.owner v = i ∧ ∃ b, f b ∈ S) ∨ (G.owner v ≠ i ∧ ∀ b, f b ∈ S) := by
  simp only [cpre, Set.mem_setOf_eq, h]
  constructor
  · rintro (⟨ho, w, ⟨b, rfl⟩, hw⟩ | ⟨ho, hall⟩)
    · exact Or.inl ⟨ho, b, hw⟩
    · exact Or.inr ⟨ho, fun b => hall _ ⟨b, rfl⟩⟩
  · rintro (⟨ho, b, hb⟩ | ⟨ho, hall⟩)
    · exact Or.inl ⟨ho, _, ⟨b, rfl⟩, hb⟩
    · exact Or.inr ⟨ho, fun w ⟨b, hb⟩ => hb ▸ hall b⟩

end Arena

/-! ### The race -/

section Race

variable {P : Type u} (own : Bool → P → Player) (mv : Bool → P → P → Prop)

/-- Component `k` as an arena. -/
abbrev compArena (k : Bool) : Arena.{u} := ⟨P, own k, mv k⟩

open Classical in
/-- Who moves in the race at `(comps, t)`: component `t` is scheduled. Positions with a single
move (skipping an inactive component, deactivating after a terminal) belong to the Verifier. -/
noncomputable def raceOwner (r : (Bool → Option P) × Bool) : Player :=
  match r.1 r.2 with
  | none => .ver
  | some x =>
    if ∀ y, ¬ mv r.2 x y then
      (if own r.2 x = .fal then Player.flipIf r.2 .fal else .ver)
    else Player.flipIf r.2 (own r.2 x)

/-- The moves of the race. -/
def raceMove (r r' : (Bool → Option P) × Bool) : Prop :=
  match r.1 r.2 with
  | none => r' = (r.1, !r.2)
  | some x =>
    (∃ y, mv r.2 x y ∧ r' = (Function.update r.1 r.2 (some y), !r.2)) ∨
      ((∀ y, ¬ mv r.2 x y) ∧ own r.2 x = .ver ∧ r' = (Function.update r.1 r.2 none, !r.2))

/-- **The race** of the two components. -/
noncomputable abbrev race : Arena.{u} := ⟨(Bool → Option P) × Bool, raceOwner own mv, raceMove own mv⟩

variable {own mv}

theorem race_move_none {comps : Bool → Option P} {t : Bool} (hc : comps t = none)
    (r' : (Bool → Option P) × Bool) : (race own mv).Move (comps, t) r' ↔ r' = (comps, !t) := by
  change raceMove own mv (comps, t) r' ↔ _
  simp only [raceMove, hc]

theorem race_move_some {comps : Bool → Option P} {t : Bool} {x : P} (hc : comps t = some x)
    (r' : (Bool → Option P) × Bool) : (race own mv).Move (comps, t) r' ↔
      ((∃ y, mv t x y ∧ r' = (Function.update comps t (some y), !t)) ∨
        ((∀ y, ¬ mv t x y) ∧ own t x = .ver ∧ r' = (Function.update comps t none, !t))) := by
  change raceMove own mv (comps, t) r' ↔ _
  simp only [raceMove, hc]

theorem race_owner_live {comps : Bool → Option P} {t : Bool} {x : P} (hc : comps t = some x)
    (hd : ¬ ∀ y, ¬ mv t x y) : (race own mv).owner (comps, t) = Player.flipIf t (own t x) := by
  change raceOwner own mv (comps, t) = _
  simp only [raceOwner, hc, if_neg hd]

theorem race_owner_dead {comps : Bool → Option P} {t : Bool} {x : P} (hc : comps t = some x)
    (hd : ∀ y, ¬ mv t x y) (ho : own t x = .fal) :
    (race own mv).owner (comps, t) = Player.flipIf t .fal := by
  change raceOwner own mv (comps, t) = _
  simp only [raceOwner, hc, if_pos hd, ho, ↓reduceIte]

/-- `cpre` of the race when the scheduled component is inactive. -/
theorem race_cpre_none {comps : Bool → Option P} {t : Bool} (hc : comps t = none) {i : Player}
    {X : Set ((race own mv).Pos)} : (comps, t) ∈ (race own mv).cpre i X ↔ (comps, !t) ∈ X :=
  (race own mv).mem_cpre_of_unique (race_move_none hc)

/-- `cpre` of the race at a position of the scheduled component that has moves. -/
theorem race_cpre_live {comps : Bool → Option P} {t : Bool} {x : P} (hc : comps t = some x)
    (hd : ¬ ∀ y, ¬ mv t x y) {i : Player} {X : Set ((race own mv).Pos)} :
    (comps, t) ∈ (race own mv).cpre i X ↔
      (Player.flipIf t (own t x) = i ∧ ∃ y, mv t x y ∧ (Function.update comps t (some y), !t) ∈ X) ∨
      (Player.flipIf t (own t x) ≠ i ∧
        ∀ y, mv t x y → (Function.update comps t (some y), !t) ∈ X) := by
  have hmv : ∀ r', (race own mv).Move (comps, t) r' ↔
      ∃ y : {y // mv t x y}, r' = (Function.update comps t (some y.1), !t) := by
    intro r'
    rw [race_move_some hc]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨hdead, -, -⟩)
      · exact ⟨⟨y, hy⟩, rfl⟩
      · exact absurd hdead hd
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact Or.inl ⟨y, hy, rfl⟩
  rw [(race own mv).mem_cpre_iff_of_moves _ hmv, race_owner_live hc hd]
  simp only [Subtype.exists, Subtype.forall, exists_prop]

/-- `cpre` of the race at a Verifier-winning terminal of the scheduled component. -/
theorem race_cpre_dead_fal {comps : Bool → Option P} {t : Bool} {x : P} (hc : comps t = some x)
    (hd : ∀ y, ¬ mv t x y) (ho : own t x = .fal) {i : Player} {X : Set ((race own mv).Pos)} :
    (comps, t) ∈ (race own mv).cpre i X ↔ i = Player.flipIf t .ver := by
  have hmv : ∀ r', ¬ (race own mv).Move (comps, t) r' := by
    intro r' h
    rcases (race_move_some hc r').1 h with ⟨y, hy, -⟩ | ⟨-, hv, -⟩
    · exact hd y hy
    · rw [ho] at hv; exact absurd hv (by decide)
  have hown : raceOwner own mv (comps, t) = Player.flipIf t .fal := race_owner_dead hc hd ho
  simp only [Arena.cpre, Set.mem_setOf_eq, hown]
  constructor
  · rintro (⟨-, w, hw, -⟩ | ⟨hne, -⟩)
    · exact absurd hw (hmv w)
    · rw [Player.flipIf_fal] at hne
      rcases Player.eq_or_eq_opp (Player.flipIf t .ver) i with h | h
      · exact h
      · exact absurd h.symm hne
  · rintro rfl
    refine Or.inr ⟨?_, fun w hw => absurd hw (hmv w)⟩
    rw [Player.flipIf_fal]
    exact (Player.ne_opp _).symm

/-- `cpre` of the race at a Falsifier-winning terminal of the scheduled component. -/
theorem race_cpre_dead_ver {comps : Bool → Option P} {t : Bool} {x : P} (hc : comps t = some x)
    (hd : ∀ y, ¬ mv t x y) (ho : own t x = .ver) {i : Player} {X : Set ((race own mv).Pos)} :
    (comps, t) ∈ (race own mv).cpre i X ↔ (Function.update comps t none, !t) ∈ X := by
  refine (race own mv).mem_cpre_of_unique fun r' => ?_
  rw [race_move_some hc]
  constructor
  · rintro (⟨y, hy, -⟩ | ⟨-, -, h⟩)
    · exact absurd hy (hd y)
    · exact h
  · intro h
    exact Or.inr ⟨hd, ho, h⟩

/-- **The race argument** (manuscript 010, "Interleaved reachability games", second paragraph).
If component `k` is won by the Verifier from `x` and component `!k` is not won by the Verifier
from its current position, then the player who profits from component `k` (the new Verifier for
`k = false`, the new Falsifier for `k = true`) wins the race. That player follows the attractor
strategy in component `k` and the original Falsifier's survival strategy in component `!k`. -/
theorem race_wins (k : Bool) {x : P} (hx : x ∈ (compArena own mv k).attr .ver) :
    ∀ (comps : Bool → Option P) (t : Bool), comps k = some x →
      (∀ y, comps (!k) = some y → y ∉ (compArena own mv (!k)).attr .ver) →
      (comps, t) ∈ (race own mv).attr (Player.flipIf k .ver) := by
  have hkk : (!k) ≠ k := by cases k <;> decide
  -- the set of positions of component `k` from which the race is won
  let S : Set P := {x | ∀ (comps : Bool → Option P) (t : Bool), comps k = some x →
      (∀ y, comps (!k) = some y → y ∉ (compArena own mv (!k)).attr .ver) →
      (comps, t) ∈ (race own mv).attr (Player.flipIf k .ver)}
  suffices h : (compArena own mv k).attr .ver ⊆ S from h hx
  apply (compArena own mv k).attr_induction .ver
  intro x hx
  -- first the turns of component `k`
  have hk : ∀ comps : Bool → Option P, comps k = some x →
      (∀ y, comps (!k) = some y → y ∉ (compArena own mv (!k)).attr .ver) →
      (comps, k) ∈ (race own mv).attr (Player.flipIf k .ver) := by
    intro comps hck hcnk
    have hsucc : ∀ y, y ∈ S →
        (Function.update comps k (some y), !k) ∈ (race own mv).attr (Player.flipIf k .ver) := by
      intro y hy
      refine hy _ _ (by simp) ?_
      intro y' hy'
      rw [Function.update_of_ne hkk] at hy'
      exact hcnk y' hy'
    rw [← (race own mv).cpre_attr]
    rcases hx with ⟨ho, y, hmv, hy, -⟩ | ⟨ho, hall⟩
    · have hd : ¬ ∀ y, ¬ mv k x y := fun h => h y hmv
      refine (race_cpre_live hck hd).2 (Or.inl ⟨?_, y, hmv, hsucc y hy⟩)
      change own k x = .ver at ho
      rw [ho]
    · have ho' : own k x = .fal := by
        change own k x ≠ .ver at ho
        cases h : own k x
        · exact absurd h ho
        · rfl
      by_cases hd : ∀ y, ¬ mv k x y
      · exact (race_cpre_dead_fal hck hd ho').2 rfl
      · refine (race_cpre_live hck hd).2 (Or.inr ⟨?_, fun y hmv => hsucc y (hall y hmv).1⟩)
        rw [ho', Player.flipIf_fal]
        exact (Player.ne_opp _).symm
  intro comps t hck hcnk
  by_cases htk : t = k
  · subst htk; exact hk comps hck hcnk
  have ht : t = !k := by cases t <;> cases k <;> simp_all
  subst ht
  rw [← (race own mv).cpre_attr]
  cases hc : comps (!k) with
  | none =>
    rw [race_cpre_none hc, Bool.not_not]
    exact hk comps hck hcnk
  | some y =>
    have hy := hcnk y hc
    -- the successors after a move of component `!k`
    have hsucc : ∀ o : Option P, (∀ y', o = some y' → y' ∉ (compArena own mv (!k)).attr .ver) →
        (Function.update comps (!k) o, !!k) ∈ (race own mv).attr (Player.flipIf k .ver) := by
      intro o ho
      rw [Bool.not_not]
      refine hk _ (by rw [Function.update_of_ne hkk.symm]; exact hck) ?_
      intro y' hy'
      rw [Function.update_self] at hy'
      exact ho y' hy'
    by_cases hd : ∀ y', ¬ mv (!k) y y'
    · -- a terminal of component `!k`: it is not Verifier-winning, so it deactivates
      have ho : own (!k) y = .ver := by
        cases h : own (!k) y
        · rfl
        · exact absurd ((compArena own mv (!k)).mem_attr_of_deadEnd hd (by
            change own (!k) y ≠ .ver; rw [h]; decide)) hy
      rw [race_cpre_dead_ver hc hd ho]
      exact hsucc none (fun _ h => by cases h)
    · rw [race_cpre_live hc hd]
      cases h : own (!k) y
      · -- the original Verifier moves in component `!k`: every move avoids its attractor
        refine Or.inr ⟨?_, fun y' hmv => hsucc (some y') fun y'' h' => ?_⟩
        · rw [Player.flipIf_not_ver]
          exact (Player.ne_opp _).symm
        · cases h'
          intro hy'
          exact hy ((compArena own mv (!k)).mem_attr_of_owner_eq (i := .ver) h |>.2 ⟨y', hmv, hy'⟩)
      · -- the original Falsifier moves in component `!k`: it keeps out of the attractor
        have hex : ∃ y', mv (!k) y y' ∧ y' ∉ (compArena own mv (!k)).attr .ver := by
          by_contra hcon
          push Not at hcon
          exact hy (((compArena own mv (!k)).mem_attr_of_owner_ne (i := .ver)
            (by change own (!k) y ≠ .ver; rw [h]; decide)).2 hcon)
        obtain ⟨y', hmv, hy'⟩ := hex
        refine Or.inl ⟨?_, y', hmv, hsucc (some y') fun y'' h' => ?_⟩
        · exact Player.flipIf_not_fal k
        · cases h'; exact hy'

end Race

end Dissertation
