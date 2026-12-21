import Dissertation.SCL.Bounded.Cuts
import Dissertation.Games.Stages
import Dissertation.Games.StrategyRank
import Dissertation.Games.Race
import Mathlib.Tactic.NormNum

/-!
# `CutBackward` (manuscript 012, Lemma `ord:cut`, second half)

The descending-chain sentence `χ = ∀x L∀y(¬(y < x) ∨ ∃x(x = y ∧ C_L))`. At the label with
`x = a`, the Falsifier picks `y`; if `y < x`, the Verifier must move `x` to `y` and return to the
label. A round has six moves.

Stages of the Verifier's attractor are indexed as in `Games/Reachability.lean`: terminal positions
won by the Verifier enter at stage `1`, so the manuscript's rank `r` corresponds to stage `r + 1`.

* `label_mem_stage`: the label position with `x = a` is in stage `6·typein a + 6` (the
  manuscript's bound `k·(γ + 1)`, with `k = 6`).
* `typein_lt_of_label_mem_stage`: if it is in stage `γ`, then `typein a < γ`.
* `root_mem_stage_iff`: for a limit `l`, the root is in stage `l` iff the order type is `< l`.
  The root is in stage `6·β + 1` (`d = 1`), and `β < l` implies `6·β + 1 < l` (`six_mul_add_lt`,
  via `β = ω·q + n`).
* `cutBackward`: if `lSCL ≤ SCL`, the SCL equivalent of the bounded `χ` defines `B_l`.

**Not yet author-audited.**
-/

namespace Dissertation

namespace Bounded

open SCL Ordinal

/-! ### Ordinal arithmetic -/

theorem six_mul_omega0 : (6 : Ordinal) * ω = ω := by
  have := natCast_mul_omega0 (n := 6) (by norm_num)
  simpa using this

/-- Finite left multiplication and finite addition preserve `β < l` for a limit `l`. -/
theorem six_mul_add_lt {l β : Ordinal} (hl : Order.IsSuccLimit l) (hβ : β < l) (k : ℕ) :
    6 * β + k < l := by
  have hd := Ordinal.div_add_mod β ω
  obtain ⟨m, hm⟩ := lt_omega0.1 (mod_lt β omega0_pos.ne')
  have h6 : 6 * β = ω * (β / ω) + ((6 * m : ℕ) : Ordinal) := by
    conv_lhs => rw [← hd, hm, mul_add, ← mul_assoc, six_mul_omega0]
    push_cast
    rfl
  have hq : ω * (β / ω) ≤ β := by
    conv_rhs => rw [← hd]
    exact le_self_add
  have key : ∀ n : ℕ, ω * (β / ω) + n < l := by
    intro n
    induction n with
    | zero => simpa using hq.trans_lt hβ
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
      exact hl.succ_lt ih
  rw [h6, add_assoc, ← Nat.cast_add]
  exact key _

/-! ### Dead ends -/

theorem mem_cpre_of_deadEnd (G : Arena) {i : Player} {v : G.Pos} {S : Set G.Pos}
    (hd : G.DeadEnd v) : v ∈ G.cpre i S ↔ G.owner v ≠ i := by
  constructor
  · rintro (⟨-, w, hw, -⟩ | ⟨hne, -⟩)
    · exact absurd hw (hd w)
    · exact hne
  · intro h
    exact Or.inr ⟨h, fun w hw => absurd hw (hd w)⟩

/-! ### The sentence and its game -/

/-- `χ = ∀x L∀y(¬(y < x) ∨ ∃x(x = y ∧ C_L))`, with `x = 0`, `y = 1` and `L = 0`. -/
def chi : SCL.Formula ordVocab ℕ :=
  .all 0 (.label 0 (.all 1 (.disj (.neg (.rel () ![1, 0])) (.ex 0 (.conj (.eq 0 1) (.claim 0))))))

section Game

variable {A : Type} (r : A → A → Prop)

/-- The evaluation game of `χ` on `(A, r)`. -/
noncomputable abbrev chiG : Arena := arena (ordInterp r) chi

/-- A position of the game of `χ`. The paths: `[]` is `∀x`; `[f]` the label; `[f,f]` is `∀y`;
`[f,f,f]` the disjunction; `[f,f,f,f]` the negation and `[f,f,f,f,f]` its atom (negative
polarity); `[f,f,f,t]` is `∃x`; `[f,f,f,t,f]` the conjunction, `[f,f,f,t,f,f]` the equality and
`[f,f,f,t,f,t]` the claim. -/
def pos (p : List Bool) (s : ℕ → A) (b : Bool) : (chiG r).Pos := ⟨p, s, b⟩

variable (S : Set (chiG r).Pos) (s : ℕ → A)

theorem c0 : pos r [] s true ∈ (chiG r).cpre .ver S ↔
    ∀ a, pos r [false] (Function.update s 0 a) true ∈ S := by
  have h := (chiG r).mem_cpre_iff_of_moves (i := .ver) (v := pos r [] s true) (S := S)
    (fun a => pos r [false] (Function.update s 0 a) true) (fun _ => Iff.rfl)
  have ho : (chiG r).owner (pos r [] s true) = .fal := rfl
  rw [ho] at h
  simpa using h

theorem c1 : pos r [false] s true ∈ (chiG r).cpre .ver S ↔ pos r [false, false] s true ∈ S :=
  (chiG r).mem_cpre_of_unique (i := .ver) (v := pos r [false] s true) (S := S) (fun _ => Iff.rfl)

theorem c2 : pos r [false, false] s true ∈ (chiG r).cpre .ver S ↔
    ∀ b, pos r [false, false, false] (Function.update s 1 b) true ∈ S := by
  have h := (chiG r).mem_cpre_iff_of_moves (i := .ver) (v := pos r [false, false] s true) (S := S)
    (fun b => pos r [false, false, false] (Function.update s 1 b) true) (fun _ => Iff.rfl)
  have ho : (chiG r).owner (pos r [false, false] s true) = .fal := rfl
  rw [ho] at h
  simpa using h

theorem c3 : pos r [false, false, false] s true ∈ (chiG r).cpre .ver S ↔
    pos r [false, false, false, false] s true ∈ S ∨ pos r [false, false, false, true] s true ∈ S := by
  have h := (chiG r).mem_cpre_iff_of_moves (i := .ver) (v := pos r [false, false, false] s true)
    (S := S) (fun b : Bool => pos r [false, false, false, b] s true) (fun _ => Iff.rfl)
  have ho : (chiG r).owner (pos r [false, false, false] s true) = .ver := rfl
  rw [ho] at h
  simpa [Bool.exists_bool] using h

theorem c4 : pos r [false, false, false, false] s true ∈ (chiG r).cpre .ver S ↔
    pos r [false, false, false, false, false] s false ∈ S :=
  (chiG r).mem_cpre_of_unique (i := .ver) (v := pos r [false, false, false, false] s true) (S := S)
    (fun _ => Iff.rfl)

theorem c5 : pos r [false, false, false, false, false] s false ∈ (chiG r).cpre .ver S ↔
    ¬ r (s 1) (s 0) := by
  have hd : (chiG r).DeadEnd (pos r [false, false, false, false, false] s false) := fun _ h => h
  refine (mem_cpre_of_deadEnd (chiG r) (i := .ver) (S := S) hd).trans ?_
  have hsub : chi.subAt [false, false, false, false, false] = some (.rel () ![1, 0]) := rfl
  show SCL.owner (ordInterp r) chi ⟨[false, false, false, false, false], s, false⟩ ≠ .ver ↔ _
  unfold SCL.owner
  rw [hsub]
  by_cases h : r (s 1) (s 0) <;> simp [ordInterp, h]

theorem c6 : pos r [false, false, false, true] s true ∈ (chiG r).cpre .ver S ↔
    ∃ d, pos r [false, false, false, true, false] (Function.update s 0 d) true ∈ S := by
  have h := (chiG r).mem_cpre_iff_of_moves (i := .ver) (v := pos r [false, false, false, true] s true)
    (S := S) (fun d => pos r [false, false, false, true, false] (Function.update s 0 d) true)
    (fun _ => Iff.rfl)
  have ho : (chiG r).owner (pos r [false, false, false, true] s true) = .ver := rfl
  rw [ho] at h
  simpa using h

theorem c7 : pos r [false, false, false, true, false] s true ∈ (chiG r).cpre .ver S ↔
    pos r [false, false, false, true, false, false] s true ∈ S ∧
      pos r [false, false, false, true, false, true] s true ∈ S := by
  have h := (chiG r).mem_cpre_iff_of_moves (i := .ver)
    (v := pos r [false, false, false, true, false] s true) (S := S)
    (fun b : Bool => pos r [false, false, false, true, false, b] s true) (fun _ => Iff.rfl)
  have ho : (chiG r).owner (pos r [false, false, false, true, false] s true) = .fal := rfl
  rw [ho] at h
  simpa [Bool.forall_bool] using h

theorem c8 : pos r [false, false, false, true, false, false] s true ∈ (chiG r).cpre .ver S ↔
    s 0 = s 1 := by
  have hd : (chiG r).DeadEnd (pos r [false, false, false, true, false, false] s true) :=
    fun _ h => h
  refine (mem_cpre_of_deadEnd (chiG r) (i := .ver) (S := S) hd).trans ?_
  have hsub : chi.subAt [false, false, false, true, false, false] = some (.eq 0 1) := rfl
  show SCL.owner (ordInterp r) chi ⟨[false, false, false, true, false, false], s, true⟩ ≠ .ver ↔ _
  unfold SCL.owner
  rw [hsub]
  by_cases h : s 0 = s 1 <;> simp [h]

theorem ref_chi : SCL.ref chi 0 [false, false, false, true, false, true] = some [false] := by
  decide

theorem c9 : pos r [false, false, false, true, false, true] s true ∈ (chiG r).cpre .ver S ↔
    pos r [false] s true ∈ S := by
  refine (chiG r).mem_cpre_of_unique (i := .ver)
    (v := pos r [false, false, false, true, false, true] s true) (S := S) (fun w => ?_)
  show (match SCL.ref chi 0 [false, false, false, true, false, true] with
    | some q => w = ⟨q, s, true⟩
    | none => w = ⟨[false, false, false, true, false, true], s, true⟩) ↔ w = ⟨[false], s, true⟩
  rw [ref_chi]
/-! ### Upper bound -/

variable [IsWellOrder A r]

/-- **Upper bound**: the label position with `x = a` is in stage `6·typein a + 6`. -/
theorem label_mem_stage (a : A) : ∀ s : ℕ → A, s 0 = a →
    pos r [false] s true ∈ (chiG r).stage .ver (6 * typein r a + 6) := by
  induction a using (IsWellOrder.wf (r := r)).induction with
  | _ a ih =>
  intro s hs
  have e6 : (6 : Ordinal) * typein r a + 6 = Order.succ (6 * typein r a + 5) := by
    rw [Order.succ_eq_add_one, add_assoc]; norm_num
  have e5 : (6 : Ordinal) * typein r a + 5 = Order.succ (6 * typein r a + 4) := by
    rw [Order.succ_eq_add_one, add_assoc]; norm_num
  rw [e6, (chiG r).stage_succ, c1, e5, (chiG r).stage_succ, c2]
  intro b
  by_cases hb : r b a
  · -- descent: the Verifier moves `x` to `b` and returns to the label
    have hba : typein r b < typein r a := (typein_lt_typein r).2 hb
    have h1 := ih b hb (Function.update (Function.update s 1 b) 0 b) (by simp)
    have h9 : pos r [false, false, false, true, false, true]
        (Function.update (Function.update s 1 b) 0 b) true ∈
          (chiG r).stage .ver (Order.succ (6 * typein r b + 6)) := by
      rw [(chiG r).stage_succ, c9]
      exact h1
    have h8 : pos r [false, false, false, true, false, false]
        (Function.update (Function.update s 1 b) 0 b) true ∈
          (chiG r).stage .ver (Order.succ (6 * typein r b + 6)) := by
      rw [(chiG r).stage_succ, c8]
      simp
    have h7 : pos r [false, false, false, true, false]
        (Function.update (Function.update s 1 b) 0 b) true ∈
          (chiG r).stage .ver (Order.succ (Order.succ (6 * typein r b + 6))) := by
      rw [(chiG r).stage_succ, c7]
      exact ⟨h8, h9⟩
    have h6 : pos r [false, false, false, true] (Function.update s 1 b) true ∈
        (chiG r).stage .ver (Order.succ (Order.succ (Order.succ (6 * typein r b + 6)))) := by
      rw [(chiG r).stage_succ, c6]
      exact ⟨b, h7⟩
    have h3 : pos r [false, false, false] (Function.update s 1 b) true ∈
        (chiG r).stage .ver
          (Order.succ (Order.succ (Order.succ (Order.succ (6 * typein r b + 6))))) := by
      rw [(chiG r).stage_succ, c3]
      exact Or.inr h6
    refine (chiG r).stage_mono .ver ?_ h3
    have hle : (6 : Ordinal) * typein r b + 6 ≤ 6 * typein r a := by
      rw [← Ordinal.mul_succ]
      exact mul_le_mul_right (Order.succ_le_of_lt hba) 6
    calc Order.succ (Order.succ (Order.succ (Order.succ ((6 : Ordinal) * typein r b + 6))))
        = 6 * typein r b + 6 + 4 := by
          simp only [Order.succ_eq_add_one, add_assoc]; norm_num
      _ ≤ 6 * typein r a + 4 := add_le_add_left hle 4
  · -- no descent: the Verifier wins at the literal `¬(y < x)`
    have e4 : (6 : Ordinal) * typein r a + 4 = Order.succ (6 * typein r a + 3) := by
      rw [Order.succ_eq_add_one, add_assoc]; norm_num
    have e3 : (6 : Ordinal) * typein r a + 3 = Order.succ (6 * typein r a + 2) := by
      rw [Order.succ_eq_add_one, add_assoc]; norm_num
    have e2 : (6 : Ordinal) * typein r a + 2 = Order.succ (6 * typein r a + 1) := by
      rw [Order.succ_eq_add_one, add_assoc]; norm_num
    rw [e4, (chiG r).stage_succ, c3]
    left
    rw [e3, (chiG r).stage_succ, c4, e2, (chiG r).stage_succ, c5]
    simpa [Function.update_apply, hs] using hb

/-- The root is in stage `6·type r + 1`. -/
theorem root_mem_stage (s : ℕ → A) :
    pos r [] s true ∈ (chiG r).stage .ver (Order.succ (6 * type r)) := by
  rw [(chiG r).stage_succ, c0]
  intro a
  refine (chiG r).stage_mono .ver ?_ (label_mem_stage r a (Function.update s 0 a) (by simp))
  rw [← Ordinal.mul_succ]
  exact mul_le_mul_right (Order.succ_le_of_lt (typein_lt_type r a)) 6

/-! ### Lower bound -/

/-- **Lower bound**: if the label position with `x = a` is in stage `γ`, then `typein a < γ`. -/
theorem typein_lt_of_label_mem_stage (γ : Ordinal) : ∀ s : ℕ → A,
    pos r [false] s true ∈ (chiG r).stage .ver γ → typein r (s 0) < γ := by
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
  intro s hs
  obtain ⟨b1, hb1, h1⟩ := (chiG r).mem_stage.1 hs
  rw [c1] at h1
  obtain ⟨b2, hb2, h2⟩ := (chiG r).mem_stage.1 h1
  rw [c2] at h2
  have key : ∀ c, r c (s 0) → typein r c < b1 := by
    intro c hc
    obtain ⟨b3, hb3, h3⟩ := (chiG r).mem_stage.1 (h2 c)
    rw [c3] at h3
    rcases h3 with h4 | h6
    · obtain ⟨b4, -, h4'⟩ := (chiG r).mem_stage.1 h4
      rw [c4] at h4'
      obtain ⟨b5, -, h5⟩ := (chiG r).mem_stage.1 h4'
      rw [c5] at h5
      simp at h5
      exact absurd hc h5
    · obtain ⟨b4, hb4, h6'⟩ := (chiG r).mem_stage.1 h6
      rw [c6] at h6'
      obtain ⟨d, h7⟩ := h6'
      obtain ⟨b5, hb5, h7'⟩ := (chiG r).mem_stage.1 h7
      rw [c7] at h7'
      obtain ⟨h8, h9⟩ := h7'
      obtain ⟨b6, -, h8'⟩ := (chiG r).mem_stage.1 h8
      rw [c8] at h8'
      simp at h8'
      obtain ⟨b7, hb7, h9'⟩ := (chiG r).mem_stage.1 h9
      rw [c9] at h9'
      have hlt : b7 < b1 := hb7.trans (hb5.trans (hb4.trans (hb3.trans hb2)))
      have := ih b7 (hlt.trans hb1) _ h9'
      simp only [Function.update_self] at this
      rw [h8'] at this
      exact this.trans hlt
  have hle : typein r (s 0) ≤ b1 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : b1 < type r := hlt.trans (typein_lt_type r (s 0))
    have he := typein_enum r hlt'
    generalize enum r ⟨b1, hlt'⟩ = c at he
    have hc : r c (s 0) := (typein_lt_typein r).1 (by rw [he]; exact hlt)
    have := key c hc
    rw [he] at this
    exact lt_irrefl _ this
  exact hle.trans_lt hb1

/-- **The root at a limit stage.** -/
theorem root_mem_stage_iff {l : Ordinal} (hl : Order.IsSuccLimit l) (s : ℕ → A) :
    pos r [] s true ∈ (chiG r).stage .ver l ↔ type r < l := by
  constructor
  · intro h
    obtain ⟨b, hb, h0⟩ := (chiG r).mem_stage.1 h
    rw [c0] at h0
    have key : ∀ a, typein r a < b := fun a => by
      have := typein_lt_of_label_mem_stage r b _ (h0 a)
      simpa using this
    have hle : type r ≤ b := by
      by_contra hlt
      rw [not_le] at hlt
      have he := typein_enum r hlt
      generalize enum r ⟨b, hlt⟩ = c at he
      have := key c
      rw [he] at this
      exact lt_irrefl _ this
    exact hle.trans_lt hb
  · intro h
    have h1 := six_mul_add_lt hl h 1
    rw [Nat.cast_one, ← Order.succ_eq_add_one] at h1
    exact (chiG r).stage_mono .ver h1.le (root_mem_stage r s)

end Game

/-- **Lemma `ord:cut`, second half.** -/
theorem cutBackward : CutBackward := by
  intro l hl hb
  obtain ⟨ψ, hψ⟩ := hb ordVocab chi
  refine ⟨ψ, fun A _ r _ s => ?_⟩
  rw [← hψ A (ordInterp r) s, HoldsLT]
  exact Arena.rankLT_iff_mem_stage.trans (root_mem_stage_iff r hl s)

end Bounded

end Dissertation
