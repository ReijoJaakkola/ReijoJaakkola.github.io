import CQC.Theorem1
import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Embedding a finitely supported TM0 machine into the note's machine format

For a TM0 machine `M₀` over a finite alphabet, supported on a finite set of states `S₀`, and an
input word `w`, `wCode ws` (with `ws` the letter indices of `w`) is the code of a machine of the
note (`Machine (Fin _) (Fin _)`, two-way infinite tape, halting states) that first writes `w` on
the blank tape, returns to the first letter, and then simulates `M₀` step by step (a halt of `M₀`
becomes a move to the single halting state).

`haltsCode_wCode`: the coded machine halts iff `M₀` halts on `w`.
-/

open Turing

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CQC.Embed

variable {Γ₀ Λ₀ : Type} [Inhabited Γ₀] [Inhabited Λ₀] [Fintype Γ₀] [DecidableEq Γ₀]
  [DecidableEq Λ₀] (M₀ : TM0.Machine Γ₀ Λ₀) (S₀ : Finset Λ₀)

/-- Letter indices. -/
noncomputable def gIdx (γ : Γ₀) : ℕ := (Fintype.equivFin Γ₀ γ).1

theorem gIdx_lt (γ : Γ₀) : gIdx γ < Fintype.card Γ₀ := (Fintype.equivFin Γ₀ γ).2

theorem gIdx_injective : Function.Injective (gIdx (Γ₀ := Γ₀)) := by
  intro a b h
  exact (Fintype.equivFin Γ₀).injective (Fin.ext h)

/-- The letter with a given index. -/
noncomputable def gOf (s : ℕ) (hs : s < Fintype.card Γ₀) : Γ₀ := (Fintype.equivFin Γ₀).symm ⟨s, hs⟩

theorem gOf_gIdx (γ : Γ₀) : gOf (gIdx γ) (gIdx_lt γ) = γ := by
  simp [gOf, gIdx]

/-- State indices (`0` outside the support). -/
noncomputable def qIdx (q : Λ₀) : ℕ := if h : q ∈ S₀ then (S₀.equivFin ⟨q, h⟩).1 else 0

theorem qIdx_lt {q : Λ₀} (h : q ∈ S₀) : qIdx S₀ q < S₀.card := by
  unfold qIdx; rw [dif_pos h]; exact (S₀.equivFin ⟨q, h⟩).2

/-- The state with a given index. -/
noncomputable def qOf (q : ℕ) (hq : q < S₀.card) : Λ₀ := (S₀.equivFin.symm ⟨q, hq⟩).1

theorem qOf_qIdx {q : Λ₀} (h : q ∈ S₀) : qOf S₀ (qIdx S₀ q) (qIdx_lt S₀ h) = q := by
  unfold qOf qIdx
  simp only [dif_pos h]
  simp

/-- The transition of the simulating machine at the state with index `q < |S₀|`, reading the
letter with index `s`. -/
noncomputable def uEntry (q s : ℕ) : ℕ × ℕ × ℕ :=
  if hq : q < S₀.card then
    if hs : s < Fintype.card Γ₀ then
      match M₀ (qOf S₀ q hq) (gOf s hs) with
      | none => (S₀.card, s, 1)
      | some (q', TM0.Stmt.move Dir.left) => (qIdx S₀ q', s, 0)
      | some (q', TM0.Stmt.move Dir.right) => (qIdx S₀ q', s, 2)
      | some (q', TM0.Stmt.write γ') => (qIdx S₀ q', gIdx γ', 1)
    else (0, 0, 1)
  else (0, 0, 1)

/-- The transition table of the wrapper machine for the input word with letter indices `ws`:
states `< |S₀|` simulate `M₀`, state `|S₀|` halts, then `|ws|` writing states and `|ws|` return
states. -/
noncomputable def wEntry (ws : List ℕ) (q s : ℕ) : ℕ × ℕ × ℕ :=
  if q < S₀.card then uEntry M₀ S₀ q s
  else if q = S₀.card then (S₀.card, s, 1)
  else if q < S₀.card + 1 + ws.length then
    ((if q + 1 < S₀.card + 1 + ws.length then q + 1 else S₀.card + 1 + ws.length),
      ws.getD (q - (S₀.card + 1)) 0, 2)
  else ((if q + 1 < S₀.card + 1 + 2 * ws.length then q + 1 else qIdx S₀ default), s, 0)

/-- The code of the wrapper machine. -/
noncomputable def wCode (ws : List ℕ) : MCode :=
  (S₀.card + 2 * ws.length, Fintype.card Γ₀ - 1, gIdx (default : Γ₀),
    (if ws = [] then qIdx S₀ default else S₀.card + 1),
    List.replicate S₀.card false ++ [true],
    (List.range ((S₀.card + 1 + 2 * ws.length) * (Fintype.card Γ₀ - 1 + 1))).map
      (fun j => wEntry M₀ S₀ ws (j / (Fintype.card Γ₀ - 1 + 1)) (j % (Fintype.card Γ₀ - 1 + 1))))

/-! ### The decoded machine -/

section Decoded

variable (ws : List ℕ)

theorem card_pos : 0 < Fintype.card Γ₀ := Fintype.card_pos

theorem G1_eq : Fintype.card Γ₀ - 1 + 1 = Fintype.card Γ₀ := Nat.sub_add_cancel (card_pos)

theorem delta_entry (q : Fin ((wCode M₀ S₀ ws).1 + 1)) (a : Fin ((wCode M₀ S₀ ws).2.1 + 1)) :
    (wCode M₀ S₀ ws).2.2.2.2.2.getD (q.1 * ((wCode M₀ S₀ ws).2.1 + 1) + a.1) (0, 0, 1) =
      wEntry M₀ S₀ ws q.1 a.1 := by
  have hq : q.1 < S₀.card + 1 + 2 * ws.length := by
    have := q.2; simp only [wCode] at this; omega
  have ha : a.1 < Fintype.card Γ₀ - 1 + 1 := a.2
  simp only [wCode]
  have hidx : q.1 * (Fintype.card Γ₀ - 1 + 1) + a.1 <
      (S₀.card + 1 + 2 * ws.length) * (Fintype.card Γ₀ - 1 + 1) := by
    calc q.1 * (Fintype.card Γ₀ - 1 + 1) + a.1 < (q.1 + 1) * (Fintype.card Γ₀ - 1 + 1) := by
          rw [add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hq
  rw [List.getD_eq_getElem _ _ (by simpa using hidx)]
  simp only [List.getElem_map, List.getElem_range]
  congr 1
  · exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [add_mul, one_mul, mul_comm]; omega)
  · rw [Nat.mul_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt ha

theorem halting_iff (q : Fin ((wCode M₀ S₀ ws).1 + 1)) :
    (wCode M₀ S₀ ws).decode.halting q = true ↔ q.1 = S₀.card := by
  show (List.replicate S₀.card false ++ [true]).getD q.1 false = true ↔ q.1 = S₀.card
  rcases lt_trichotomy q.1 S₀.card with h | h | h
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using h)]
    simp [h.ne]
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [h.ne']

/-- The value of the decoded transition. -/
theorem delta_val (q : Fin ((wCode M₀ S₀ ws).1 + 1)) (a : Fin ((wCode M₀ S₀ ws).2.1 + 1)) :
    ((wCode M₀ S₀ ws).decode.delta q a).1.1 =
        (wEntry M₀ S₀ ws q.1 a.1).1 % ((wCode M₀ S₀ ws).1 + 1) ∧
      ((wCode M₀ S₀ ws).decode.delta q a).2.1.1 =
        (wEntry M₀ S₀ ws q.1 a.1).2.1 % ((wCode M₀ S₀ ws).2.1 + 1) ∧
      ((wCode M₀ S₀ ws).decode.delta q a).2.2 = moveOf (wEntry M₀ S₀ ws q.1 a.1).2.2 := by
  have h := delta_entry M₀ S₀ ws q a
  simp only [MCode.decode]
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

theorem moveOf_toInt_two : (moveOf 2).toInt = 1 := rfl
theorem moveOf_toInt_zero : (moveOf 0).toInt = -1 := rfl
theorem moveOf_toInt_one : (moveOf 1).toInt = 0 := rfl

theorem gIdx_default_lt : gIdx (default : Γ₀) < (wCode M₀ S₀ ws).2.1 + 1 := by
  show gIdx (default : Γ₀) < Fintype.card Γ₀ - 1 + 1
  rw [G1_eq]; exact gIdx_lt _

theorem blank_val : ((wCode M₀ S₀ ws).decode.blank).1 = gIdx (default : Γ₀) :=
  Nat.mod_eq_of_lt (gIdx_default_lt M₀ S₀ ws)

theorem qIdx_default_lt : qIdx S₀ (default : Λ₀) < (wCode M₀ S₀ ws).1 + 1 := by
  show qIdx S₀ (default : Λ₀) < S₀.card + 2 * ws.length + 1
  unfold qIdx
  split_ifs with h
  · have := (S₀.equivFin ⟨default, h⟩).2; omega
  · omega

/-- **The writing phase.** -/
theorem run_write (hws : ∀ s ∈ ws, s < Fintype.card Γ₀) (hk : ws ≠ []) :
    ∀ t ≤ ws.length, ((wCode M₀ S₀ ws).decode.run t).pos = t ∧
      ((wCode M₀ S₀ ws).decode.run t).state.1 =
        (if t < ws.length then S₀.card + 1 + t else S₀.card + 1 + ws.length) ∧
      ∀ x : ℤ, (((wCode M₀ S₀ ws).decode.run t).tape x).1 =
        if 0 ≤ x ∧ x < t then ws.getD x.toNat 0 else gIdx (default : Γ₀) := by
  have hkpos : 0 < ws.length := List.length_pos_iff.mpr hk
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨rfl, ?_, ?_⟩
    · show (if ws = [] then qIdx S₀ default else S₀.card + 1) % (S₀.card + 2 * ws.length + 1) = _
      rw [if_neg hk, if_pos hkpos, Nat.mod_eq_of_lt (by omega)]
    · intro x
      show ((wCode M₀ S₀ ws).decode.blank).1 = _
      rw [blank_val]
      simp
  | succ t ih =>
    intro ht
    obtain ⟨hp, hs, htape⟩ := ih (by omega)
    have htl : t < ws.length := by omega
    rw [if_pos htl] at hs
    set c := (wCode M₀ S₀ ws).decode.run t with hc
    have hnh : (wCode M₀ S₀ ws).decode.halting c.state = false := by
      cases h : (wCode M₀ S₀ ws).decode.halting c.state
      · rfl
      · have := (halting_iff M₀ S₀ ws c.state).mp h
        omega
    have hent : wEntry M₀ S₀ ws c.state.1 (c.tape c.pos).1 =
        ((if S₀.card + 1 + t + 1 < S₀.card + 1 + ws.length then S₀.card + 1 + t + 1
          else S₀.card + 1 + ws.length), ws.getD t 0, 2) := by
      unfold wEntry
      rw [hs, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show S₀.card + 1 + t - (S₀.card + 1) = t by omega]
    obtain ⟨d1, d2, d3⟩ := delta_val M₀ S₀ ws c.state (c.tape c.pos)
    rw [hent] at d1 d2 d3
    have hrun : (wCode M₀ S₀ ws).decode.run (t + 1) = (wCode M₀ S₀ ws).decode.step c := rfl
    rw [hrun]
    simp only [Machine.step, hnh]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [d3, moveOf_toInt_two, hp]; push_cast; ring
    · rw [d1]
      show _ % (S₀.card + 2 * ws.length + 1) = _
      dsimp only
      split_ifs with h1 h2 h2 <;> first | omega | (rw [Nat.mod_eq_of_lt (by omega)]; try omega)
    · intro x
      by_cases hx : x = c.pos
      · subst hx
        rw [Function.update_self, d2]
        have hlt : ws.getD t 0 < (wCode M₀ S₀ ws).2.1 + 1 := by
          show ws.getD t 0 < Fintype.card Γ₀ - 1 + 1
          rw [G1_eq, List.getD_eq_getElem _ _ htl]
          exact hws _ (List.getElem_mem _)
        rw [Nat.mod_eq_of_lt hlt, hp]
        simp
      · rw [Function.update_of_ne hx, htape x]
        rw [hp] at hx
        have : x ≠ (t : ℤ) := hx
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; constructor <;> omega
        · exfalso; apply h1; constructor <;> omega
        · rfl

/-- **The return phase.** -/
theorem run_return (hws : ∀ s ∈ ws, s < Fintype.card Γ₀) (hk : ws ≠ []) :
    ∀ j ≤ ws.length, ((wCode M₀ S₀ ws).decode.run (ws.length + j)).pos = (ws.length : ℤ) - j ∧
      ((wCode M₀ S₀ ws).decode.run (ws.length + j)).state.1 =
        (if j < ws.length then S₀.card + 1 + ws.length + j else qIdx S₀ default) ∧
      ∀ x : ℤ, (((wCode M₀ S₀ ws).decode.run (ws.length + j)).tape x).1 =
        if 0 ≤ x ∧ x < ws.length then ws.getD x.toNat 0 else gIdx (default : Γ₀) := by
  have hkpos : 0 < ws.length := List.length_pos_iff.mpr hk
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨hp, hs, htape⟩ := run_write M₀ S₀ ws hws hk ws.length le_rfl
    simp only [Nat.add_zero, Nat.cast_zero, sub_zero]
    refine ⟨hp, ?_, htape⟩
    rw [hs, if_neg (lt_irrefl _), if_pos hkpos]
  | succ j ih =>
    intro hj
    obtain ⟨hp, hs, htape⟩ := ih (by omega)
    have hjl : j < ws.length := by omega
    rw [if_pos hjl] at hs
    set c := (wCode M₀ S₀ ws).decode.run (ws.length + j) with hc
    have hnh : (wCode M₀ S₀ ws).decode.halting c.state = false := by
      cases h : (wCode M₀ S₀ ws).decode.halting c.state
      · rfl
      · have := (halting_iff M₀ S₀ ws c.state).mp h
        omega
    have hent : wEntry M₀ S₀ ws c.state.1 (c.tape c.pos).1 =
        ((if S₀.card + 1 + ws.length + j + 1 < S₀.card + 1 + 2 * ws.length then
          S₀.card + 1 + ws.length + j + 1 else qIdx S₀ default), (c.tape c.pos).1, 0) := by
      unfold wEntry
      rw [hs, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨d1, d2, d3⟩ := delta_val M₀ S₀ ws c.state (c.tape c.pos)
    rw [hent] at d1 d2 d3
    have hrun : (wCode M₀ S₀ ws).decode.run (ws.length + (j + 1)) =
        (wCode M₀ S₀ ws).decode.step c := rfl
    rw [hrun]
    simp only [Machine.step, hnh]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsame : ((wCode M₀ S₀ ws).decode.delta c.state (c.tape c.pos)).2.1 = c.tape c.pos := by
      apply Fin.ext
      rw [d2]
      exact Nat.mod_eq_of_lt (c.tape c.pos).2
    refine ⟨?_, ?_, ?_⟩
    · rw [d3, moveOf_toInt_zero, hp]; push_cast; ring
    · rw [d1]
      show _ % (S₀.card + 2 * ws.length + 1) = _
      dsimp only
      have hq := qIdx_default_lt M₀ S₀ ws
      simp only [wCode] at hq
      split_ifs with h1 h2 h2 <;> first | omega | (rw [Nat.mod_eq_of_lt (by omega)]; try omega)
    · intro x
      rw [hsame, Function.update_eq_self]
      exact htape x

/-- **After the prefix**: blank tape with the word, head on its first letter, in the start state
of the simulation; no halting state before. -/
theorem run_prefix (hws : ∀ s ∈ ws, s < Fintype.card Γ₀) :
    (((wCode M₀ S₀ ws).decode.run (2 * ws.length)).pos = 0 ∧
      ((wCode M₀ S₀ ws).decode.run (2 * ws.length)).state.1 = qIdx S₀ default ∧
      ∀ x : ℤ, (((wCode M₀ S₀ ws).decode.run (2 * ws.length)).tape x).1 =
        if 0 ≤ x ∧ x < ws.length then ws.getD x.toNat 0 else gIdx (default : Γ₀)) ∧
    ∀ t < 2 * ws.length, S₀.card < ((wCode M₀ S₀ ws).decode.run t).state.1 := by
  by_cases hk : ws = []
  · subst hk
    refine ⟨⟨rfl, ?_, ?_⟩, fun t ht => by simp at ht⟩
    · show (if ([] : List ℕ) = [] then qIdx S₀ default else S₀.card + 1) %
        (S₀.card + 2 * ([] : List ℕ).length + 1) = _
      rw [if_pos rfl]
      exact Nat.mod_eq_of_lt (qIdx_default_lt M₀ S₀ [])
    · intro x
      show ((wCode M₀ S₀ []).decode.blank).1 = _
      rw [blank_val]
      simp
  · have hkpos : 0 < ws.length := List.length_pos_iff.mpr hk
    refine ⟨?_, ?_⟩
    · obtain ⟨hp, hs, htape⟩ := run_return M₀ S₀ ws hws hk ws.length le_rfl
      rw [show ws.length + ws.length = 2 * ws.length by ring] at hp hs htape
      refine ⟨by rw [hp]; ring, by rw [hs, if_neg (lt_irrefl _)], htape⟩
    · intro t ht
      by_cases h1 : t ≤ ws.length
      · obtain ⟨-, hs, -⟩ := run_write M₀ S₀ ws hws hk t h1
        rw [hs]; split_ifs <;> omega
      · obtain ⟨j, rfl⟩ : ∃ j, t = ws.length + j := ⟨t - ws.length, by omega⟩
        obtain ⟨-, hs, -⟩ := run_return M₀ S₀ ws hws hk j (by omega)
        rw [hs, if_pos (by omega)]
        omega

/-! ### Simulation of `M₀` -/

/-- A TM0 configuration and a configuration of the coded machine agree. -/
def Rel (c : TM0.Cfg Γ₀ Λ₀)
    (p : Cfg (Fin ((wCode M₀ S₀ ws).1 + 1)) (Fin ((wCode M₀ S₀ ws).2.1 + 1))) : Prop :=
  c.q ∈ S₀ ∧ p.state.1 = qIdx S₀ c.q ∧ ∀ i : ℤ, (p.tape (p.pos + i)).1 = gIdx (c.Tape.nth i)

variable {M₀ S₀ ws}

theorem not_halting_of_rel {c : TM0.Cfg Γ₀ Λ₀} {p} (h : Rel M₀ S₀ ws c p) :
    (wCode M₀ S₀ ws).decode.halting p.state = false := by
  cases hh : (wCode M₀ S₀ ws).decode.halting p.state
  · rfl
  · have := (halting_iff M₀ S₀ ws p.state).mp hh
    have := qIdx_lt S₀ h.1
    rw [h.2.1] at *
    omega

theorem entry_of_rel {c : TM0.Cfg Γ₀ Λ₀} {p} (h : Rel M₀ S₀ ws c p) :
    wEntry M₀ S₀ ws p.state.1 (p.tape p.pos).1 = uEntry M₀ S₀ (qIdx S₀ c.q) (gIdx c.Tape.head) ∧
      (p.tape p.pos).1 = gIdx c.Tape.head := by
  have h0 : (p.tape p.pos).1 = gIdx c.Tape.head := by
    have := h.2.2 0
    rwa [add_zero, Tape.nth_zero] at this
  refine ⟨?_, h0⟩
  unfold wEntry
  rw [h.2.1, h0, if_pos (qIdx_lt S₀ h.1)]

theorem uEntry_eq (q : Λ₀) (hq : q ∈ S₀) (γ : Γ₀) :
    uEntry M₀ S₀ (qIdx S₀ q) (gIdx γ) =
      match M₀ q γ with
      | none => (S₀.card, gIdx γ, 1)
      | some (q', TM0.Stmt.move Dir.left) => (qIdx S₀ q', gIdx γ, 0)
      | some (q', TM0.Stmt.move Dir.right) => (qIdx S₀ q', gIdx γ, 2)
      | some (q', TM0.Stmt.write γ') => (qIdx S₀ q', gIdx γ', 1) := by
  unfold uEntry
  rw [dif_pos (qIdx_lt S₀ hq), dif_pos (gIdx_lt γ), qOf_qIdx S₀ hq, gOf_gIdx]

theorem qIdx_lt_code {q : Λ₀} (hq : q ∈ S₀) : qIdx S₀ q < (wCode M₀ S₀ ws).1 + 1 := by
  have := qIdx_lt S₀ hq
  show qIdx S₀ q < S₀.card + 2 * ws.length + 1
  omega

theorem gIdx_lt_code (γ : Γ₀) : gIdx γ < (wCode M₀ S₀ ws).2.1 + 1 := by
  show gIdx γ < Fintype.card Γ₀ - 1 + 1
  rw [G1_eq]; exact gIdx_lt γ

/-- A halting step of `M₀` leads to the halting state. -/
theorem step_rel_none {c : TM0.Cfg Γ₀ Λ₀} {p} (h : Rel M₀ S₀ ws c p) (hs : TM0.step M₀ c = none) :
    ((wCode M₀ S₀ ws).decode.step p).state.1 = S₀.card := by
  obtain ⟨q, T⟩ := c
  have hM : M₀ q T.head = none := by
    simp only [TM0.step, Option.map_eq_none_iff] at hs
    exact hs
  obtain ⟨he, -⟩ := entry_of_rel h
  rw [uEntry_eq q h.1, hM] at he
  obtain ⟨d1, -, -⟩ := delta_val M₀ S₀ ws p.state (p.tape p.pos)
  rw [he] at d1
  simp only [Machine.step, not_halting_of_rel h, Bool.false_eq_true, ↓reduceIte]
  rw [d1]
  show S₀.card % (S₀.card + 2 * ws.length + 1) = S₀.card
  exact Nat.mod_eq_of_lt (by omega)

/-- A step of `M₀` is simulated by one step. -/
theorem step_rel_some (hS : TM0.Supports M₀ ↑S₀) {c c' : TM0.Cfg Γ₀ Λ₀} {p}
    (h : Rel M₀ S₀ ws c p) (hs : TM0.step M₀ c = some c') :
    Rel M₀ S₀ ws c' ((wCode M₀ S₀ ws).decode.step p) := by
  obtain ⟨q, T⟩ := c
  obtain ⟨he, h0⟩ := entry_of_rel h
  rw [uEntry_eq q h.1] at he
  obtain ⟨d1, d2, d3⟩ := delta_val M₀ S₀ ws p.state (p.tape p.pos)
  simp only [Machine.step, not_halting_of_rel h, Bool.false_eq_true, ↓reduceIte]
  simp only [TM0.step] at hs
  cases hM : M₀ q T.head with
  | none => rw [hM] at hs; simp at hs
  | some r =>
    obtain ⟨q', st⟩ := r
    rw [hM] at hs he
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    have hq' : q' ∈ S₀ := hS.2 (show (q', st) ∈ M₀ q T.head by rw [hM]; rfl) h.1
    have hst : ((wCode M₀ S₀ ws).decode.delta p.state (p.tape p.pos)).1.1 = qIdx S₀ q' := by
      rw [d1, he]
      rcases st with (_ | _) | γ'
      all_goals first
        | (exact Nat.mod_eq_of_lt (qIdx_lt_code hq'))
        | (cases ‹Dir› <;> exact Nat.mod_eq_of_lt (qIdx_lt_code hq'))
    refine ⟨hq', hst, ?_⟩
    intro i
    rcases st with d | γ'
    · -- a move: the letter is unchanged
      have hsame : ((wCode M₀ S₀ ws).decode.delta p.state (p.tape p.pos)).2.1 = p.tape p.pos := by
        apply Fin.ext
        rw [d2, he, h0]
        cases d <;> exact Nat.mod_eq_of_lt (gIdx_lt_code _)
      rw [hsame, Function.update_eq_self]
      cases d
      · rw [d3, he]
        simp only [moveOf_toInt_zero]
        rw [show p.pos + -1 + i = p.pos + (i - 1) by ring, h.2.2 (i - 1), Tape.move_left_nth]
      · rw [d3, he]
        simp only [moveOf_toInt_two]
        rw [show p.pos + 1 + i = p.pos + (i + 1) by ring, h.2.2 (i + 1), Tape.move_right_nth]
    · -- a write
      rw [d3, he]
      simp only [moveOf_toInt_one, add_zero]
      rw [Tape.write_nth]
      by_cases hi : i = 0
      · subst hi
        rw [add_zero, Function.update_self, d2, he]
        simp only [↓reduceIte]
        exact Nat.mod_eq_of_lt (gIdx_lt_code _)
      · rw [Function.update_of_ne (by omega), h.2.2 i, if_neg hi]

end Decoded

/-! ### Halting -/

/-- Iterates of a partial step function. -/
def iter {σ : Type} (f : σ → Option σ) (a : σ) : ℕ → Option σ
  | 0 => some a
  | t + 1 => (iter f a t).bind f

theorem reaches_iff_iter {σ : Type} (f : σ → Option σ) (a b : σ) :
    StateTransition.Reaches f a b ↔ ∃ t, iter f a t = some b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1, ?_⟩
      simp only [iter, ht, Option.bind_some]
      exact hbc
  · rintro ⟨t, ht⟩
    induction t generalizing b with
    | zero => cases ht; exact Relation.ReflTransGen.refl
    | succ t ih =>
      simp only [iter] at ht
      cases h : iter f a t with
      | none => rw [h] at ht; simp at ht
      | some c =>
        rw [h, Option.bind_some] at ht
        exact Relation.ReflTransGen.tail (ih c h) ht

theorem eval_dom_iff (w : List Γ₀) : (TM0.eval M₀ w).Dom ↔
    ∃ t c, iter (TM0.step M₀) (TM0.init w) t = some c ∧ TM0.step M₀ c = none := by
  unfold TM0.eval
  rw [Part.map_Dom, Part.dom_iff_mem]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := StateTransition.mem_eval.mp hc
    obtain ⟨t, ht⟩ := (reaches_iff_iter _ _ _).mp h1
    exact ⟨t, c, ht, h2⟩
  · rintro ⟨t, c, ht, h2⟩
    exact ⟨c, StateTransition.mem_eval.mpr ⟨(reaches_iff_iter _ _ _).mpr ⟨t, ht⟩, h2⟩⟩

theorem mk₁_nth (w : List Γ₀) (i : ℤ) :
    (Tape.mk₁ w).nth i = if 0 ≤ i then w.getI i.toNat else default := by
  rcases i with n | n
  · simp [Tape.mk₁, Tape.mk₂, ListBlank.nth_mk]
  · show (Tape.mk₁ w).left.nth n = _
    simp [Tape.mk₁, Tape.mk₂, ListBlank.nth_mk]

theorem gIdx_mk₁_nth (w : List Γ₀) (i : ℤ) :
    gIdx ((Tape.mk₁ w).nth i) =
      if 0 ≤ i ∧ i < (w.map gIdx).length then (w.map gIdx).getD i.toNat 0
      else gIdx (default : Γ₀) := by
  rw [mk₁_nth]
  by_cases h0 : 0 ≤ i
  · rw [if_pos h0]
    by_cases h1 : i < (w.map gIdx).length
    · rw [if_pos ⟨h0, h1⟩]
      have hl : i.toNat < w.length := by simp at h1; omega
      rw [List.getI_eq_getElem _ hl, List.getD_eq_getElem _ _ (by simpa using hl),
        List.getElem_map]
    · rw [if_neg (fun h => h1 h.2)]
      rw [List.getI_eq_default]
      simp at h1; omega
  · rw [if_neg h0, if_neg (fun h => h0 h.1)]

variable {M₀ S₀}

theorem rel_iter (hS : TM0.Supports M₀ ↑S₀) (w : List Γ₀) :
    ∀ t c, iter (TM0.step M₀) (TM0.init w) t = some c →
      Rel M₀ S₀ (w.map gIdx) c ((wCode M₀ S₀ (w.map gIdx)).decode.run
        (2 * (w.map gIdx).length + t)) := by
  have hws : ∀ s ∈ w.map gIdx, s < Fintype.card Γ₀ := by
    intro s hs
    obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hs
    exact gIdx_lt γ
  intro t
  induction t with
  | zero =>
    intro c hc
    cases hc
    obtain ⟨⟨hp, hst, htape⟩, -⟩ := run_prefix M₀ S₀ (w.map gIdx) hws
    refine ⟨hS.1, hst, ?_⟩
    intro i
    rw [add_zero, hp, zero_add, htape i]
    exact (gIdx_mk₁_nth w i).symm
  | succ t ih =>
    intro c' hc'
    simp only [iter] at hc'
    cases h : iter (TM0.step M₀) (TM0.init w) t with
    | none => rw [h] at hc'; simp at hc'
    | some c =>
      rw [h, Option.bind_some] at hc'
      exact step_rel_some hS (ih c h) hc'

/-- **The coded wrapper machine halts iff `M₀` halts on `w`.** -/
theorem haltsCode_wCode (hS : TM0.Supports M₀ ↑S₀) (w : List Γ₀) :
    haltsCode (wCode M₀ S₀ (w.map gIdx)) ↔ (TM0.eval M₀ w).Dom := by
  have hws : ∀ s ∈ w.map gIdx, s < Fintype.card Γ₀ := by
    intro s hs
    obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hs
    exact gIdx_lt γ
  rw [eval_dom_iff]
  constructor
  · rintro ⟨T, hT⟩
    rw [halting_iff] at hT
    obtain ⟨-, hpre⟩ := run_prefix M₀ S₀ (w.map gIdx) hws
    by_cases hTk : T < 2 * (w.map gIdx).length
    · have := hpre T hTk; omega
    obtain ⟨t, rfl⟩ : ∃ t, T = 2 * (w.map gIdx).length + t := ⟨T - 2 * (w.map gIdx).length, by omega⟩
    -- either `M₀` has halted, or the configurations agree
    have key : ∀ t, (∃ c, iter (TM0.step M₀) (TM0.init w) t = some c ∧
        Rel M₀ S₀ (w.map gIdx) c ((wCode M₀ S₀ (w.map gIdx)).decode.run
          (2 * (w.map gIdx).length + t))) ∨
        ∃ t' c, iter (TM0.step M₀) (TM0.init w) t' = some c ∧ TM0.step M₀ c = none := by
      intro t
      induction t with
      | zero => exact Or.inl ⟨_, rfl, rel_iter hS w 0 _ rfl⟩
      | succ t ih =>
        rcases ih with ⟨c, hc, -⟩ | h
        · cases hs : TM0.step M₀ c with
          | none => exact Or.inr ⟨t, c, hc, hs⟩
          | some c' =>
            have hc' : iter (TM0.step M₀) (TM0.init w) (t + 1) = some c' := by
              simp only [iter, hc, Option.bind_some, hs]
            exact Or.inl ⟨c', hc', rel_iter hS w (t + 1) c' hc'⟩
        · exact Or.inr h
    rcases key t with ⟨c, -, hrel⟩ | h
    · have := qIdx_lt S₀ hrel.1
      rw [hrel.2.1] at hT
      omega
    · exact h
  · rintro ⟨t, c, hc, hs⟩
    refine ⟨2 * (w.map gIdx).length + t + 1, ?_⟩
    rw [halting_iff]
    exact step_rel_none (rel_iter hS w t c hc) hs

end CQC.Embed
