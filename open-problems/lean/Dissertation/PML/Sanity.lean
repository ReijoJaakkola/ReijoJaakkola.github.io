import Dissertation.PML.Normal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for the PML definitions

Checks of `PML/Syntax.lean` against dissertation pp. 63–66:

* the clauses for `p` and `s` in the set-builder form of p. 63 (`mem_termSem_p`,
  `mem_termSem_s`);
* Lemma 3.1 (1) `¬¬ℛ = ℛ` and (2) `σ¬ℛ = ¬σℛ` for the generators (`termSem_neg_neg`,
  `termSem_p_neg`, `termSem_s_neg`);
* the diamond clause in tuple form (`sat_dia_iff`);
* for arity at least three, `⟨sℛ⟩` swaps the last two arguments (`sat_dia_s`);
* with one binary relation, `⟨R⟩ψ` is the usual Kripke diamond and `⟨sR⟩ψ` its converse
  (`sat_dia_binary`, `sat_dia_s_binary`).
-/

universe u

namespace Dissertation

namespace PML

variable {σ : Sig} {W : Type u} (M : Model σ W) (R : σ.Sym)

/-- The clause for `p` (p. 63): `(a_{k-1}, a₀, …, a_{k-2}) ∈ ⟦pℛ⟧ ↔ (a₀, …, a_{k-1}) ∈ ⟦ℛ⟧`. -/
theorem mem_termSem_p (ws : List Op) (a : Fin (σ.nargs R + 2) → W) :
    (Fin.cons (a (Fin.last _)) (Fin.init a) : Fin (σ.nargs R + 2) → W) ∈ termSem M R (.p :: ws) ↔
      a ∈ termSem M R ws := by
  simp only [termSem, Set.mem_setOf_eq]
  have h : (Fin.cons (a (Fin.last _)) (Fin.init a) : Fin (σ.nargs R + 2) → W) ∘
      finRotate (σ.nargs R + 2) = a := by
    funext i
    have := congrFun (Fin.snoc_eq_cons_rotate (Fin.init a) (a (Fin.last _))) i
    rw [Fin.snoc_init_self] at this
    exact this.symm
  rw [h]

theorem swapLast_castSucc (m : ℕ) : swapLast m (Fin.last m).castSucc = Fin.last (m + 1) := by
  simp [swapLast]

theorem swapLast_last (m : ℕ) : swapLast m (Fin.last (m + 1)) = (Fin.last m).castSucc := by
  simp [swapLast]

theorem swapLast_of_lt (m : ℕ) (i : Fin (m + 2)) (hi : i.val < m) : swapLast m i = i := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact Fin.ne_of_val_ne (by simp; omega)
  · exact Fin.ne_of_val_ne (by simp; omega)

/-- The clause for `s` (p. 63): `(a₀, …, a_{k-3}, a_{k-1}, a_{k-2}) ∈ ⟦sℛ⟧ ↔ (a₀, …, a_{k-1}) ∈ ⟦ℛ⟧`.
The tuple `a ∘ swapLast` is `(a₀, …, a_{k-3}, a_{k-1}, a_{k-2})` by `swapLast_of_lt`,
`swapLast_castSucc` and `swapLast_last`. -/
theorem mem_termSem_s (ws : List Op) (a : Fin (σ.nargs R + 2) → W) :
    a ∘ swapLast (σ.nargs R) ∈ termSem M R (.s :: ws) ↔ a ∈ termSem M R ws := by
  simp only [termSem, Set.mem_setOf_eq]
  have h : (a ∘ swapLast (σ.nargs R)) ∘ swapLast (σ.nargs R) = a := by
    funext k
    simp [swapLast, Equiv.swap_apply_self]
  rw [h]

/-- Lemma 3.1 (1): `¬¬ℛ = ℛ`. -/
theorem termSem_neg_neg (ws : List Op) :
    termSem M R (.neg :: .neg :: ws) = termSem M R ws := by
  simp [termSem]

/-- Lemma 3.1 (2) for `p`: `p¬ℛ = ¬pℛ`. -/
theorem termSem_p_neg (ws : List Op) :
    termSem M R (.p :: .neg :: ws) = termSem M R (.neg :: .p :: ws) := by
  ext b; simp [termSem]

/-- Lemma 3.1 (2) for `s`: `s¬ℛ = ¬sℛ`. -/
theorem termSem_s_neg (ws : List Op) :
    termSem M R (.s :: .neg :: ws) = termSem M R (.neg :: .s :: ws) := by
  ext b; simp [termSem]

/-- The diamond clause (p. 66) in tuple form: `⟨ℛ⟩(ψ₀, …, ψ_m)` holds at `w` iff
`(w, v₀, …, v_m) ∈ ⟦ℛ⟧` with `vⱼ ⊩ ψⱼ` for some `v`. -/
theorem sat_dia_iff (ws : List Op) (args : Fin (σ.nargs R + 1) → Fml σ) (w : W) :
    (Fml.dia R ws args).Sat M w ↔ ∃ v : Fin (σ.nargs R + 1) → W,
      (Fin.cons w v : Fin (σ.nargs R + 2) → W) ∈ termSem M R ws ∧ ∀ j, (args j).Sat M (v j) := by
  simp only [Fml.Sat]
  constructor
  · rintro ⟨b, hb, rfl, hargs⟩
    exact ⟨Fin.tail b, by rwa [Fin.cons_self_tail], hargs⟩
  · rintro ⟨v, hv, hargs⟩
    exact ⟨Fin.cons w v, hv, rfl, fun j => by simpa using hargs j⟩

/-- The swap of the last two argument indices, for arity at least three. -/
def argSwap (m : ℕ) (h : 1 ≤ m) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.swap ⟨m - 1, by omega⟩ (Fin.last m)

theorem succ_argSwap (m : ℕ) (h : 1 ≤ m) (j : Fin (m + 1)) :
    (argSwap m h j).succ = swapLast m j.succ := by
  apply Fin.ext
  simp only [argSwap, swapLast, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_succ, Fin.val_last,
    Fin.coe_castSucc]
  split_ifs <;> (simp_all; try omega)

theorem argSwap_argSwap (m : ℕ) (h : 1 ≤ m) (j : Fin (m + 1)) : argSwap m h (argSwap m h j) = j :=
  Equiv.swap_apply_self _ _ _

/-- For arity at least three, `⟨sℛ⟩` swaps the last two arguments. -/
theorem sat_dia_s (ws : List Op) (args : Fin (σ.nargs R + 1) → Fml σ) (h : 1 ≤ σ.nargs R)
    (w : W) :
    (Fml.dia R (.s :: ws) args).Sat M w ↔ (Fml.dia R ws (args ∘ argSwap _ h)).Sat M w := by
  have h0 : swapLast (σ.nargs R) 0 = 0 := swapLast_of_lt _ _ (by simp; omega)
  simp only [Fml.Sat, termSem, Set.mem_setOf_eq, Function.comp_apply]
  constructor
  · rintro ⟨b, hb, rfl, hargs⟩
    refine ⟨b ∘ swapLast _, hb, by simp [h0], fun j => ?_⟩
    have := hargs (argSwap _ h j)
    rw [succ_argSwap] at this
    exact this
  · rintro ⟨b, hb, rfl, hargs⟩
    refine ⟨b ∘ swapLast _, ?_, by simp [h0], fun j => ?_⟩
    · have hc : (b ∘ swapLast (σ.nargs R)) ∘ swapLast (σ.nargs R) = b := by
        funext k; simp [swapLast, Equiv.swap_apply_self]
      rwa [hc]
    · have := hargs (argSwap _ h j)
      rw [succ_argSwap, argSwap_argSwap] at this
      exact this

/-- A signature with one binary relation. -/
abbrev binSig : Sig := ⟨Unit, fun _ => 0⟩

/-- With a binary relation, `⟨R⟩ψ` is the usual Kripke diamond. -/
theorem sat_dia_binary (M : Model binSig W) (args : Fin 1 → Fml binSig) (w : W) :
    (Fml.dia () [] args).Sat M w ↔ ∃ v, ![w, v] ∈ M.rel () ∧ (args 0).Sat M v := by
  rw [sat_dia_iff]
  constructor
  · rintro ⟨v, hv, hargs⟩
    refine ⟨v 0, ?_, hargs 0⟩
    have : (Fin.cons w v : Fin 2 → W) = ![w, v 0] := by
      funext i; fin_cases i <;> rfl
    rw [← this]; exact hv
  · rintro ⟨v, hv, hargs⟩
    refine ⟨fun _ => v, ?_, fun j => by fin_cases j; exact hargs⟩
    have : (Fin.cons w (fun _ => v) : Fin 2 → W) = ![w, v] := by
      funext i; fin_cases i <;> rfl
    show _ ∈ M.rel ()
    rw [this]; exact hv

/-- With a binary relation, `⟨sR⟩ψ` is the converse diamond. -/
theorem sat_dia_s_binary (M : Model binSig W) (args : Fin 1 → Fml binSig) (w : W) :
    (Fml.dia () [.s] args).Sat M w ↔ ∃ v, ![v, w] ∈ M.rel () ∧ (args 0).Sat M v := by
  rw [sat_dia_iff]
  simp only [termSem, Set.mem_setOf_eq]
  have key : ∀ v : W, (Fin.cons w (fun _ => v) : Fin 2 → W) ∘ swapLast 0 = ![v, w] := by
    intro v; funext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨v, hv, hargs⟩
    refine ⟨v 0, ?_, hargs 0⟩
    have hv' : v = fun _ => v 0 := funext fun j => by fin_cases j; rfl
    rw [hv'] at hv
    rw [← key]; exact hv
  · rintro ⟨v, hv, hargs⟩
    refine ⟨fun _ => v, ?_, fun j => by fin_cases j; exact hargs⟩
    rw [key]; exact hv

end PML

end Dissertation
