import Dissertation.PML.Sign

/-!
# Manuscript 003: Question 2, layer 1

Dissertation p. 149, Question 2: *what is the complexity of the satisfiability problem of
`PML(s, p, ¬)`?* (expected: ExpTime-complete). Manuscript 003 (Polyadic-Boolean-Modal-Logics)
answers it with two theorems:

* `mod:th:pos` — `PML(p, s) + ⟨E⟩` is decided by type elimination (`Elim.sat_iff_elim`, with
  the counting lemmas `Elim.card_globals_le`, `Elim.card_cand_le`, `Elim.card_tuples_le`);
* `mod:th:sign` — `red` reduces `PML(p, s, ¬)` to `PML(p, s) + ⟨E⟩` with polynomial blow-up
  (`red_spec`).

`q2_decision` composes them: a formula of `PML(p, s, ¬)` is satisfiable iff type elimination
succeeds on `red φ`, a formula of length at most `6 (|φ| + 1)^4`. At most `2^|red φ|` global
choices and at most `2^|red φ|` candidate types (hence deletion rounds) are involved, and each
witness search ranges over at most `2^(|red φ|²)` tuples (`q2_counts` for the first two,
`Elim.card_tuples_le` for the last).

`q2_small_model` is a by-product of the two constructions, not a claim of the manuscript:
a satisfiable formula of `PML(p, s, ¬)` has a model with at most `2^(6 (|φ| + 1)^4 + 1)` worlds.

**Not formalized (layer 2).** That these counts give an ExpTime algorithm (a machine model),
that `red` is computable in polynomial time, and the lower bounds, which the manuscript cites:
ExpTime-hardness of `ML + ⟨E⟩` [arXiv Proposition 2] for `mod:th:pos`, and of `PML(¬)`
[arXiv Theorem 4] for `PML(p, s, ¬)`.
-/

universe u

namespace Dissertation

namespace PML

open Fml Elim

variable {σ : Sig} [DecidableEq σ.Sym]

/-- **Question 2, layer 1.** For `φ ∈ PML(p, s, ¬)`, `red φ` has length at most `6 (|φ| + 1)^4`,
and `φ` is satisfiable iff some global choice `g` passes the final checks on the types that
survive elimination for `red φ`. -/
theorem q2_decision (φ : Fml σ) (hφ : φ.EFree) :
    (red φ).size ≤ 6 * (φ.size + 1) ^ 4 ∧
      (Satisfiable.{u} φ ↔
        ∃ g ∈ (occ (red φ)).powerset, Final (red φ) g (survivors (red φ) g)) := by
  obtain ⟨hcf, hsize, hsat⟩ := red_spec.{u} φ hφ
  exact ⟨hsize, hsat.trans (sat_iff_elim hcf)⟩

/-- The sizes involved in deciding `φ ∈ PML(p, s, ¬)`, as functions of `|φ|`. -/
theorem q2_counts (φ : Fml σ) :
    (occ (red φ)).powerset.card ≤ 2 ^ (6 * (φ.size + 1) ^ 4) ∧
      ∀ g, (cand (red φ) g).card ≤ 2 ^ (6 * (φ.size + 1) ^ 4) := by
  have h := Nat.pow_le_pow_right (n := 2) (by omega) (size_red_le φ)
  exact ⟨(card_globals_le _).trans h, fun g => (card_cand_le _ g).trans h⟩

/-- A satisfiable formula of `PML(p, s, ¬)` has a model with at most `2^(6 (|φ| + 1)^4 + 1)`
worlds (two copies of a small model of `red φ`). -/
theorem q2_small_model (φ : Fml σ) (hφ : φ.EFree) (h : Satisfiable.{u} φ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (M : Model σ W) (w : W),
      Fintype.card W ≤ 2 ^ (6 * (φ.size + 1) ^ 4 + 1) ∧ φ.Sat M w := by
  obtain ⟨hcf, hsize, hsat⟩ := red_spec.{u} φ hφ
  obtain ⟨W, hW, _, M, w, hcard, hw⟩ := small_model hcf (hsat.1 h)
  have hpair : ∀ de ∈ pairs φ, (pairCond de.1 de.2).Sat M w := fun de hde =>
    (sat_conjList M w _).1 hw.2 _ (List.mem_map.2 ⟨de, hde, rfl⟩)
  refine ⟨W × Bool, inferInstance, ⟨(w, false)⟩, dbl M φ, (w, false), ?_,
    (dbl_truth M φ hφ (permitted_some M φ hpair) φ [] rfl w false).2 hw.1⟩
  rw [Fintype.card_prod, Fintype.card_bool, Nat.pow_succ]
  exact Nat.mul_le_mul_right 2 (hcard.trans (Nat.pow_le_pow_right (by omega) hsize))

end PML

end Dissertation
