import OpenProblems.PBML.EqComplete
import OpenProblems.PBML.EqSound

/-!
# The upper bound of Theorem `mod:th:eq`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), Theorem `mod:th:eq`: for fixed bounds `a` on
arity and `b` on the number of relation symbols, satisfiability of `PML(I, p, s, ¬, ∩)`, with
tests of equality between coordinates, is decided by the certificate procedure of its proof.

**Upper bound** (`eq_upper`). Let every diamond of `φ` have arity at most `a`. Then `φ` is
satisfiable iff there are names `N` (step 1 of the procedure) with at most `(a - 1) P` named
elements, `P = famSize φ a` the number of lists of the Hall families, that pass the checks of
step 1 (`Valid1`) and the final checks against the descriptions surviving the deletion rounds
(`FinalN N (survivors N)`, steps 2-4). Soundness is `sound` (`EqSound.lean`), completeness is
`complete` (`EqComplete.lean`), and `passes_iff` identifies the surviving descriptions as the
largest set closed under witnesses.

**Counts** (`eq_counts`). If moreover every relation symbol has arity at most `a` and there are
`b` symbols, then `P ≤ (a + 1) (|φ| a^a)^(2^(b a^a))`, which is polynomial in `|φ|` for fixed
`a` and `b`; and there are at most `2^(|φ| + b (c + 1)^a)` descriptions for `c` names, so
singly exponentially many.

The lower bound of Theorem `mod:th:eq` is `eq_lower` (`Fragments.lean`): modal logic with one
accessibility relation and the global modality, as the fragment `PML(p, s) + ⟨E⟩` of the
dissertation without `p`, `s` and complement, embeds with `⟨E⟩ = ⟨¬(I ∩ ¬I)⟩`.

Differences from the manuscript's wording:
* The facts of the names (`NR`) and of a description are complete tables over all tuples of
  names, resp. of the element and names, instead of diagrams on the subsets of size at most `a`,
  resp. `a - 1`; the admissibility tests are vacuous on larger sets.
* The chosen facts `F` of a witness are a table over all tuples of entries, of which only those
  whose entry set is the support are read.
* The fresh copies in the soundness proof form a tree indexed by obligations instead of an
  enumeration of obligations.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model swapLast)

namespace EqUp

open _root_.OpenProblems.PBML.Small (subs self_mem_subs)

variable {σ : Sig} [Fintype σ.Sym]

omit [Fintype σ.Sym] in
/-- The arity bound for the diamonds of `φ`, indexed by the list of diamonds. -/
theorem dia_arity_le {φ : Fml σ} {a : ℕ}
    (ha : ∀ {m : ℕ} (T : Term σ m) (args : Fin (m + 1) → Fml σ), Fml.dia T args ∈ subs φ →
      m + 2 ≤ a) (k : Fin (nD φ)) : ((dias φ).get k).1 + 2 ≤ a :=
  ha _ _ (diaOf_mem k)

/-- **Theorem `mod:th:eq`, upper bound.** A formula whose diamonds have arity at most `a` is
satisfiable iff some certificate with at most `(a - 1) P` names passes steps 1-4 of the
procedure. -/
theorem eq_upper (φ : Fml σ) (a : ℕ)
    (ha : ∀ {m : ℕ} (T : Term σ m) (args : Fin (m + 1) → Fml σ), Fml.dia T args ∈ subs φ →
      m + 2 ≤ a) :
    Satisfiable.{u} φ ↔
      ∃ N : Names φ a, N.c ≤ (a - 1) * famSize φ a ∧ Valid1 φ a N ∧ FinalN N ↑(survivors N) := by
  have ha' := dia_arity_le ha
  constructor
  · intro h
    obtain ⟨N, hc, hV, hP⟩ := complete ha' h
    exact ⟨N, hc, hV, (passes_iff N).1 hP⟩
  · rintro ⟨N, _, hV, hF⟩
    exact sound ha' hV ((passes_iff N).2 hF)

section Count

open Classical

omit [Fintype σ.Sym] in
theorem nD_le_size (φ : Fml σ) : nD φ ≤ φ.size :=
  (List.length_filterMap_le _ _).trans (Small.length_subs_le φ)

omit [Fintype σ.Sym] in
theorem nL_le_size (φ : Fml σ) : Small.nL φ ≤ φ.size := Small.length_subs_le φ

theorem card_Fam_le_pow {φ : Fml σ} {a : ℕ} (hσ : ∀ R : σ.Sym, σ.nargs R + 2 ≤ a)
    (ha : ∀ k : Fin (nD φ), ((dias φ).get k).1 + 2 ≤ a) (d : ℕ) (hd : d ≤ a) :
    (Fam φ d).card ≤ (nD φ * a ^ a) ^ (2 ^ (Fintype.card σ.Sym * a ^ a)) := by
  refine (card_Fam_le φ d).trans ?_
  have hpos : 0 < Fintype.card (Dg σ d) := Fintype.card_pos
  rcases Nat.eq_zero_or_pos (Fintype.card (Test φ d)) with h0 | hT0
  · rw [h0, Nat.zero_pow hpos]
    exact Nat.zero_le _
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exfalso
      have : Fintype.card (Test φ 0) = 0 :=
        Fintype.card_eq_zero_iff.2 ⟨fun x => Fin.elim0 (x.2 0)⟩
      omega
    · exact h
  have hT : Fintype.card (Test φ d) ≤ nD φ * a ^ a :=
    (card_Test_le φ ha hd1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd a))
  have hD : Fintype.card (Dg σ d) ≤ 2 ^ (Fintype.card σ.Sym * a ^ a) :=
    (card_Dg_le hσ hd1).trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd a)))
  calc Fintype.card (Test φ d) ^ Fintype.card (Dg σ d)
      ≤ (nD φ * a ^ a) ^ Fintype.card (Dg σ d) := Nat.pow_le_pow_left hT _
    _ ≤ (nD φ * a ^ a) ^ (2 ^ (Fintype.card σ.Sym * a ^ a)) :=
        Nat.pow_le_pow_right (by omega) hD

/-- **Counts of Theorem `mod:th:eq`.** For `b` relation symbols and all arities at most `a`, the
number `P` of lists of the Hall families is at most `(a + 1) (|φ| a^a)^(2^(b a^a))`, and there are
at most `2^(|φ| + b (c + 1)^a)` descriptions for `c` names. -/
theorem eq_counts (φ : Fml σ) (a : ℕ) (hσ : ∀ R : σ.Sym, σ.nargs R + 2 ≤ a)
    (ha : ∀ {m : ℕ} (T : Term σ m) (args : Fin (m + 1) → Fml σ), Fml.dia T args ∈ subs φ →
      m + 2 ≤ a) :
    famSize φ a ≤ (a + 1) * (φ.size * a ^ a) ^ (2 ^ (Fintype.card σ.Sym * a ^ a)) ∧
      ∀ c : ℕ, Fintype.card (Desc φ c) ≤ 2 ^ (φ.size + Fintype.card σ.Sym * (c + 1) ^ a) := by
  refine ⟨?_, fun c => ?_⟩
  · unfold famSize
    calc ∑ d : Fin (a + 1), (Fam φ d).card
        ≤ ∑ _d : Fin (a + 1), (nD φ * a ^ a) ^ (2 ^ (Fintype.card σ.Sym * a ^ a)) :=
          Finset.sum_le_sum fun d _ => card_Fam_le_pow hσ (dia_arity_le ha) d d.is_le
      _ = (a + 1) * (nD φ * a ^ a) ^ (2 ^ (Fintype.card σ.Sym * a ^ a)) := by simp
      _ ≤ (a + 1) * (φ.size * a ^ a) ^ (2 ^ (Fintype.card σ.Sym * a ^ a)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (Nat.mul_le_mul_right _ (nD_le_size φ)) _)
  · exact (card_Desc_le (φ := φ) hσ c).trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.add_le_add_right (nL_le_size φ) _))

end Count

end EqUp

end PBML

end OpenProblems
