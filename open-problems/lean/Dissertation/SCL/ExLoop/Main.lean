import Dissertation.SCL.ExLoop.Transfer
import Dissertation.SCL.Iso

/-!
# Manuscript 011: the main theorem, layer 1

Dissertation question Q3 (p. 149) asks whether satisfiability of existentially looping SCL² is
decidable. Manuscript 011 (Theorem `loop:thm:main`) answers it: satisfiability and finite
satisfiability are NExpTime-complete. Moreover, every satisfiable sentence `φ` has a model of
size at most `2^{p(|φ|)}` for some polynomial `p`.

Formalized here: the model bound, with `p(n) = 24n + 4`, as `exists_small_model` (in
`Transfer.lean`). It is restated below as a reduction of satisfiability to a search over the
structures on `Fin n`, `n ≤ 2^(24|φ|+4)`. So satisfiability and finite satisfiability coincide.

Not formalized (layer 2): the NExpTime upper bound, which needs finite model checking in time
polynomial in the model; and hardness, which comes from FO² (Grädel–Kolaitis–Vardi 1997).

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace SCL

namespace ExLoop

/-- **Manuscript 011, Theorem `loop:thm:main`, model-size part.** An existentially looping
SCL² sentence is satisfiable iff it is true in some structure on `Fin n`, `0 < n ≤ 2^(24|φ|+4)`.
The universe `u` of the models on the left is arbitrary. -/
theorem sat_iff_fin {τ : Vocab} {φ : Formula τ (Fin 2)} (hφ : IsExLoopSCL φ) :
    (∃ (A : Type u) (I : τ.Interp A) (s : Fin 2 → A), Holds I φ s) ↔
      ∃ n, 0 < n ∧ n ≤ 2 ^ (24 * φ.size + 4) ∧
        ∃ (J : τ.Interp (Fin n)) (s : Fin 2 → Fin n), Holds J φ s := by
  constructor
  · rintro ⟨A, I, s₀, h⟩
    obtain ⟨B, hB, hcard, J, s, hJ⟩ := exists_small_model hφ I s₀ h
    refine ⟨Fintype.card B, Fintype.card_pos_iff.2 ⟨s 0⟩, hcard,
      transport (Fintype.equivFin B) J, Fintype.equivFin B ∘ s, ?_⟩
    exact holds_transport (Fintype.equivFin B) J φ s hJ
  · rintro ⟨n, _, _, J, s, h⟩
    exact ⟨ULift.{u} (Fin n), transport Equiv.ulift.symm J, Equiv.ulift.symm ∘ s,
      holds_transport Equiv.ulift.symm J φ s h⟩

/-- Satisfiability and finite satisfiability coincide for existentially looping SCL². -/
theorem sat_iff_finsat {τ : Vocab} {φ : Formula τ (Fin 2)} (hφ : IsExLoopSCL φ) :
    (∃ (A : Type u) (I : τ.Interp A) (s : Fin 2 → A), Holds I φ s) ↔
      ∃ (A : Type u) (_ : Finite A) (I : τ.Interp A) (s : Fin 2 → A), Holds I φ s := by
  refine ⟨fun h => ?_, fun ⟨A, _, I, s, h⟩ => ⟨A, I, s, h⟩⟩
  obtain ⟨n, _, _, J, s, hJ⟩ := (sat_iff_fin hφ).1 h
  exact ⟨ULift.{u} (Fin n), Finite.of_equiv _ Equiv.ulift.symm, transport Equiv.ulift.symm J,
    Equiv.ulift.symm ∘ s, holds_transport Equiv.ulift.symm J φ s hJ⟩

end ExLoop

end SCL

end Dissertation
