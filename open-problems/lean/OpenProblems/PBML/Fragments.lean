import OpenProblems.PBML.Syntax

/-!
# Lower bounds of `mod:th:pos`, `mod:th:sign` and `mod:th:eq` by inclusion of fragments

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`) takes three lower bounds from smaller logics.
The hardness of those smaller logics is not stated here; only the reductions are.

* Theorem `mod:th:pos`: the binary fragment `ML + ⟨E⟩` is a fragment of `PML(p, s) + ⟨E⟩`. A
  formula of `Dissertation.PML.Fml` all of whose words are empty is complement-free
  (`compFree_of_plain`); the reduction is the identity.
* Theorem `mod:th:sign`: `PML(¬)` is a fragment of `PML(p, s, ¬)`; the reduction is the identity
  (`eFree_of_negOnly`: a formula of `PML(¬)` has no global diamond, so it lies in `PML(p, s, ¬)`).
* Theorem `mod:th:eq`, lower bound on a fixed binary signature: `ML + ⟨E⟩` over a binary
  signature `σ` reduces to `PML(I, ¬, ∩)` over the same `σ` by `ofPML`, which replaces `⟨E⟩ψ` by
  `⟨¬(I ∩ ¬I)⟩ψ` (`eq_lower`). Both sides are evaluated in the same models, so the reduction
  preserves satisfiability and finite satisfiability, and its output has length at most `6 |φ|`.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

variable {σ : PML.Sig}

/-- The formulas of `ML + ⟨E⟩` (or of `PML + ⟨E⟩` over an arbitrary signature): all words are
empty. -/
def Plain (φ : PML.Fml σ) : Prop := wordsIn (fun _ => False) φ

theorem nil_of_wordsIn_false {ws : List PML.Op} (h : ∀ o ∈ ws, False) : ws = [] := by
  cases ws with
  | nil => rfl
  | cons o ws => exact (h o List.mem_cons_self).elim

/-- **Theorem `mod:th:pos`, lower bound.** `ML + ⟨E⟩` is a fragment of `PML(p, s) + ⟨E⟩`. -/
theorem compFree_of_plain : ∀ {φ : PML.Fml σ}, Plain φ → φ.CompFree
  | .prop _, _ => trivial
  | .neg φ, h => compFree_of_plain (φ := φ) h
  | .conj φ ψ, h => ⟨compFree_of_plain (φ := φ) h.1, compFree_of_plain (φ := ψ) h.2⟩
  | .dia R ws args, h => by
    refine ⟨?_, fun j => compFree_of_plain (φ := args j) (h.2 j)⟩
    rw [nil_of_wordsIn_false h.1]
    simp
  | .E φ, h => compFree_of_plain (φ := φ) h

/-- The formulas of `PML(¬)`: words contain only complements, and there is no global diamond. -/
def NegOnly (φ : PML.Fml σ) : Prop := wordsIn (fun o => o = .neg) φ ∧ φ.EFree

/-- **Theorem `mod:th:sign`, lower bound.** `PML(¬)` is a fragment of `PML(p, s, ¬)`: its formulas
have no global diamond. -/
theorem eFree_of_negOnly {φ : PML.Fml σ} (h : NegOnly φ) : φ.EFree := h.2

/-- The operators of `PML(I, ¬, ∩)`. -/
def opsINegInter (o : TOp) : Prop := o = .I ∨ o = .neg ∨ o = .inter

/-- **Theorem `mod:th:eq`, lower bound.** On any signature, in particular on a fixed binary one,
`ofPML` maps a formula of `ML + ⟨E⟩` to a formula of `PML(I, ¬, ∩)` over the same signature, of
length at most `6 |φ|`, true at the same worlds of the same models. -/
theorem eq_lower (φ : PML.Fml σ) (hφ : Plain φ) :
    (ofPML φ).Uses opsINegInter ∧ (ofPML φ).size ≤ 6 * φ.size ∧
      (∀ {W : Type u} (M : PML.Model σ W) (w : W), (ofPML φ).Sat M w ↔ φ.Sat M w) ∧
      (PML.Satisfiable.{u} φ ↔ Satisfiable.{u} (ofPML φ)) := by
  refine ⟨uses_ofPML _ (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) φ ?_,
    size_ofPML φ, fun M w => sat_ofPML M φ w, ?_⟩
  · -- the words of `φ` are empty
    have key : ∀ ψ : PML.Fml σ, Plain ψ → wordsIn (fun o => opsINegInter (ofOp o)) ψ := by
      intro ψ
      induction ψ with
      | prop _ => intro _; trivial
      | neg ψ ih => intro h; exact ih h
      | conj ψ χ ihψ ihχ => intro h; exact ⟨ihψ h.1, ihχ h.2⟩
      | dia R ws args ih =>
        intro h
        exact ⟨fun o ho => (h.1 o ho).elim, fun j => ih j (h.2 j)⟩
      | E ψ ih => intro h; exact ih h
    exact key φ hφ
  · constructor
    · rintro ⟨W, hW, M, w, hw⟩
      exact ⟨W, hW, M, w, (sat_ofPML M φ w).2 hw⟩
    · rintro ⟨W, hW, M, w, hw⟩
      exact ⟨W, hW, M, w, (sat_ofPML M φ w).1 hw⟩

end PBML

end OpenProblems
