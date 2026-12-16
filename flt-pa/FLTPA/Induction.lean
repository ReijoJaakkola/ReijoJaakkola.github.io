module

public import FLTPA.Decision

/-!
# Induction with parameters in a model of PA

The domain of a nonstandard model need not be well ordered externally. Each invocation
of induction or least search below therefore includes a formula defining the predicate.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A formula of arithmetic, with parameters in the model, for a unary predicate.
Only predicates of this kind can be used in the induction scheme of PA. -/
def ArithPred (P : V → Prop) : Prop :=
  ∃ φ : ArithmeticSemiformula V 1, ∀ x, P x ↔ φ.Eval ![x] id

@[elab_as_elim]
lemma pa_induction {P : V → Prop} (hp : ArithPred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  classical
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ ↦ True) :=
    Semantics.ModelsSet.union_iff.mp ‹V↓[ℒₒᵣ] ⊧* 𝗣𝗔› |>.2
  refine InductionScheme.succ_induction (C := fun _ ↦ True) ?_ zero succ
  obtain ⟨φ, hφ⟩ := hp
  let : Inhabited V := ⟨0⟩
  refine ⟨φ.enumerateFVar, (Rew.rewriteMap φ.idxOfFVar) ▹ φ, trivial, fun x ↦ ?_⟩
  simp [Semiformula.eval_rewriteMap, hφ]

lemma pa_least {P : V → Prop} (hp : ArithPred P) (hex : ∃ a, P a) :
    ∃ b, P b ∧ ∀ x, x < b → ¬ P x := by
  by_contra hn
  have h : ∀ b : V, ∀ x, x < b → ¬ P x := by
    refine pa_induction (P := fun b ↦ ∀ x, x < b → ¬ P x) ?_ ?_ ?_
    · obtain ⟨φ, hφ⟩ := hp
      exact ⟨“b. ∀ x < b, ¬!φ x”, by intro b; simp [hφ, Semiformula.eval_substs]⟩
    · simp
    · intro b ih x hx hxP
      rcases (lt_succ_iff_le.mp hx).lt_or_eq with hlt | rfl
      · exact ih x hlt hxP
      · exact hn ⟨x, hxP, ih⟩
  obtain ⟨a, ha⟩ := hex
  exact h (a + 1) a (by simp) ha

end FLTPA
