module

public import FLTPA.Pow

/-!
# §1.1, first paragraph: a provable standard bound makes the bounded elements standard

The note states Theorem 1.3 syntactically — there is a *standard* `b` with
`𝗣𝗔 ⊢ ∀t (P(t) → t ≤ b̄)` — and then observes that this is equivalent to: in every countable
model of `𝗣𝗔`, each `t` satisfying `P` is standard.

The direction proved here is the one the decision argument uses, from the provable bound to the
semantic statement.  It is what licenses stating `UniformHeightBound` as a condition on the
models of `𝗣𝗔` rather than as a provable sentence.

For the converse specialized to the height formula, see `Pointed.lean` and
`HeightCompactness.lean`. They retain a distinguished element throughout the
ultraproduct, equality quotient and passage to a countable Skolem hull.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- If `𝗣𝗔` proves the standard bound `b` for `P`, then in every model of `𝗣𝗔` every element
satisfying `P` is standard. -/
theorem standard_of_provable_bound (P : ArithmeticSemisentence 1) (b : ℕ)
    (h : 𝗣𝗔 ⊢ “∀ t, !P t → t ≤ ↑b”)
    (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (t : V) (ht : P.Evalb ![t]) :
    ∃ n : ℕ, t = (n : V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_provably_subtheory V 𝗣𝗔⁻ 𝗣𝗔 inferInstance
  have hV : V↓[ℒₒᵣ] ⊧ “∀ t, !P t → t ≤ ↑b” := consequence_iff'.mp (Theory.Proof.sound h) V
  simp [models_iff, numeral_eq_natCast] at hV
  exact eq_nat_of_le_nat (by simpa using hV t ht)

end FLTPA
