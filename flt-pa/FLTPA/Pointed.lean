module

public import FLTPA.Decision
public import Foundation.FirstOrder.Tarski.Ultraproduct
public import Foundation.FirstOrder.Tarski.Skolemization

/-!
# Countable compactness with one marked element

Each finite list of conditions may hold in a different model. We use Foundation's
Łoś theorem on the resulting sequence, quotient by the interpreted equality and
take the Skolem hull of the distinguished point. The output is an ordinary,
countable arithmetic structure in which all the conditions hold together.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace Pointed

open Tarski.Structure

/-- A sequence of formulas to be realized at one and the same element. -/
abbrev Conditions := ℕ → ArithmeticSemisentence 1

variable (Γ : Conditions)

/-- A finite initial segment is realized at a point in some model of PA. -/
def FiniteRealizations : Prop :=
  ∀ n : ℕ, ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) (x : M),
    ∀ i ≤ n, (Γ i).Evalb ![x]

/-- Test the conditions in a countable arithmetic model, with the usual equality. -/
def CountableRealization : Prop :=
  ∃ (M : Type) (_ : Countable M) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) (x : M),
    ∀ i, (Γ i).Evalb ![x]

lemma raw_realization (h : FiniteRealizations Γ) :
    ∃ (M : Type) (_ : Nonempty M) (_ : Tarski.Structure ℒₒᵣ M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) (x : M),
      ∀ i, (Γ i).Evalb ![x] := by
  classical
  unfold FiniteRealizations at h
  choose A a ha x hx using h
  let U := Ultrafilter.of (Filter.atTop : Filter ℕ)
  let N := Uprod A U
  have hN : N↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
    refine models_theory_iff.mpr fun σ hσ ↦ models_Uprod.mpr ?_
    exact Filter.mem_of_superset Filter.univ_mem fun i _ ↦ Theory.models (A i) 𝗣𝗔 hσ
  let y : N := ⟨x⟩
  refine ⟨N, inferInstance, inferInstance, hN, y, fun i ↦ ?_⟩
  refine Semiformula.eval_Uprod.mpr ?_
  apply Ultrafilter.of_le
  refine Filter.mem_of_superset (Filter.eventually_ge_atTop i) ?_
  intro n hn
  simpa [Empty.eq_elim, Matrix.constant_eq_singleton, y] using hx n i hn

/-- Form the equality quotient before taking the Skolem hull. Equality on raw
sequences in an ultraproduct need only hold on a set in the ultrafilter. -/
lemma equality_realization (h : FiniteRealizations Γ) :
    ∃ (M : Type) (_ : Nonempty M) (_ : Tarski.Structure ℒₒᵣ M)
      (_ : Tarski.Structure.Eq ℒₒᵣ M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) (x : M), ∀ i, (Γ i).Evalb ![x] := by
  obtain ⟨M, hM, s, hPA, x, hx⟩ := raw_realization Γ h
  have he : M↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ := models_of_subtheory hPA
  let Q := Tarski.Structure.Eq.QuotEq ℒₒᵣ M
  have hQ : Q↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
    refine models_theory_iff.mpr fun σ hσ ↦ Tarski.Structure.Eq.QuotEq.models_iff.mpr ?_
    exact Theory.models M 𝗣𝗔 hσ
  refine ⟨Q, inferInstance, inferInstance, inferInstance, hQ, ⟦x⟧, fun i ↦ ?_⟩
  have h' := Tarski.Structure.Eq.QuotEq.eval_mk (L := ℒₒᵣ) (bv := ![x]) (fv := Empty.elim)
    (φ := Γ i)
  simpa [Semiformula.Evalb, Empty.eq_elim, Matrix.constant_eq_singleton] using! h'.mpr (hx i)

/-- Put a countable structure with correct equality into the arithmetic model
presentation used by the rest of the library. -/
lemma of_countable {M : Type} [Countable M] [Nonempty M] [s : Tarski.Structure ℒₒᵣ M]
    [Tarski.Structure.Eq ℒₒᵣ M] [hPA : M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) (hx : ∀ i, (Γ i).Evalb ![x]) :
    CountableRealization Γ := by
  let V := Model ℒₒᵣ M
  let e := Model.equiv ℒₒᵣ M
  have hc : Countable V := e.symm.injective.countable
  let st : Tarski.Structure ℒₒᵣ V := Tarski.Structure.ofEquiv e
  have he : M ≡ₑ[ℒₒᵣ] V := Model.elementaryEquiv ℒₒᵣ M
  have hV : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := Tarski.Structure.ElementaryEquiv.modelsTheory.mp hPA
  have hve : ∀ i, (Γ i).Evalb ![e x] := by
    intro i
    have h' := eval_ofEquiv_iff e (b := ![e x]) (f := Empty.elim) (φ := Γ i)
    refine h'.mpr ?_
    simpa [Semiformula.Evalb, Empty.eq_elim, Function.comp_def, Matrix.constant_eq_singleton]
      using! hx i
  have hs := Arithmetic.standardModel_unique V st
  rw [hs] at hV hve
  exact ⟨V, hc, inferInstance, hV, e x, hve⟩

/-- Compactness for a sequence of one-variable arithmetic formulas over PA.
The Skolem hull contains the *marked point*, so all conditions still hold at one point. -/
theorem countable_realization (h : FiniteRealizations Γ) : CountableRealization Γ := by
  obtain ⟨M, hM, s, hEq, hPA, x, hx⟩ := equality_realization Γ h
  let S : Set M := {x}
  let y : SkolemHull ℒₒᵣ S := ⟨x, SkolemHull.subset (by simp [S])⟩
  have hc : Countable (SkolemHull ℒₒᵣ S) := SkolemHull.countable (by simp [S])
  have hs : (SkolemHull ℒₒᵣ S)↓[ℒₒᵣ] ⊧* 𝗣𝗔 :=
    Tarski.Structure.ElementaryEquiv.modelsTheory.mpr hPA
  apply of_countable Γ y
  intro i
  rw [SkolemHull.str_eval]
  simpa [Matrix.constant_eq_singleton, y] using! hx i

end Pointed

end FLTPA
