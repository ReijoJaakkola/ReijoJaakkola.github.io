module

public import FLTPA.Decision

/-!
# Theorem 1.1 and Corollary 1.2

Both are **conditional**: each carries the three hypotheses of `Decision.lean` in its statement.
The names say so.  Nothing here is a hypothesis-free theorem, and in particular nothing here
establishes that `𝗣𝗔` proves Fermat's Last Theorem.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Theorem 1.1 (Decision of Fermat's Last Theorem), conditionally.**  In the metatheory,
`(𝗣𝗔 ⊢ FLT)` or `(𝗣𝗔 ⊢ ¬FLT)`.

Wiles's theorem is *not* among the hypotheses; it enters only in the corollary below, to say
which disjunct holds. -/
theorem decides_of_uniformBound_of_cube (h3 : ExponentThree) (hnorm : Normalization)
    (hbound : UniformHeightBound) :
    (𝗣𝗔 ⊢ flt) ∨ (𝗣𝗔 ⊢ ∼flt) :=
  decides_of_uniformBound h3 hnorm hbound

/-- **Corollary 1.2, conditionally.**  With Wiles's theorem in the metatheory the first disjunct
holds: there is a proof of Fermat's Last Theorem in `𝗣𝗔`.

No formalization of Wiles's proof inside `𝗣𝗔` is assumed.  `hW` is used only to rule out the
second disjunct, by soundness on the standard model. -/
theorem provable_of_uniformBound_of_cube (h3 : ExponentThree) (hnorm : Normalization)
    (hbound : UniformHeightBound) (hW : FermatLastTheorem) :
    𝗣𝗔 ⊢ flt := by
  rcases decides_of_uniformBound_of_cube h3 hnorm hbound with h | h
  · exact h
  · exfalso
    have hsound : ℕ↓[ℒₒᵣ] ⊧ ∼flt := consequence_iff'.mp (Theory.Proof.sound h) ℕ
    rw [Semantics.Not.models_not] at hsound
    exact hsound (nat_models_flt_iff.mpr hW)

/-! ## What a proof of `flt` would be worth

The results above are conditional, but these two are not: they hold outright, and they are what
makes the conditional results worth stating.  Together they say that `flt` is not a weakened or
garbled rendering of Fermat's Last Theorem — whichever disjunct of `decides_of_uniformBound`
holds, it settles FLT itself. -/

/-- A `𝗣𝗔`-proof of `flt` really does establish Fermat's Last Theorem. -/
theorem fermatLastTheorem_of_provable (h : 𝗣𝗔 ⊢ flt) : FermatLastTheorem :=
  nat_models_flt_iff.mp (consequence_iff'.mp (Theory.Proof.sound h) ℕ)

/-- A `𝗣𝗔`-proof of `∼flt` really does refute Fermat's Last Theorem. -/
theorem not_fermatLastTheorem_of_provable_not (h : 𝗣𝗔 ⊢ ∼flt) : ¬ FermatLastTheorem := by
  have hsound := Semantics.Not.models_not.mp (consequence_iff'.mp (Theory.Proof.sound h) ℕ)
  exact fun hW ↦ hsound (nat_models_flt_iff.mpr hW)

end FLTPA
