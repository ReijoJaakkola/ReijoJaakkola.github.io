module

public import FLTPA.Contact.Polynomial
public import FLTPA.Four.Descent

/-!
# Five sufficient polynomial bounds

The contact inequalities for exponent four force all three cofactors to be
one. The fourth-power descent rules this case out in every model. We leave
the other five bounds as explicit hypotheses.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma ContactTerm.four {a g : V} (h : ContactTerm a g 4) : a = g ^ 4 := by
  have hh := (Contact.eval_term (by decide : 4 ≤ 4)).mpr h
  simp [Contact.term] at hh
  obtain ⟨_, _, u, hu, hb⟩ := hh
  have hp : 0 < u := by
    have := h.positive
    rw [hu] at this
    exact pos_of_mul_pos_right this (by simp)
  have he : u = 1 := by
    have hle : u ≤ u ^ 3 := Arithmetic.le_of_dvd (pow_pos hp _) (dvd_pow_self _ (by decide))
    exact le_antisymm (hle.trans hb) (pos_iff_one_le.mp hp)
  rw [hu, he, mul_one]

namespace Contact

theorem no_four_contacts : ContactsExcluded 4 := by
  intro V _ _ _ s he
  have ha := ContactTerm.four (he ▸ s.first : ContactTerm s.a s.g₁ 4)
  have hb := ContactTerm.four (he ▸ s.second : ContactTerm s.b s.g₂ 4)
  have hc := ContactTerm.four (he ▸ s.third : ContactTerm s.c s.g₃ 4)
  apply Four.no_fourth_model s.first.base_pos s.second.base_pos s.third.base_pos
  rw [← ha, ← hb, ← hc, s.equation]

theorem bound_four : ProvesBound (output 4) :=
  (bound_iff_excluded (by decide) (by decide)).mpr no_four_contacts

def FiveBounds : Prop :=
  ∀ e : ℕ, (e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 10) → ProvesBound (output e)

theorem six_of_five (h : FiveBounds) : SixBounds := by
  intro e he
  rcases he with rfl | he
  · exact bound_four
  · exact h e he

theorem height_obstruction_of_five_bounds (h : FiveBounds) : HeightObstruction :=
  height_obstruction_of_six_bounds (six_of_five h)

theorem decides_of_five_bounds (h : FiveBounds) : (𝗣𝗔 ⊢ flt) ∨ (𝗣𝗔 ⊢ ∼flt) :=
  decides_of_height_obstruction (height_obstruction_of_five_bounds h)

end Contact

end FLTPA
