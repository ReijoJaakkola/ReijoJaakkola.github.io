module

public import FLTPA.Crossing.Uncross

/-!
# One precision for every crossing replacement

Track the cumulative exponent of a path. If its weight is too small
we charge the whole current integer value to the absolute error. If
the exponent is too large it is already an exact modular multiple.
Both decisions depend only on the exponent, never on a boundary input.

`d` is the denominator exponent of a single substitution. Use the same
denominator `d+T+H` for the whole expansion. Here `T` is the largest
absolute precision needed, `H` bounds integer values by `2^H`, and `M`
is the required modular precision.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Pruning

open Window

variable {d T H M P t : V} {x y : Signed V}

/-- Removing an entire subtree lying below the window is harmless,
provided its undecoded value is an integer of the given size. -/
lemma below (hx : |x| ≤ scale H) (ht : t < d) (hp : P ≤ T) (M : V) :
    Near (d+T+H) M P (scale t * x) := by
  refine ⟨0, ?_⟩
  rw [mul_zero, _root_.sub_zero, abs_mul, abs_of_pos (scale_pos _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (scale_pos t).le)
    (scale_pos P).le).trans ?_
  rw [← scale_add, ← scale_add, add_right_comm t]
  exact scale_mono (add_le_add (add_le_add ht.le hp) (le_refl H))

lemma above (ht : d+(T+H+M) ≤ t) (P : V) (x : Signed V) :
    Near (d+T+H) M P (scale t * x) := by
  have hh : d+T+H+M ≤ t := le_trans (le_of_eq (by ring)) ht
  obtain ⟨u, rfl⟩ := exists_add_of_le hh
  refine ⟨scale u * x, ?_⟩
  rw [scale_add _ u, mul_assoc, _root_.sub_self, abs_zero, zero_mul]
  exact (scale_pos _).le

lemma kept {R : V} (h : keep d R t = 1) : d ≤ t ∧ t < d+R := by
  unfold keep at h
  constructor
  · by_contra! h'
    simp [flag_off h'] at h
  · by_contra! h'
    simp [flag_on h'] at h

lemma removed (hx : |x| ≤ scale H) (hp : P ≤ T) (ht : keep d (T+H+M) t = 0) :
    Near (d+T+H) M P (scale t * x) := by
  rcases lt_or_ge t d with hh | hh
  · exact below hx hh hp _
  rcases lt_or_ge t (d+(T+H+M)) with h | h
  · simp [keep, flag_on hh, flag_off h] at ht
  · exact above h _ _

/-- A retained path transfers a one-step defect to the common denominator.
Only the sum of the two error budgets and the integer size bound enters. -/
lemma retained (ht : keep d (T+H+M) t = 1) (hp : P ≤ T)
    (hs : Near d (T+H+M) (T+M) (scale d * x - y)) :
    Near (d+T+H) M P (scale t * x - scale (t-d) * y) := by
  obtain ⟨hl,hu⟩ := kept ht
  have he : t-d+d = t := sub_add_self_of_le hl
  have hh : Near (d+T+H) M P (scale (t-d) * (scale d * x - y)) := by
    apply hs.move
    · exact le_add_left (le_of_eq (by ring))
    · rw [add_right_comm, he]
      exact (add_le_add hu.le hp).trans_eq (by ring)
  rw [_root_.mul_sub, ← mul_assoc, ← scale_add, he] at hh
  exact hh

end Pruning
end FLTPA.Crossing
