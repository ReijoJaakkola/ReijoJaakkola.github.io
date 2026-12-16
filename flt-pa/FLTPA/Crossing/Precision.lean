module

public import FLTPA.Internal.Choice
public import FLTPA.Crossing.Digits

/-!
# Simultaneous absolute and modular errors

`Near L M P x` says that `x / 2^L` is within `2^(-P)` of a multiple
of `2^M`. Separating `M` and `P` covers the crossing test and the final
comparison modulo two. No field or external real approximation is used.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def Near (L M P : V) (x : Signed V) : Prop :=
  ∃ z : Signed V, |x - scale (L+M)*z| * scale P ≤ scale L

namespace Near

variable {L M P L' M' P' h : V} {x y : Signed V}

lemma zero (L M P : V) : Near L M P 0 :=
  ⟨0, by simpa using (scale_pos L).le⟩

lemma neg (hx : Near L M P x) : Near L M P (-x) := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨-z, ?_⟩
  rw [show -x - scale (L+M) * -z = -(x - scale (L+M) * z) by ring, abs_neg]
  exact hz

/-- Move a power of two outside a row, changing the common denominator.
The two inequalities account separately for the two possible losses. -/
lemma move (hx : Near L M P x) (hm : L'+M' ≤ h+(L+M)) (hp : h+P'+L ≤ L'+P) :
    Near L' M' P' (scale h * x) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨r, hr⟩ := exists_add_of_le hm
  refine ⟨scale r * z, ?_⟩
  have he : scale (L'+M') * (scale r * z) = scale h * (scale (L+M)*z) := by
    rw [← mul_assoc, ← scale_add, ← hr, scale_add h, mul_assoc]
  rw [he, ← _root_.mul_sub, abs_mul, abs_of_pos (scale_pos _)]
  apply le_of_mul_le_mul_right _ (scale_pos P)
  calc
    _ = (scale (h+P')) * (|x - scale (L+M)*z| * scale P) := by rw [scale_add h]; ring
    _ ≤ scale (h+P') * scale L := mul_le_mul_of_nonneg_left hz (scale_pos _).le
    _ ≤ _ := by rw [← scale_add, ← scale_add]; exact scale_mono hp

lemma weaken (hx : Near L M P x) (hm : M' ≤ M) (hp : P' ≤ P) : Near L M' P' x := by
  have hh : Near L M' P' (scale 0 * x) := hx.move
    (by simpa using hm) (by simpa [add_comm P' L] using hp)
  simpa using hh

lemma shift {d v : V} (hx : Near L (M+v) (P+v) x)
    (hl : d ≤ h + v) (hu : h ≤ d + v) :
    Near (L+d) M P (scale h * x) := by
  apply hx.move
  · exact (add_le_add (add_le_add (le_refl L) hl) (le_refl M)).trans_eq (by ring)
  · exact (add_le_add (add_le_add hu (le_refl P)) (le_refl L)).trans_eq (by ring)

lemma sign (hx : Near L M P x) (hy : |y| ≤ 1) : Near L M P (y*x) := by
  have ha : y = 0 ∨ y = 1 ∨ y = -1 := by
    rcases lt_trichotomy y 0 with h|h|h
    · have h₁ := one_le_of_pos (neg_pos.mpr h)
      have h₂ := (abs_le.mp hy).1
      exact .inr (.inr (by linarith))
    · exact .inl h
    · exact .inr (.inl (le_antisymm (abs_le.mp hy).2 (one_le_of_pos h)))
  rcases ha with rfl|rfl|rfl
  · rw [zero_mul]; exact zero _ _ _
  · rwa [one_mul]
  · rw [neg_one_mul]; exact hx.neg

lemma add (hx : Near L M (P+1) x) (hy : Near L M (P+1) y) : Near L M P (x+y) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨z+w, ?_⟩
  rw [show x+y-scale (L+M)*(z+w) = (x-scale (L+M)*z)+(y-scale (L+M)*w) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (scale_pos P).le)
  rw [scale_succ] at hz hw
  linarith only [hz,hw]

lemma trans {z : Signed V} (hx : Near L M (P+1) (x-y)) (hy : Near L M (P+1) (y-z)) :
    Near L M P (x-z) := by simpa using hx.add hy

/-- Choose all modular witnesses before adding, even for an internally
finite family of nonstandard length. -/
lemma witnesses {f : V → Signed V} (hf : Integral f) {n : V}
    (h : ∀ i < n, Near L M P (f i)) :
    ∃ z : V → Signed V, Integral z ∧ ∀ i < n,
      |f i - scale (L+M)*z i| * scale P ≤ scale L := by
  let R := fun i z ↦ |f i - scale (L+M)*z| * scale P ≤ scale L
  refine choose_signed (R := R) ?_ h
  have ha := ((hf.compose Numeric.id.fst).sub
    ((Integral.const (scale (L+M))).mul (signedOf_internal Numeric.id.snd))).mul
    (.const (scale P))
  have hb : Integral (fun _ : V ↦ scale L) := .const _
  have aux {a b : V → Prop} (hu : 𝚺ᴬ₁-Predicate a) (hv : 𝚺ᴬ₁-Predicate b) :
      𝚺ᴬ₁-Predicate (fun i ↦ a i ∧ b i) := by definability
  apply (aux (hb.neg.le ha) (ha.le hb)).of_iff
  intro i
  unfold R
  rw [← abs_le, abs_mul, abs_of_pos (scale_pos P)]

/-- An internal sum costs just the bit length of the number of terms
in absolute precision. There is no loss of modular precision. -/
theorem sum {f : V → Signed V} (hf : Integral f) {n a : V} (hn : n ≤ Exp.exp a)
    (h : ∀ i < n, Near L M (P+a) (f i)) : Near L M P (zsum n f) := by
  obtain ⟨z,hz,he⟩ := witnesses hf h
  let q := scale (L+M)
  have hc : Integral (fun _ : V ↦ q) := .const _
  have hg := hf.sub (hc.mul hz)
  have ht := hg.mul (.const (scale (P+a)))
  have hh := abs_zsum_le ht (n := n) (B := scale L) (fun i hi ↦ by
    rw [abs_mul, abs_of_pos (scale_pos _)]
    exact he i hi)
  have hs : zsum n (fun i ↦ f i - q * z i) = zsum n f - q * zsum n z := by
    simp_rw [sub_eq_add_neg, ← neg_mul]
    rw [zsum_add hf ((Integral.const (-q)).mul hz), mul_zsum hz]
  rw [zsum_mul hg, hs, abs_mul, abs_of_pos (scale_pos _), scale_add P, ← mul_assoc] at hh
  refine ⟨zsum n z, le_of_mul_le_mul_right ?_ (scale_pos a)⟩
  exact hh.trans (by
    rw [mul_comm (scale L)]
    exact mul_le_mul_of_nonneg_right (inc_le.mpr hn) (scale_pos L).le)

/-- The arithmetic contradiction at the end of Appendix E. -/
theorem one_impossible (L : V) : ¬Near L 1 1 (scale L) := by
  rintro ⟨z,hz⟩
  have hh : 1 ≤ |(1 : Signed V) - 2*z| := by
    rcases lt_or_ge 0 z with h|h
    · have hp := one_le_of_pos h
      exact le_trans (by linarith only [hp] : 1 ≤ -(1-2*z)) (neg_le_abs _)
    · exact le_trans (by linarith only [h] : 1 ≤ 1-2*z) (le_abs_self _)
  rw [scale_succ, show scale (1:V) = 2 by simp [scale, map_ofNat],
    show scale L - scale L * 2 * z = scale L * (1-2*z) by ring, abs_mul,
    abs_of_pos (scale_pos _)] at hz
  linarith only [hz,mul_le_mul_of_nonneg_left hh (scale_pos L).le,scale_pos L]

theorem diagonal {x y z : Signed V} (h₁ : Near L 1 2 (x-y))
    (h₂ : Near L 1 2 (y-z)) (hd : x = scale L + z) : False := by
  have h : Near L 1 (1+1) (x-y) := by simpa only [one_add_one_eq_two] using h₁
  have h' : Near L 1 (1+1) (y-z) := by simpa only [one_add_one_eq_two] using h₂
  exact one_impossible L (by simpa [hd] using h.trans h')

end Near
end FLTPA.Crossing
