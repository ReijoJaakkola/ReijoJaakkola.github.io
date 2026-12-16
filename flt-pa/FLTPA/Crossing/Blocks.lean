module

public import FLTPA.Crossing.Obstruction

/-!
# Testing only exact blocks

Take a block size `b = 2^e ≥ 4D`. The two lists in Theorem 6.3 use powers
of two, so all sufficiently large tested widths have the form `b * 2^m`.
There is no leftover factor. At these widths even arbitrary dyadic row
coefficients can be allowed, with no uniform bound on the denominator.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A relaxation of the necessary estimate for comparison at block size
`b`, after expanding the words of the direct sum. There are at most `2^n`
original terms and at most `2^n` words per term. The row coefficients are
unrestricted dyadics, with a common denominator for each list. -/
def BlockTest (a C b n : V) : Prop :=
  ∃ (L : V) (s : Trial V), s.n ≤ Exp.exp n * Exp.exp n ∧ s.Fits (b*n) ∧
    s.Bounded (b*n) (scale (C*n)) ∧ s.Close (b*n) L (a*n)

lemma BlockTest.to_F {A C b D n : V} (hd : 0 < D) (hb : 4*D ≤ b) (hn : 0 < n)
    (ht : threshold C D ≤ b*n) (h : BlockTest ((A+1)*b) C b n) : F A D (b*n) := by
  obtain ⟨L, s, hsize, hf, he, hc⟩ := h
  have hb' : 0 < b := (mul_pos (by norm_num) hd).trans_le hb
  have hk : 0 < b*n := mul_pos hb' hn
  have hcount : n+n ≤ b*n/(2*D) := by
    apply le_quotient (mul_pos (by simp) hd)
    rw [show 2*D*(n+n) = 4*D*n by ring]
    exact Arithmetic.mul_le_mul_right hb
  refine normalize hd hk ?_ ?_ (s.expandRows_fits hf (C*n))
    (s.expandRows_bounded (b*n) (C*n)) (Trial.expandRows_close he hc)
  · rw [mul_assoc, add_mul, one_mul]
  · change s.n * (C*n+1)^4 ≤ _
    rw [mul_comm]
    apply le_trans _ (digit_count hd ht)
    have h₁ : (C*n+1)^4 ≤ (C*(b*n)+1)^4 :=
      pow_le_pow_left₀ (by simp) (add_le_add
        (Arithmetic.mul_le_mul_left (Arithmetic.le_mul_of_pos_left hb')) (le_refl _)) _
    have h₂ : s.n ≤ Exp.exp (b*n/(2*D)) :=
      hsize.trans (by rw [← exp_add]; exact exp_monotone_le.mpr hcount)
    exact mul_le_mul h₁ h₂ (by simp) (by simp)

lemma BadScales.large_power {A D T i j : V} (h : BadScales A D T i j) (B : V) :
    ∃ u, B < Exp.exp u ∧ ¬F A D (Exp.exp u) := by
  let t := T + (i+j+B)
  obtain ⟨r, _, h₁ | h₂⟩ := h t (by unfold t; simp)
  · have hh : i+B ≤ t := le_add_left (add_le_add (by simp) (le_refl _))
    exact ⟨_, testWidth_gt hh 100 r, h₁⟩
  · have hh : j+B ≤ t := le_add_left (add_le_add (by simp) (le_refl _))
    exact ⟨_, testWidth_gt hh 10000 r, h₂⟩

/-- No remainder construction is needed. The failure occurs on arbitrarily
large powers of two in the number of blocks itself. -/
theorem BadScales.exact_blocks {A D T i j e : V} (hd : 0 < D) (h : BadScales A D T i j)
    (he : 4*D ≤ Exp.exp e) (C N : V) :
    ∃ m, N < Exp.exp m ∧ ¬BlockTest ((A+1)*Exp.exp e) C (Exp.exp e) (Exp.exp m) := by
  let b := Exp.exp e
  obtain ⟨u,hu,hbad⟩ := h.large_power (threshold C D + b*(N+1))
  have hb : b ≤ b*(N+1) := Arithmetic.le_mul_of_pos_right (by simp)
  have he' : e ≤ u :=
    exp_monotone_le.mp ((le_add_left hb).trans hu.le)
  obtain ⟨m,hm⟩ := exists_add_of_le he'
  rw [hm, exp_add] at hu hbad
  have hn : N+1 < Exp.exp m :=
    Arithmetic.lt_of_mul_lt_mul_left (lt_of_le_of_lt (le_add_left (le_refl _)) hu)
  exact ⟨m, lt_trans (by simp) hn, fun ht ↦ hbad
    (BlockTest.to_F hd he (exp_pos _) (le_trans (by simp) hu.le) ht)⟩

/-- Only powers of two are needed in this weakening of the blocked comparison. -/
def PowerComparison (b : V) : Prop :=
  ∀ a : V, 0 < a → ∃ C N : V, ∀ m : V, N < Exp.exp m → BlockTest a C b (Exp.exp m)

theorem BadScales.not_powerComparison {A D T i j e : V} (hd : 0 < D)
    (h : BadScales A D T i j) (he : 4*D ≤ Exp.exp e) : ¬PowerComparison (Exp.exp e) := by
  intro hc
  obtain ⟨C,N,hN⟩ := hc ((A+1)*Exp.exp e) (mul_pos (by simp) (exp_pos _))
  obtain ⟨m,hm,hh⟩ := h.exact_blocks hd he C N
  exact hh (hN m hm)

end FLTPA.Crossing
