import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Offsets with unique directed differences (manuscript 004, §"A finite system of block copies")

The manuscript takes `d_i = 2(L+1)²·i + i²` for `0 ≤ i ≤ L` and `M = 2·d_L + 1`. It says the directed
nonzero differences `d_i − d_j` are distinct modulo `M`: dividing by `2(L+1)²` recovers `i − j` as
quotient and `i² − j²` as remainder. Here this is `off_diff_inj`, proved via
`d_i − d_j = (i − j)(2(L+1)² + i + j)`.

**Not yet author-audited.**
-/

namespace Dissertation

namespace UGF

/-- The offsets `d_i = 2(L+1)²·i + i²`. -/
def off (L i : ℕ) : ℕ := 2 * (L + 1) ^ 2 * i + i ^ 2

/-- The modulus `M = 2·d_L + 1`. -/
def modulus (L : ℕ) : ℕ := 2 * off L L + 1

theorem off_zero (L : ℕ) : off L 0 = 0 := by simp [off]

theorem off_le {L i : ℕ} (hi : i ≤ L) : off L i ≤ off L L := by
  unfold off
  gcongr

theorem off_lt_modulus {L i : ℕ} (hi : i ≤ L) : off L i < modulus L := by
  have := off_le hi
  unfold modulus
  omega

theorem modulus_pos (L : ℕ) : 0 < modulus L := by
  unfold modulus
  omega

/-- The integer core: the difference `d_p − d_q` (with `p ≠ q`) determines `p` and `q`. -/
theorem off_diff_int {L p q p' q' : ℕ} (hp : p ≤ L) (hq : q ≤ L) (hp' : p' ≤ L) (hq' : q' ≤ L)
    (hpq : p ≠ q) (h : (off L p : ℤ) - off L q = (off L p' : ℤ) - off L q') :
    p = p' ∧ q = q' := by
  unfold off at h
  push_cast at h
  have hp2 : (p : ℤ) ^ 2 ≤ (L : ℤ) ^ 2 := by
    have : (p : ℤ) ≤ L := by exact_mod_cast hp
    nlinarith
  have hq2 : (q : ℤ) ^ 2 ≤ (L : ℤ) ^ 2 := by
    have : (q : ℤ) ≤ L := by exact_mod_cast hq
    nlinarith
  have hp'2 : (p' : ℤ) ^ 2 ≤ (L : ℤ) ^ 2 := by
    have : (p' : ℤ) ≤ L := by exact_mod_cast hp'
    nlinarith
  have hq'2 : (q' : ℤ) ^ 2 ≤ (L : ℤ) ^ 2 := by
    have : (q' : ℤ) ≤ L := by exact_mod_cast hq'
    nlinarith
  set K : ℤ := 2 * ((L : ℤ) + 1) ^ 2 with hK
  have key : ((p : ℤ) - q - (p' - q')) * K = ((p' : ℤ) ^ 2 - q' ^ 2) - (p ^ 2 - q ^ 2) := by
    rw [hK]
    linarith
  have hbound : |((p' : ℤ) ^ 2 - q' ^ 2) - (p ^ 2 - q ^ 2)| < K := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (p : ℤ), sq_nonneg (q : ℤ), sq_nonneg (p' : ℤ),
      sq_nonneg (q' : ℤ)]
  have hKpos : 0 < K := by positivity
  have ha : (p : ℤ) - q - (p' - q') = 0 := by
    by_contra hne
    have h1 : 1 ≤ |(p : ℤ) - q - (p' - q')| := Int.one_le_abs hne
    have h2 : K ≤ |((p : ℤ) - q - (p' - q')) * K| := by
      rw [abs_mul, abs_of_pos hKpos]
      nlinarith
    rw [key] at h2
    linarith
  have hsq : (p : ℤ) ^ 2 - q ^ 2 = p' ^ 2 - q' ^ 2 := by
    rw [ha, zero_mul] at key
    linarith
  have hne : (p : ℤ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
  have hsum : (p : ℤ) + q = p' + q' := by
    have h1 : ((p : ℤ) - q) * (p + q) = ((p : ℤ) - q) * (p' + q') := by
      have e1 : ((p : ℤ) - q) * (p + q) = p ^ 2 - q ^ 2 := by ring
      have e2 : ((p : ℤ) - q) = p' - q' := by linarith
      rw [e1, hsq, e2]
      ring
    exact mul_left_cancel₀ hne h1
  constructor <;> omega

/-- **Unique directed differences modulo `M`.** -/
theorem off_diff_inj {L p q p' q' : ℕ} (hp : p ≤ L) (hq : q ≤ L) (hp' : p' ≤ L) (hq' : q' ≤ L)
    (hpq : p ≠ q)
    (h : (off L p : ZMod (modulus L)) - off L q = (off L p' : ZMod (modulus L)) - off L q') :
    p = p' ∧ q = q' := by
  apply off_diff_int hp hq hp' hq' hpq
  have h' : (((off L p : ℤ) - off L q : ℤ) : ZMod (modulus L)) =
      (((off L p' : ℤ) - off L q' : ℤ) : ZMod (modulus L)) := by
    push_cast
    exact h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h'
  have b1 := off_le hp
  have b2 := off_le hq
  have b3 := off_le hp'
  have b4 := off_le hq'
  have hbound : |((off L p' : ℤ) - off L q') - ((off L p : ℤ) - off L q)| <
      (modulus L : ℤ) := by
    rw [abs_lt]
    unfold modulus
    push_cast
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h' hbound
  linarith

end UGF

end Dissertation
