import OpenProblems.DescUnary.Upper
import OpenProblems.DescUnary.Lower
import Mathlib.Analysis.Real.Sqrt

/-!
# 015: Theorem `una:thm:det`

For a structure `𝔐` on `n` elements over `k` unary predicates, with `m = m₂(𝔐)` the
second-largest multiplicity of a complete unary type (zeros and ties counted),

  `3m − 3 ≤ C(𝔐) ≤ 3m + K'_τ √(m+1)`,  with `K'_τ = 2000 (2^k + 2)^4`

(`det_bounds`). The lower bound is `lower_bound` (file `Lower`). For the upper bound, a most
frequent type `π₀` is left out; the distinct multiplicities `e₁ < ⋯ < e_r` of the other realized
types are cut at the gaps `ℓᵢ = eᵢ − eᵢ₋₁`, and each gap into chunks of size at most
`b = ⌊√m⌋ + 1`; these chunks are the blocks of the sentence of `defines_sent`
(section *A defining sentence of size `3m + O_τ(√(m+1))`* of the manuscript). Structures with at
most one element are defined by `∀x P_π(x)`.

Compared with the manuscript, the theorem is proved for all `k` and `n`, including `k = 0` and the
empty structure.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

variable {k n : ℕ}

/-- Two distinct types have at least `m₂(𝔐)` elements each, so `2 m₂(𝔐) ≤ n`. -/
theorem two_mul_m₂_le (I : (uvoc k).Interp (Fin n)) : 2 * m₂ I ≤ n := by
  unfold m₂ second
  by_cases hne : (Finset.univ : Finset (UType k)).offDiag.Nonempty
  · obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image _
      (fun p : UType k × UType k => min (mult I p.1) (mult I p.2)) hne
    have hsup : (Finset.univ.offDiag).sup
        (fun p : UType k × UType k => min (mult I p.1) (mult I p.2)) =
        min (mult I p.1) (mult I p.2) :=
      le_antisymm (Finset.sup_le fun q hq => hpmax q hq)
        (Finset.le_sup (f := fun p : UType k × UType k => min (mult I p.1) (mult I p.2)) hp)
    rw [hsup]
    obtain ⟨-, -, hne'⟩ := Finset.mem_offDiag.mp hp
    have hsum := sum_mult I
    rw [Fintype.card_fin] at hsum
    have h2 : mult I p.1 + mult I p.2 ≤ ∑ π, mult I π := by
      rw [← Finset.sum_pair hne']
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have := min_le_left (mult I p.1) (mult I p.2)
    have := min_le_right (mult I p.1) (mult I p.2)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
    simp

/-- If every element has type `π`, then `∀x P_π(x)` defines the structure. -/
theorem defines_const (I : (uvoc k).Interp (Fin n)) (π : UType k) (hI : ∀ a, typeOf I a = π) :
    DefinesAmongCard (.all 0 (tyF π 0) : Fml (uvoc k)) n I := by
  refine ⟨?_, fun J => ?_⟩
  · intro z hz
    obtain ⟨hz0, hz⟩ := hz
    exact hz0 (free_tyF hz)
  · rw [nonempty_iso_iff_mult J I]
    constructor
    · intro hM σ
      have hJ : ∀ a, typeOf J a = π := by
        intro a
        have := hM (fun _ => a) a
        rw [holds_tyF, Function.update_self] at this
        exact this
      show (Finset.univ.filter fun a => typeOf J a = σ).card =
        (Finset.univ.filter fun a => typeOf I a = σ).card
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hJ a, hI a]
    · intro hm s a
      rw [holds_tyF, Function.update_self]
      by_contra hne
      have h1 : 1 ≤ mult J (typeOf J a) := (mult_pos_iff J _).mpr ⟨a, rfl⟩
      rw [hm] at h1
      obtain ⟨b, hb⟩ := (mult_pos_iff I _).mp h1
      exact hne (hb.symm.trans (hI b))

theorem length_le_sum_of_one_le : ∀ l : List ℕ, (∀ c ∈ l, 1 ≤ c) → l.length ≤ l.sum
  | [], _ => le_refl _
  | c :: l, h => by
    have h1 := length_le_sum_of_one_le l (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have h2 := h c List.mem_cons_self
    simp only [List.length_cons, List.sum_cons]
    omega

theorem div_sqrt_le (m : ℕ) : m / (Nat.sqrt m + 1) ≤ Nat.sqrt m := by
  have h := Nat.lt_succ_sqrt m
  have : m / (Nat.sqrt m + 1) < Nat.sqrt m + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact h
  omega

theorem poly_bound (P Q : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    11 * (P + Q) + 15 + Q * (4 * Q + 7) + 6 + 8 * (Q * (4 * Q + 2 * (P + Q) + 15 +
      Q * Q * (4 * (P + Q) + 2 * Q + 6 * P + 23)) + Q + 2) ≤ 1000 * Q ^ 4 * P := by
  have q2 : Q ≤ Q ^ 2 := by nlinarith
  have q3 : Q ^ 2 ≤ Q ^ 3 := by
    rw [show Q ^ 3 = Q ^ 2 * Q by ring]; exact Nat.le_mul_of_pos_right _ hQ
  have q4 : Q ^ 3 ≤ Q ^ 4 := by
    rw [show Q ^ 4 = Q ^ 3 * Q by ring]; exact Nat.le_mul_of_pos_right _ hQ
  have p1 : Q ^ 4 ≤ Q ^ 4 * P := Nat.le_mul_of_pos_right _ hP
  have p2 : P ≤ Q ^ 4 * P := Nat.le_mul_of_pos_left _ (by positivity)
  have p3 : P * Q ≤ Q ^ 4 * P := by
    have : P * Q ≤ P * Q ^ 4 := Nat.mul_le_mul_left _ (by omega)
    linarith [Nat.mul_comm P (Q ^ 4)]
  have p4 : P * Q ^ 3 ≤ Q ^ 4 * P := by
    have : P * Q ^ 3 ≤ P * Q ^ 4 := Nat.mul_le_mul_left _ q4
    linarith [Nat.mul_comm P (Q ^ 4)]
  nlinarith

/-- **Upper bound of Theorem `una:thm:det`** in integer form:
`C(𝔐) ≤ 3m + 1000 (2^k + 2)^4 (⌊√m⌋ + 1)`. -/
theorem upper_bound_nat (I : (uvoc k).Interp (Fin n)) :
    C I ≤ 3 * m₂ I + 1000 * (2 ^ k + 2) ^ 4 * (Nat.sqrt (m₂ I) + 1) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ k + 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Nat.sqrt (m₂ I) + 1 := ⟨_, rfl⟩
  rw [← hQ, ← hP]
  have hk : k < 2 ^ k := Nat.lt_pow_self (by norm_num)
  have hQ1 : 1 ≤ Q := by omega
  have hP1 : 1 ≤ P := by omega
  by_cases hn : 2 ≤ n
  · -- a most frequent type
    obtain ⟨π₀, -, hπ₀⟩ := Finset.exists_max_image (Finset.univ : Finset (UType k)) (mult I)
      ⟨fun _ => false, Finset.mem_univ _⟩
    have hle : ∀ π, π ≠ π₀ → mult I π ≤ m₂ I := by
      intro π hπ
      have := min_le_second (mult I) hπ
      rw [min_eq_left (hπ₀ π (Finset.mem_univ π))] at this
      exact this
    -- the distinct multiplicities of the other realized types, in increasing order
    obtain ⟨es, hes⟩ : ∃ es, es = Finset.sort
        ((Finset.univ.filter fun π : UType k => 1 ≤ mult I π ∧ π ≠ π₀).image (mult I))
        (fun a b => a ≤ b) := ⟨_, rfl⟩
    have hsorted : List.Pairwise (· ≤ ·) (0 :: es) := by
      rw [List.pairwise_cons]
      refine ⟨fun _ _ => Nat.zero_le _, ?_⟩
      rw [hes]
      exact Finset.pairwise_sort _ _
    have hmemes : ∀ e, e ∈ es ↔ ∃ π, (1 ≤ mult I π ∧ π ≠ π₀) ∧ mult I π = e := by
      intro e
      rw [hes, Finset.mem_sort, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hesle : ∀ e ∈ es, e ≤ m₂ I := by
      intro e he
      obtain ⟨π, ⟨_, hπ⟩, rfl⟩ := (hmemes e).mp he
      exact hle π hπ
    have hesl : es.length ≤ 2 ^ k := by
      rw [hes, Finset.length_sort, ← card_utype k]
      exact le_trans Finset.card_image_le (Finset.card_le_univ _)
    -- the blocks
    obtain ⟨caps, hcaps⟩ : ∃ caps, caps = capsOf P (diffs 0 es) := ⟨_, rfl⟩
    have hlsum : (diffs 0 es).sum ≤ m₂ I := by
      have := diffs_sum 0 es (m₂ I) hsorted (Nat.zero_le _) hesle
      omega
    have hsum : caps.sum ≤ m₂ I := by rw [hcaps, sum_capsOf]; exact hlsum
    have hmem : ∀ c ∈ caps, 1 ≤ c ∧ c ≤ P := by rw [hcaps]; exact mem_capsOf (by omega) _
    have hHS : caps.length ≤ caps.sum := length_le_sum_of_one_le caps fun c hc => (hmem c hc).1
    have hn2 := two_mul_m₂_le I
    have hHn : caps.length + 1 ≤ n := by omega
    have hex : ∀ π, ∃ h, 1 ≤ mult I π → π ≠ π₀ → h ≤ caps.length ∧ pre caps h = mult I π := by
      intro π
      by_cases hπ : 1 ≤ mult I π ∧ π ≠ π₀
      · obtain ⟨q, hq⟩ := diffs_prefix 0 es hsorted _ ((hmemes _).mpr ⟨π, hπ, rfl⟩)
        obtain ⟨h, hh, hpre⟩ := prefix_capsOf P (diffs 0 es) q
        refine ⟨h, fun _ _ => ⟨by rw [hcaps]; exact hh, ?_⟩⟩
        rw [hcaps]
        unfold pre
        rw [hpre]
        omega
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hπ⟩
    choose hOf hOfspec using hex
    obtain ⟨φ, hφ, hsize⟩ := defines_sent I π₀ caps P hOf hn hHn hOfspec
    -- the counts
    have hR : (realized I).length ≤ 2 ^ k := by
      unfold realized
      rw [Finset.length_toList, ← card_utype k]
      exact Finset.card_le_univ _
    have hR' : (realizedNot I π₀).length ≤ 2 ^ k := by
      unfold realizedNot
      rw [Finset.length_toList, ← card_utype k]
      exact Finset.card_le_univ _
    have hH : caps.length ≤ P + Q := by
      have h1 := length_capsOf P (diffs 0 es)
      rw [← hcaps, length_diffs] at h1
      have h2 : (diffs 0 es).sum / P ≤ m₂ I / P := Nat.div_le_div_right hlsum
      have h3 := div_sqrt_le (m₂ I)
      rw [← hP] at h3
      omega
    have hV : (capVals P caps).length ≤ Q := by
      have := length_filter_capsOf P (diffs 0 es)
      rw [← hcaps, length_diffs] at this
      simp only [capVals, List.length_cons]
      omega
    have hsupp : (suppF k (realized I)).size ≤ Q * (4 * Q + 7) + 6 := by
      calc _ ≤ (realized I).length * (4 * k + 7) + 6 := size_suppF _
        _ ≤ Q * (4 * Q + 7) + 6 := by gcongr <;> omega
    have hB : ∀ π ∈ realizedNot I π₀, (typeChecks k caps P π (hOf π)).size ≤
        4 * Q + 2 * (P + Q) + 15 + Q * Q * (4 * (P + Q) + 2 * Q + 6 * P + 23) := by
      intro π hπ
      obtain ⟨h1, h2⟩ := mem_realizedNot.mp hπ
      have hh := (hOfspec π h1 h2).1
      calc _ ≤ 4 * k + 2 * hOf π + 15 + (capVals P caps).length * (capVals P caps).length *
            (4 * hOf π + 2 * k + 6 * P + 23) :=
            size_typeChecks k caps P (fun c hc => (hmem c hc).2) π (hOf π)
        _ ≤ _ := by gcongr <;> omega
    have hΦ : (PhiF k caps P (realizedNot I π₀) hOf).size ≤ Q * (4 * Q + 2 * (P + Q) + 15 +
        Q * Q * (4 * (P + Q) + 2 * Q + 6 * P + 23)) + Q + 2 := by
      calc _ ≤ _ := size_PhiF k caps P (realizedNot I π₀) hOf _ hB
        _ ≤ _ := by gcongr <;> omega
    have hpoly := poly_bound P Q hP1 hQ1
    have hC := C_le hφ
    linarith
  · -- at most one element
    obtain ⟨π, hπ⟩ : ∃ π : UType k, ∀ a : Fin n, typeOf I a = π := by
      rcases Nat.lt_or_ge n 1 with h | h
      · exact ⟨fun _ => false, fun a => absurd a.2 (by omega)⟩
      · exact ⟨typeOf I ⟨0, by omega⟩, fun a => congrArg (typeOf I)
          (Fin.ext (by have := a.isLt; show a.val = 0; omega))⟩
    have h1 := C_le (defines_const I π hπ)
    have h2 := size_tyF_le π 0
    simp only [Fml.size] at h1
    have h3 : Q ≤ Q ^ 4 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by norm_num)
    have h4 : Q ^ 4 ≤ Q ^ 4 * P := Nat.le_mul_of_pos_right _ hP1
    nlinarith

/-- The constant `K'_τ = 2000 (2^k + 2)^4` of Theorem `una:thm:det` for `k` unary predicates. -/
noncomputable def Kdet (k : ℕ) : ℝ := 2000 * ((2 : ℝ) ^ k + 2) ^ 4

/-- **Theorem `una:thm:det`.** For every structure `𝔐` on `n` elements over `k` unary predicates,
with `m = m₂(𝔐)` its second-largest type multiplicity (zeros and ties counted),

  `3m − 3 ≤ C(𝔐) ≤ 3m + K'_τ √(m+1)`,  `K'_τ = 2000 (2^k + 2)^4`.

`C(𝔐)` is the least size of a sentence defining `𝔐` among the structures on `n` elements; such a
sentence exists (`exists_C`). -/
theorem det_bounds (I : (uvoc k).Interp (Fin n)) :
    3 * (m₂ I : ℝ) - 3 ≤ C I ∧ (C I : ℝ) ≤ 3 * m₂ I + Kdet k * Real.sqrt (m₂ I + 1) := by
  constructor
  · have h := lower_bound I
    have : (3 * m₂ I : ℝ) ≤ C I + 3 := by exact_mod_cast h
    linarith
  · have h := upper_bound_nat I
    have hcast : (C I : ℝ) ≤ 3 * m₂ I + 1000 * ((2 : ℝ) ^ k + 2) ^ 4 *
        (Nat.sqrt (m₂ I) + 1) := by exact_mod_cast h
    have hs : (Nat.sqrt (m₂ I) : ℝ) + 1 ≤ 2 * Real.sqrt (m₂ I + 1) := by
      have h1 : (Nat.sqrt (m₂ I) : ℝ) ≤ Real.sqrt (m₂ I) := Real.nat_sqrt_le_real_sqrt
      have h2 : Real.sqrt (m₂ I) ≤ Real.sqrt (m₂ I + 1) := Real.sqrt_le_sqrt (by linarith)
      have h0 : (0 : ℝ) ≤ m₂ I := Nat.cast_nonneg _
      have h3 : (1 : ℝ) ≤ Real.sqrt (m₂ I + 1) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (m₂ I + 1) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hK : (0 : ℝ) ≤ 1000 * ((2 : ℝ) ^ k + 2) ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left hs hK
    unfold Kdet
    nlinarith

end DescUnary

end OpenProblems
