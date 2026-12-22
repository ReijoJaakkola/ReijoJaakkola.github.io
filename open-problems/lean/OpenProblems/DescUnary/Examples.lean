import OpenProblems.DescUnary.Det
import Mathlib.Data.Fintype.Fin

/-!
# 015: the examples and side claims around Theorem `una:thm:det`

* `figure_example`: the example of the figure *Shared table for unary multiplicities*: the
  non-largest multiplicities `3, 7, 9` with block capacity at most `3` give the blocks
  `3, 3, 1, 2`, and the prefixes ending after `1`, `3` and `4` blocks have sums `3`, `7`, `9`.
* `size_tableD_eq`: the table `D(z, y)` of equation `una:eq:table` with `H` blocks of total
  capacity `S` (all blocks non-empty, `H ≥ 1`) has `S + H` atoms and `S + H − 1` binary
  connectives, so size `2S + 2H − 1`.
* `example_m_3m`: one predicate and counts `(m, 3m)`: `3m − 3 ≤ C(𝔐) ≤ 3m + K'_τ √(m+1)`, so
  `C(𝔐) = 3m + O(√m)`.
* `not_additive_tight`: the earlier upper bound `3 min(m₁, 2m) + O_τ(1)` of
  Jaakkola–Kuusisto–Vilander (the cited Theorem 1 there) is not tight up to an additive
  constant: no constant `c` satisfies `3 min(m₁, 2m) ≤ C(𝔐) + c` for all structures, already for
  one predicate (witnesses: the counts `(N², 3N²)`).
* `not_additive_tight_boundary`: the same failure on structures with `m₁ = 2m` (the counts
  `(N², 2N²)`), so it does not depend on which term of the minimum is active.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

variable {k : ℕ}

/-! ## The figure -/

/-- **The figure.** With block capacity at most `3`, the non-largest multiplicities `3, 7, 9` are
split into blocks of lengths `3, 3, 1, 2`, and the prefixes of `1`, `3` and `4` blocks describe the
three counts. -/
theorem figure_example :
    capsOf 3 (diffs 0 [3, 7, 9]) = [3, 3, 1, 2] ∧
      pre [3, 3, 1, 2] 1 = 3 ∧ pre [3, 3, 1, 2] 3 = 7 ∧ pre [3, 3, 1, 2] 4 = 9 := by
  decide

/-! ## The size of the table -/

theorem size_bigOr_add_one {σ : Vocab} (L : List (Fml σ)) (hL : L ≠ []) :
    (bigOr L).size + 1 = (L.map Fml.size).sum + L.length := by
  cases L with
  | nil => exact absurd rfl hL
  | cons φ l =>
    rw [size_bigOr_cons]
    simp only [List.length_cons]
    omega

theorem size_tableRows_eq (X0 : ℕ) (cs : List ℕ) : ∀ i p, (∀ c ∈ cs, 1 ≤ c) →
    ((tableRows k X0 cs i p).map Fml.size).sum = 2 * cs.sum + cs.length ∧
      (tableRows k X0 cs i p).length = cs.length := by
  induction cs with
  | nil => intro i p _; simp [tableRows]
  | cons c cs ih =>
    intro i p hcs
    obtain ⟨h1, h2⟩ := ih (i + 1) (p + c) fun d hd => hcs d (List.mem_cons_of_mem _ hd)
    have hc : 1 ≤ c := hcs c List.mem_cons_self
    have hatoms := size_bigOr_add_one
      ((List.range' p c).map fun q => (Fml.eq 4 (X0 + q) : Fml (uvoc k)))
      (by
        intro h
        rw [List.map_eq_nil_iff, List.range'_eq_nil_iff] at h
        omega)
    rw [sum_size_atoms _ _ (fun _ => rfl), List.length_map, List.length_range'] at hatoms
    simp only [tableRows, List.map_cons, List.sum_cons, List.length_cons, Fml.size, h1, h2]
    constructor
    · omega
    · trivial

/-- **The size of the table.** With `H ≥ 1` non-empty blocks of total capacity `S`, the table
`D(z, y)` has `S + H` atoms and `S + H − 1` binary connectives: its size is `2S + 2H − 1`. -/
theorem size_tableD_eq (caps : List ℕ) (hne : caps ≠ []) (hcaps : ∀ c ∈ caps, 1 ≤ c) :
    (tableD k caps).size + 1 = 2 * caps.sum + 2 * caps.length := by
  obtain ⟨h1, h2⟩ := size_tableRows_eq (k := k) (caps.length + 6) caps 0 0 hcaps
  have hrows : tableRows k (caps.length + 6) caps 0 0 ≠ [] := by
    intro h
    rw [h, List.length_nil] at h2
    exact hne (List.length_eq_zero_iff.mp h2.symm)
  have := size_bigOr_add_one _ hrows
  unfold tableD
  omega

/-! ## One predicate with counts `(a, b)` -/

/-- The type in which the predicate holds. -/
def tT : UType 1 := fun _ => true

/-- The type in which the predicate fails. -/
def tF : UType 1 := fun _ => false

theorem tT_ne_tF : tT ≠ tF := by
  intro h
  have := congrFun h 0
  simp [tT, tF] at this

theorem utype1_cases (π : UType 1) : π = tT ∨ π = tF := by
  cases h : π 0
  · right
    funext i
    rw [Subsingleton.elim i 0, h]
    rfl
  · left
    funext i
    rw [Subsingleton.elim i 0, h]
    rfl

/-- The largest multiplicity `m₁(𝔐)`. -/
noncomputable def m₁ {A : Type*} [Fintype A] (I : (uvoc k).Interp A) : ℕ :=
  Finset.univ.sup (mult I)

theorem second_utype1 (f : UType 1 → ℕ) : second f = min (f tT) (f tF) := by
  apply le_antisymm
  · unfold second
    refine Finset.sup_le fun p hp => ?_
    obtain ⟨-, -, hp⟩ := Finset.mem_offDiag.mp hp
    rcases utype1_cases p.1 with h1 | h1 <;> rcases utype1_cases p.2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hp
    · rw [h1, h2]
    · rw [h1, h2, min_comm]
    · exact absurd (h1.trans h2.symm) hp
  · exact min_le_second f tT_ne_tF

theorem sup_utype1 (f : UType 1 → ℕ) : Finset.univ.sup f = max (f tT) (f tF) := by
  apply le_antisymm
  · refine Finset.sup_le fun π _ => ?_
    rcases utype1_cases π with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))

/-- The structure on `a + b` elements in which the predicate holds at exactly the first `a`
elements. -/
def twoCount (a b : ℕ) : (uvoc 1).Interp (Fin (a + b)) := fun _ v => (v 0).val < a

theorem typeOf_twoCount (a b : ℕ) (x : Fin (a + b)) :
    typeOf (twoCount a b) x = if x.val < a then tT else tF := by
  funext i
  rw [Subsingleton.elim i 0]
  apply Bool.eq_iff_iff.mpr
  rw [typeOf_eq_true]
  show x.val < a ↔ _
  by_cases h : x.val < a
  · simp [h, tT]
  · simp [h, tF]

theorem mult_twoCount_tT (a b : ℕ) : mult (twoCount a b) tT = a := by
  unfold mult
  have e : (Finset.univ.filter fun x : Fin (a + b) => typeOf (twoCount a b) x = tT) =
      Finset.univ.filter fun x : Fin (a + b) => x.val < a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, typeOf_twoCount]
    by_cases h : x.val < a
    · simp [h]
    · simp only [h, ite_false, iff_false]
      exact tT_ne_tF.symm
  rw [e, Fin.card_filter_val_lt]
  omega

theorem mult_twoCount_tF (a b : ℕ) : mult (twoCount a b) tF = b := by
  have hsum := sum_mult (twoCount a b)
  rw [Fintype.card_fin] at hsum
  have h2 : ∑ π : UType 1, mult (twoCount a b) π =
      mult (twoCount a b) tT + mult (twoCount a b) tF := by
    have huniv : (Finset.univ : Finset (UType 1)) = {tT, tF} := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact utype1_cases π
    rw [huniv, Finset.sum_pair tT_ne_tF]
  rw [h2, mult_twoCount_tT] at hsum
  omega

theorem m₂_twoCount (a b : ℕ) : m₂ (twoCount a b) = min a b := by
  unfold m₂
  rw [second_utype1, mult_twoCount_tT, mult_twoCount_tF]

theorem m₁_twoCount (a b : ℕ) : m₁ (twoCount a b) = max a b := by
  unfold m₁
  rw [sup_utype1, mult_twoCount_tT, mult_twoCount_tF]

/-- **Counts `(m, 3m)` with one predicate:** `3m − 3 ≤ C(𝔐) ≤ 3m + K'_τ √(m+1)`, so the
complexity is `3m + O(√m)`, while `3 min(m₁, 2m) = 6m`. -/
theorem example_m_3m (m : ℕ) :
    (3 * (m : ℝ) - 3 ≤ C (twoCount m (3 * m)) ∧
      (C (twoCount m (3 * m)) : ℝ) ≤ 3 * m + Kdet 1 * Real.sqrt (m + 1)) ∧
      3 * min (m₁ (twoCount m (3 * m))) (2 * m₂ (twoCount m (3 * m))) = 6 * m := by
  have h := det_bounds (twoCount m (3 * m))
  rw [m₂_twoCount, min_eq_left (show m ≤ 3 * m by omega)] at h
  refine ⟨h, ?_⟩
  rw [m₁_twoCount, m₂_twoCount, min_eq_left (show m ≤ 3 * m by omega),
    max_eq_right (show m ≤ 3 * m by omega), min_eq_right (show 2 * m ≤ 3 * m by omega)]
  ring

/-- **The additive-tightness conjecture fails.** There is no constant `c` such that
`3 min(m₁, 2m) ≤ C(𝔐) + c` for every structure over one unary predicate: for the counts
`(N², 3N²)`, `3 min(m₁, 2m) = 6N²` while `C(𝔐) ≤ 3N² + O(N)`. -/
theorem not_additive_tight :
    ¬ ∃ c : ℝ, ∀ (n : ℕ) (I : (uvoc 1).Interp (Fin n)),
      3 * (min (m₁ I) (2 * m₂ I) : ℝ) ≤ C I + c := by
  rintro ⟨c, hc⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Nat.ceil |c| + 256002 := ⟨_, rfl⟩
  have h1 := hc _ (twoCount (N ^ 2) (3 * N ^ 2))
  have h2 := upper_bound_nat (twoCount (N ^ 2) (3 * N ^ 2))
  rw [m₂_twoCount, min_eq_left (show N ^ 2 ≤ 3 * N ^ 2 by omega), Nat.sqrt_eq'] at h2
  rw [m₁_twoCount, m₂_twoCount, min_eq_left (show N ^ 2 ≤ 3 * N ^ 2 by omega),
    max_eq_right (show N ^ 2 ≤ 3 * N ^ 2 by omega)] at h1
  have h2' : (C (twoCount (N ^ 2) (3 * N ^ 2)) : ℝ) ≤ 3 * (N : ℝ) ^ 2 + 256000 * (N + 1) := by
    have : (C (twoCount (N ^ 2) (3 * N ^ 2)) : ℝ) ≤
        ((3 * N ^ 2 + 1000 * (2 ^ 1 + 2) ^ 4 * (N + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    linarith
  have h1' : 3 * (2 * (N : ℝ) ^ 2) ≤ C (twoCount (N ^ 2) (3 * N ^ 2)) + c := by
    have hmin : min ((3 * N ^ 2 : ℕ) : ℝ) (2 * ((N ^ 2 : ℕ) : ℝ)) = 2 * (N : ℝ) ^ 2 := by
      push_cast
      apply min_eq_right
      nlinarith [sq_nonneg (N : ℝ)]
    rw [hmin] at h1
    exact h1
  have hNc : |c| + 256002 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil |c|]
  have hc' := le_abs_self c
  have hN0 : (0 : ℝ) ≤ |c| := abs_nonneg c
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hprod : (|c| + 256002) * (N : ℝ) ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right hNc hNn
  have hcN : 0 ≤ |c| * (N : ℝ) := mul_nonneg hN0 hNn
  nlinarith

/-- **The failure on the boundary `m₁ = 2m`.** For every constant `c` there is a structure over one
unary predicate with `m₁ = 2m` and `C(𝔐) + c < 3 min(m₁, 2m) = 6m`: the counts `(N², 2N²)`. So
the additive-tightness conjecture fails whichever of the two terms of the minimum is active. -/
theorem not_additive_tight_boundary (c : ℝ) :
    ∃ (n : ℕ) (I : (uvoc 1).Interp (Fin n)), m₁ I = 2 * m₂ I ∧
      (C I : ℝ) + c < 3 * (min (m₁ I) (2 * m₂ I) : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Nat.ceil |c| + 256002 := ⟨_, rfl⟩
  refine ⟨_, twoCount (N ^ 2) (2 * N ^ 2), ?_, ?_⟩
  · rw [m₁_twoCount, m₂_twoCount, min_eq_left (show N ^ 2 ≤ 2 * N ^ 2 by omega),
      max_eq_right (show N ^ 2 ≤ 2 * N ^ 2 by omega)]
  · have h2 := upper_bound_nat (twoCount (N ^ 2) (2 * N ^ 2))
    rw [m₂_twoCount, min_eq_left (show N ^ 2 ≤ 2 * N ^ 2 by omega), Nat.sqrt_eq'] at h2
    rw [m₁_twoCount, m₂_twoCount, min_eq_left (show N ^ 2 ≤ 2 * N ^ 2 by omega),
      max_eq_right (show N ^ 2 ≤ 2 * N ^ 2 by omega)]
    have h2' : (C (twoCount (N ^ 2) (2 * N ^ 2)) : ℝ) ≤ 3 * (N : ℝ) ^ 2 + 256000 * (N + 1) := by
      have : (C (twoCount (N ^ 2) (2 * N ^ 2)) : ℝ) ≤
          ((3 * N ^ 2 + 1000 * (2 ^ 1 + 2) ^ 4 * (N + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      linarith
    have hmin : min ((2 * N ^ 2 : ℕ) : ℝ) (2 * ((N ^ 2 : ℕ) : ℝ)) = 2 * (N : ℝ) ^ 2 := by
      push_cast
      exact min_self _
    rw [hmin]
    have hNc : |c| + 256002 ≤ (N : ℝ) := by
      rw [hN]
      push_cast
      linarith [Nat.le_ceil |c|]
    have hc' := le_abs_self c
    have hN0 : (0 : ℝ) ≤ |c| := abs_nonneg c
    have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hprod : (|c| + 256002) * (N : ℝ) ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right hNc hNn
    have hcN : 0 ≤ |c| * (N : ℝ) := mul_nonneg hN0 hNn
    nlinarith

end DescUnary

end OpenProblems
