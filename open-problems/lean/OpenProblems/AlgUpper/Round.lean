import OpenProblems.AlgUpper.Defs
import Mathlib.Data.Fintype.Pigeonhole

/-!
# 001, upper bound: empty gaps

The two pigeonhole arguments of the proof of Lemma `alg:quant:pump`.

* **Rounding a profile** (`exists_round`). Among the `d + 1` disjoint open intervals between the
  iterates `u₀ = w`, `u_{i+1} = u_i^c` of a profile with at most `d` coordinates, one contains no
  coordinate. Every coordinate is then at most `u = u_i ≤ w^{c^d}` or at least `u^c`.
* **Gaps in cardinalities** (`exists_gap_eight`). For at most `L` numbers and `y ≥ 1` there is `t`
  with `y ≤ t ≤ y^{8^L}` such that every number is at most `t` or at least `t⁸`.
-/

noncomputable section

namespace OpenProblems

namespace AlgUpper

/-- Pigeonhole: for a monotone sequence `f` and at most `N` values, some interval
`(f j, f (j+1))` with `j ≤ N` contains none of them. -/
theorem exists_gap {ι : Type*} [Fintype ι] (v : ι → ℕ∞) (f : ℕ → ℕ) (hf : Monotone f) :
    ∃ j ≤ Fintype.card ι, ∀ i, v i ≤ f j ∨ ((f (j + 1) : ℕ) : ℕ∞) ≤ v i := by
  by_contra hcon
  push_neg at hcon
  choose g hg using hcon
  have hcard : Fintype.card ι < Fintype.card (Fin (Fintype.card ι + 1)) := by simp
  let G : Fin (Fintype.card ι + 1) → ι := fun j => g j (by omega)
  obtain ⟨j, j', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt G hcard
  have key : ∀ a b : Fin (Fintype.card ι + 1), a < b → G a = G b → False := by
    intro a b hab hg'
    have hab' : (a : ℕ) < b := hab
    have h1 : ((f a : ℕ) : ℕ∞) < v (G a) ∧ v (G a) < f (a + 1) := hg a (by omega)
    have h2 : ((f b : ℕ) : ℕ∞) < v (G b) ∧ v (G b) < f (b + 1) := hg b (by omega)
    rw [hg'] at h1
    have hmono : ((f (a + 1) : ℕ) : ℕ∞) ≤ f b := by
      exact_mod_cast hf (show (a : ℕ) + 1 ≤ b by omega)
    exact absurd (lt_of_lt_of_le h1.2 hmono) (not_lt.mpr h2.1.le)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key j j' hlt heq
  · exact key j' j hlt heq.symm

/-- **Rounding a profile.** With `w ≥ 1` and `c ≥ 1`, some `u` with `w ≤ u ≤ w^{c^{|ι|}}` separates
the coordinates: each is at most `u` or at least `u^c`. -/
theorem exists_round {ι : Type*} [Fintype ι] (p : ι → ℕ∞) (w c : ℕ) (hw : 1 ≤ w) (hc : 1 ≤ c) :
    ∃ u, w ≤ u ∧ u ≤ w ^ (c ^ Fintype.card ι) ∧
      ∀ i, p i ≤ u ∨ ((u ^ c : ℕ) : ℕ∞) ≤ p i := by
  have hmono : Monotone (fun j => w ^ (c ^ j)) := by
    intro a b hab
    exact Nat.pow_le_pow_right hw (Nat.pow_le_pow_right hc hab)
  obtain ⟨j, hj, hgap⟩ := exists_gap p (fun j => w ^ (c ^ j)) hmono
  refine ⟨w ^ (c ^ j), ?_, hmono hj, ?_⟩
  · calc w = w ^ 1 := (pow_one w).symm
      _ ≤ w ^ (c ^ j) := Nat.pow_le_pow_right hw (Nat.one_le_pow _ _ hc)
  · intro i
    rcases hgap i with h | h
    · exact Or.inl h
    · right
      have : w ^ (c ^ (j + 1)) = (w ^ (c ^ j)) ^ c := by rw [pow_succ, pow_mul]
      simpa [this] using h

/-- **Gaps in cardinalities.** For `y ≥ 1`, some `t` with `y ≤ t ≤ y^{8^{|ι|}}` has every value at
most `t` or at least `t⁸`. -/
theorem exists_gap_eight {ι : Type*} [Fintype ι] (v : ι → ℕ∞) (y : ℕ) (hy : 1 ≤ y) :
    ∃ t, y ≤ t ∧ t ≤ y ^ (8 ^ Fintype.card ι) ∧ ∀ i, v i ≤ t ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ v i :=
  exists_round v y 8 hy (by norm_num)

end AlgUpper

end OpenProblems
