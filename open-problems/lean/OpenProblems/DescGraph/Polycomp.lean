import OpenProblems.DescGraph.Upper
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 014: maximum and average description complexity

*Description complexity beyond graphs*, Theorem `new:polycomp`. Let `τ` be a finite relational
vocabulary of maximum arity `r ≥ 2` and let `R₀` be a symbol of arity `r`. Write `ℓ = ⌊log₂ n⌋`.

* `descAll I` is the least size of a sentence defining `(Fin n, I)` up to isomorphism among all
  structures with a non-empty domain (the notion of the manuscript), and `descCard n I` the least
  size of a sentence defining it among the structures on `Fin n`. Always
  `descCard n I ≤ descAll I`. The upper bounds are proved for `descAll` and the lower bounds for
  `descCard`, so both bounds hold for both measures.
* **Maximum** (`polycomp_max`): for `n ≥ 64` some structure has
  `n^r ≤ lowConst τ r 1 · ℓ · descCard n I`, and every structure has
  `descAll I · (ℓ + 1) ≤ upperConst τ r · n^r`.
* **Uniform labeled structures** (`polycomp_avg_labeled`): the sum of `descCard n I` over all
  structures on `Fin n` is at least `|structures| · n^r / (2 lowConst τ r 1 · ℓ)`. The fraction of
  structures with `descCard n I ≤ L` is at most `2^{-⌊n^r/2⌋}` when `lowConst τ r 1 · L · ℓ ≤ n^r`
  (`card_lowSet_mul_le_card`).
* **Uniform isomorphism classes** (`polycomp_avg_classes`): the same for the average over the
  isomorphism classes of structures on `Fin n` (`IsoClass τ n`).
* **Biased relation** (`polycomp_biased`): if under a probability distribution `μ` on the
  structures on `Fin n` the relation `R₀` contains each `r`-tuple independently with probability
  `p ∈ (0, 1)` (`IsBiasedLaw`; the other relations, and their dependence on `R₀`, are
  arbitrary), then the expected value of `descCard n I` is at least `n^r / (2 lowConst τ r m · ℓ)`
  for `n ≥ 64 m²`, where `m = ⌈1 / min(p, 1 - p)⌉`. The constant depends on `p`.

Expectations are finite sums: over all structures on `Fin n` divided by their number, over all
classes divided by their number, and `∑_I μ(I) · descCard n I` for the distribution `μ`. Since
`ℓ ≤ log₂ n < ℓ + 1`, the bounds give `Θ_τ(n^r / log n)` for `n ≥ 64` (for `n ≥ 64 m²` in the
biased case).
-/

namespace OpenProblems

open Dissertation FO

namespace DescGraph

variable {τ : Vocab}

/-! ### Upper bounds -/

theorem exists_definesAmongCard [Fintype τ.Sym] {n : ℕ} (hn : 0 < n) (I : τ.Interp (Fin n)) :
    ∃ φ : Fml τ, DefinesAmongCard φ n I :=
  ⟨_, DefinesAmongAll.amongCard hn (descSentence_defines I)⟩

/-- Pointwise bounds: `descCard n I ≤ descAll I ≤ upperConst τ r · n^r / (ℓ + 1)`. -/
theorem desc_upper [Fintype τ.Sym] {r n : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r)
    (hn : 2 ≤ n) (I : τ.Interp (Fin n)) :
    descCard n I ≤ descAll I ∧ descAll I * (Nat.log 2 n + 1) ≤ upperConst τ r * n ^ r := by
  obtain ⟨φ, hφ, hs⟩ := polycomp_upper hr har hn I
  exact ⟨descCard_le_descAll (by omega) ⟨φ, hφ⟩,
    le_trans (Nat.mul_le_mul_right _ (descAll_le hφ)) hs⟩

/-- **`new:polycomp`, upper bound, for any finite domain.** Every structure on a finite type `A`
with `n ≥ 2` elements has a sentence defining it up to isomorphism among all structures with a
non-empty domain, of size at most `upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem polycomp_upper_of_fintype [Fintype τ.Sym] {r : ℕ} (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) {A : Type} [Fintype A] (hA : 2 ≤ Fintype.card A)
    (I : τ.Interp A) :
    ∃ φ : Fml τ, DefinesAmongAll φ I ∧
      φ.size * (Nat.log 2 (Fintype.card A) + 1) ≤ upperConst τ r * Fintype.card A ^ r := by
  obtain ⟨φ, hφ, hs⟩ := polycomp_upper hr har hA (pull (Fintype.equivFin A).symm I)
  exact ⟨φ, (definesAmongAll_congr (isoPull _ I)).1 hφ, hs⟩

/-! ### Counting -/

/-- `N ≤ c · (⌊N / c⌋ + 1)` for `c > 0`. -/
theorem le_mul_div_succ (N : ℕ) {c : ℕ} (hc : 0 < c) : N ≤ c * (N / c + 1) :=
  (Nat.lt_mul_div_succ N hc).le

theorem lowConst_pos [Fintype τ.Sym] {r m : ℕ} (hm : 1 ≤ m) : 0 < lowConst τ r m := by
  unfold lowConst kappa
  have : 0 < Nat.log 2 (2 * Fintype.card τ.Sym + 7) + 1 + 2 * r ^ 2 := by omega
  positivity

theorem log_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)

theorem one_le_div_two_mul {r m n : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hn : 64 * m ^ 2 ≤ n) :
    1 ≤ n ^ r / (2 * m) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 : 2 * m ≤ n := by nlinarith
  calc 1 * (2 * m) ≤ n := by omega
    _ = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ r := Nat.pow_le_pow_right (by omega) (by omega)

/-- If at most half of the points have `f ≤ L`, then the sum of `f` is at least
`|α| (L + 1) / 2`. -/
theorem card_mul_le_two_mul_sum {α : Type*} [Fintype α] (f : α → ℕ) (L : ℕ)
    (h : 2 * (Finset.univ.filter fun a => f a ≤ L).card ≤ Fintype.card α) :
    Fintype.card α * (L + 1) ≤ 2 * ∑ a, f a := by
  classical
  set B := (Finset.univ.filter fun a => f a ≤ L).card
  set C := (Finset.univ.filter fun a => ¬ f a ≤ L).card
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => f a ≤ L) f
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun a => f a ≤ L)
  rw [Finset.card_univ] at hcard
  have hge : C * (L + 1) ≤ ∑ a ∈ Finset.univ.filter (fun a => ¬ f a ≤ L), f a := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a ha
    have := (Finset.mem_filter.1 ha).2
    omega
  have hTC : Fintype.card α ≤ 2 * C := by omega
  calc Fintype.card α * (L + 1) ≤ 2 * C * (L + 1) := Nat.mul_le_mul_right _ hTC
    _ = 2 * (C * (L + 1)) := by ring
    _ ≤ 2 * ∑ a, f a := by omega

section Lower

variable [Fintype τ.Sym] [DecidableEq τ.Sym]

/-- The structures on `Fin n` with `descCard n I ≤ L`. -/
noncomputable def lowSet (n L : ℕ) : Finset (τ.Interp (Fin n)) :=
  Finset.univ.filter fun I => descCard n I ≤ L

theorem card_lowSet_le {n L : ℕ} (hn : 0 < n) :
    (lowSet (τ := τ) n L).card ≤ n.factorial * sentBound τ L := by
  classical
  refine (card_le_factorial_mul _).trans (Nat.mul_le_mul_left _ ?_)
  refine card_classes_le (fun _ => True) _ (fun _ _ => trivial) fun I hI => ?_
  obtain ⟨φ, hφ, hs⟩ := exists_descCard (exists_definesAmongCard hn I)
  have hI' : descCard n I ≤ L := (Finset.mem_filter.1 hI).2
  exact ⟨φ, hφ.1, hs ▸ hI', (definesAmongCard_iff.1 hφ).2⟩

/-- The counting inequality: `|lowSet n L| · 2^⌊n^r/(2m)⌋ ≤ 2^⌊n^r/m⌋`. -/
theorem card_lowSet_mul_le {r m n L : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r) (hm : 1 ≤ m)
    (hn : 64 * m ^ 2 ≤ n) (hL : lowConst τ r m * L * Nat.log 2 n ≤ n ^ r) :
    (lowSet (τ := τ) n L).card * 2 ^ (n ^ r / (2 * m)) ≤ 2 ^ (n ^ r / m) := by
  have hn0 : 0 < n := by nlinarith
  calc (lowSet (τ := τ) n L).card * 2 ^ (n ^ r / (2 * m))
      ≤ n.factorial * sentBound τ L * 2 ^ (n ^ r / (2 * m)) :=
        Nat.mul_le_mul_right _ (card_lowSet_le hn0)
    _ = sentBound τ L * n.factorial * 2 ^ (n ^ r / (2 * m)) := by ring
    _ ≤ 2 ^ (n ^ r / m) := sentBound_mul_le hr har hm hn hL

/-- **Almost all labeled structures.** If `lowConst τ r 1 · L · ⌊log₂ n⌋ ≤ n^r` and `n ≥ 64`, at
most a fraction `2^{-⌊n^r/2⌋}` of the structures on `Fin n` have `descCard n I ≤ L`. -/
theorem card_lowSet_mul_le_card {r n L : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) (hL : lowConst τ r 1 * L * Nat.log 2 n ≤ n ^ r) :
    (lowSet (τ := τ) n L).card * 2 ^ (n ^ r / 2) ≤ Fintype.card (τ.Interp (Fin n)) := by
  have h := card_lowSet_mul_le (m := 1) hr har le_rfl (by simpa using hn) hL
  simp only [mul_one, Nat.div_one] at h
  refine h.trans ?_
  rw [← hR₀]
  exact pow_le_card_interp n R₀

omit [DecidableEq τ.Sym] in
/-- The choice `L = ⌊n^r / (lowConst τ r m · ℓ)⌋`. -/
theorem choice_L {r m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    lowConst τ r m * (n ^ r / (lowConst τ r m * Nat.log 2 n)) * Nat.log 2 n ≤ n ^ r ∧
      n ^ r ≤ lowConst τ r m * Nat.log 2 n * (n ^ r / (lowConst τ r m * Nat.log 2 n) + 1) := by
  have hc : 0 < lowConst τ r m * Nat.log 2 n :=
    Nat.mul_pos (lowConst_pos hm) (log_pos_of_two_le hn)
  refine ⟨?_, le_mul_div_succ _ hc⟩
  calc lowConst τ r m * (n ^ r / (lowConst τ r m * Nat.log 2 n)) * Nat.log 2 n
      = lowConst τ r m * Nat.log 2 n * (n ^ r / (lowConst τ r m * Nat.log 2 n)) := by ring
    _ ≤ n ^ r := Nat.mul_div_le _ _

/-- **`new:polycomp`, maximum.** For `n ≥ 64` some structure on `Fin n` has
`descCard n I ≥ n^r / (lowConst τ r 1 · ⌊log₂ n⌋)`, and every structure has
`descCard n I ≤ descAll I ≤ upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem polycomp_max {r n : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) :
    (∃ I : τ.Interp (Fin n), n ^ r ≤ lowConst τ r 1 * Nat.log 2 n * descCard n I) ∧
      ∀ I : τ.Interp (Fin n),
        descCard n I ≤ descAll I ∧ descAll I * (Nat.log 2 n + 1) ≤ upperConst τ r * n ^ r := by
  refine ⟨?_, desc_upper hr har (by omega)⟩
  set L := n ^ r / (lowConst τ r 1 * Nat.log 2 n)
  obtain ⟨hL, hL'⟩ := choice_L (τ := τ) (r := r) le_rfl (show 2 ≤ n by omega)
  have h1 := card_lowSet_mul_le_card R₀ hR₀ hr har hn hL
  have h2 : 2 ≤ 2 ^ (n ^ r / 2) := by
    have := one_le_div_two_mul (m := 1) hr le_rfl (by simpa using hn)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n ^ r / 2) := Nat.pow_le_pow_right (by norm_num) (by simpa using this)
  have hT : 0 < Fintype.card (τ.Interp (Fin n)) := Fintype.card_pos
  have hlt : (lowSet (τ := τ) n L).card < Fintype.card (τ.Interp (Fin n)) := by nlinarith
  obtain ⟨I, -, hI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨I, hL'.trans (Nat.mul_le_mul_left _ ?_)⟩
  have : ¬ descCard n I ≤ L := fun h => hI (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  omega

/-- **`new:polycomp`, uniform labeled structures.** For `n ≥ 64`,
`∑_I descCard n I ≥ |structures| · n^r / (2 lowConst τ r 1 · ⌊log₂ n⌋)` and
`∑_I descAll I ≤ |structures| · upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`, the sums over all
structures on `Fin n`. -/
theorem polycomp_avg_labeled {r n : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) :
    Fintype.card (τ.Interp (Fin n)) * n ^ r ≤
        2 * (lowConst τ r 1 * Nat.log 2 n) * ∑ I : τ.Interp (Fin n), descCard n I ∧
      (∑ I : τ.Interp (Fin n), descAll I) * (Nat.log 2 n + 1) ≤
        Fintype.card (τ.Interp (Fin n)) * (upperConst τ r * n ^ r) := by
  constructor
  · set L := n ^ r / (lowConst τ r 1 * Nat.log 2 n)
    obtain ⟨hL, hL'⟩ := choice_L (τ := τ) (r := r) le_rfl (show 2 ≤ n by omega)
    have h1 := card_lowSet_mul_le_card R₀ hR₀ hr har hn hL
    have h2 : 2 ≤ 2 ^ (n ^ r / 2) := by
      have := one_le_div_two_mul (m := 1) hr le_rfl (by simpa using hn)
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n ^ r / 2) := Nat.pow_le_pow_right (by norm_num) (by simpa using this)
    have h3 : 2 * (Finset.univ.filter fun I : τ.Interp (Fin n) => descCard n I ≤ L).card ≤
        Fintype.card (τ.Interp (Fin n)) := by
      have : 2 * (lowSet (τ := τ) n L).card ≤ (lowSet (τ := τ) n L).card * 2 ^ (n ^ r / 2) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ h2
      exact this.trans h1
    have h4 := card_mul_le_two_mul_sum (fun I : τ.Interp (Fin n) => descCard n I) L h3
    calc Fintype.card (τ.Interp (Fin n)) * n ^ r
        ≤ Fintype.card (τ.Interp (Fin n)) * (lowConst τ r 1 * Nat.log 2 n * (L + 1)) :=
          Nat.mul_le_mul_left _ hL'
      _ = lowConst τ r 1 * Nat.log 2 n * (Fintype.card (τ.Interp (Fin n)) * (L + 1)) := by ring
      _ ≤ lowConst τ r 1 * Nat.log 2 n * (2 * ∑ I : τ.Interp (Fin n), descCard n I) :=
          Nat.mul_le_mul_left _ h4
      _ = 2 * (lowConst τ r 1 * Nat.log 2 n) * ∑ I : τ.Interp (Fin n), descCard n I := by ring
  · rw [Finset.sum_mul]
    calc ∑ I : τ.Interp (Fin n), descAll I * (Nat.log 2 n + 1)
        ≤ ∑ _I : τ.Interp (Fin n), upperConst τ r * n ^ r :=
          Finset.sum_le_sum fun I _ => (desc_upper hr har (by omega) I).2
      _ = Fintype.card (τ.Interp (Fin n)) * (upperConst τ r * n ^ r) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ### Isomorphism classes -/

variable (τ) in
/-- The isomorphism classes of structures on `Fin n`. -/
abbrev IsoClass (n : ℕ) : Type := Quotient (isoSetoid (τ := τ) (Fin n))

noncomputable instance (n : ℕ) : Fintype (IsoClass τ n) := by
  classical
  exact Quotient.fintype _

/-- `descCard` of a class. -/
noncomputable def classDescCard {n : ℕ} : IsoClass τ n → ℕ :=
  Quotient.lift (fun I => descCard n I) fun _ _ ⟨e⟩ => descCard_congr e

/-- `descAll` of a class. -/
noncomputable def classDescAll {n : ℕ} : IsoClass τ n → ℕ :=
  Quotient.lift (fun I => descAll I) fun _ _ ⟨e⟩ => descAll_congr e

/-- There are at least `|structures| / n!` classes. -/
theorem card_le_factorial_mul_card_isoClass (n : ℕ) :
    Fintype.card (τ.Interp (Fin n)) ≤ n.factorial * Fintype.card (IsoClass τ n) := by
  classical
  have h := card_le_factorial_mul (Finset.univ : Finset (τ.Interp (Fin n)))
  rw [Finset.card_univ] at h
  exact h.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))

/-- **Almost all isomorphism classes.** If `lowConst τ r 1 · L · ⌊log₂ n⌋ ≤ n^r` and `n ≥ 64`, at
most a fraction `2^{-⌊n^r/2⌋}` of the isomorphism classes of structures on `Fin n` have
description complexity at most `L`. -/
theorem card_lowClasses_mul_le {r n L : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) (hL : lowConst τ r 1 * L * Nat.log 2 n ≤ n ^ r) :
    (Finset.univ.filter fun C : IsoClass τ n => classDescCard C ≤ L).card * 2 ^ (n ^ r / 2) ≤
      Fintype.card (IsoClass τ n) := by
  classical
  have hn0 : 0 < n := by omega
  have hsub : (Finset.univ.filter fun C : IsoClass τ n => classDescCard C ≤ L) ⊆
      (lowSet (τ := τ) n L).image (Quotient.mk (isoSetoid (Fin n))) := by
    intro C hC
    induction C using Quotient.inductionOn with
    | h I =>
      have hI : descCard n I ≤ L := (Finset.mem_filter.1 hC).2
      exact Finset.mem_image.2 ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩, rfl⟩
  have hB : (Finset.univ.filter fun C : IsoClass τ n => classDescCard C ≤ L).card ≤
      sentBound τ L := by
    refine (Finset.card_le_card hsub).trans ?_
    refine card_classes_le (fun _ => True) _ (fun _ _ => trivial) fun I hI => ?_
    obtain ⟨φ, hφ, hs⟩ := exists_descCard (exists_definesAmongCard hn0 I)
    have hI' : descCard n I ≤ L := (Finset.mem_filter.1 hI).2
    exact ⟨φ, hφ.1, hs ▸ hI', (definesAmongCard_iff.1 hφ).2⟩
  have hA := sentBound_mul_le (m := 1) hr har le_rfl (by simpa using hn) hL
  simp only [mul_one, Nat.div_one] at hA
  have hP : 2 ^ (n ^ r) ≤ Fintype.card (τ.Interp (Fin n)) := by
    rw [← hR₀]
    exact pow_le_card_interp n R₀
  have hT := card_le_factorial_mul_card_isoClass (τ := τ) n
  have hf : 0 < n.factorial := Nat.factorial_pos n
  have key : n.factorial * ((Finset.univ.filter fun C : IsoClass τ n => classDescCard C ≤ L).card *
      2 ^ (n ^ r / 2)) ≤ n.factorial * Fintype.card (IsoClass τ n) := by
    calc n.factorial * ((Finset.univ.filter fun C : IsoClass τ n => classDescCard C ≤ L).card *
          2 ^ (n ^ r / 2))
        ≤ n.factorial * (sentBound τ L * 2 ^ (n ^ r / 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
      _ = sentBound τ L * n.factorial * 2 ^ (n ^ r / 2) := by ring
      _ ≤ 2 ^ (n ^ r) := hA
      _ ≤ Fintype.card (τ.Interp (Fin n)) := hP
      _ ≤ n.factorial * Fintype.card (IsoClass τ n) := hT
  exact Nat.le_of_mul_le_mul_left key hf

/-- **`new:polycomp`, uniform isomorphism classes.** For `n ≥ 64`, the sum of the description
complexities over the isomorphism classes of structures on `Fin n` is at least
`|classes| · n^r / (2 lowConst τ r 1 · ⌊log₂ n⌋)`, and the sum of `descAll` is at most
`|classes| · upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem polycomp_avg_classes {r n : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) :
    Fintype.card (IsoClass τ n) * n ^ r ≤
        2 * (lowConst τ r 1 * Nat.log 2 n) * ∑ C : IsoClass τ n, classDescCard C ∧
      (∑ C : IsoClass τ n, classDescAll C) * (Nat.log 2 n + 1) ≤
        Fintype.card (IsoClass τ n) * (upperConst τ r * n ^ r) := by
  constructor
  · set L := n ^ r / (lowConst τ r 1 * Nat.log 2 n)
    obtain ⟨hL, hL'⟩ := choice_L (τ := τ) (r := r) le_rfl (show 2 ≤ n by omega)
    have h1 := card_lowClasses_mul_le R₀ hR₀ hr har hn hL
    have h2 : 2 ≤ 2 ^ (n ^ r / 2) := by
      have := one_le_div_two_mul (m := 1) hr le_rfl (by simpa using hn)
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n ^ r / 2) := Nat.pow_le_pow_right (by norm_num) (by simpa using this)
    have h3 : 2 * (Finset.univ.filter fun C : IsoClass τ n => classDescCard C ≤ L).card ≤
        Fintype.card (IsoClass τ n) := by
      refine le_trans ?_ h1
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ h2
    have h4 := card_mul_le_two_mul_sum (fun C : IsoClass τ n => classDescCard C) L h3
    calc Fintype.card (IsoClass τ n) * n ^ r
        ≤ Fintype.card (IsoClass τ n) * (lowConst τ r 1 * Nat.log 2 n * (L + 1)) :=
          Nat.mul_le_mul_left _ hL'
      _ = lowConst τ r 1 * Nat.log 2 n * (Fintype.card (IsoClass τ n) * (L + 1)) := by ring
      _ ≤ lowConst τ r 1 * Nat.log 2 n * (2 * ∑ C : IsoClass τ n, classDescCard C) :=
          Nat.mul_le_mul_left _ h4
      _ = 2 * (lowConst τ r 1 * Nat.log 2 n) * ∑ C : IsoClass τ n, classDescCard C := by ring
  · rw [Finset.sum_mul]
    calc ∑ C : IsoClass τ n, classDescAll C * (Nat.log 2 n + 1)
        ≤ ∑ _C : IsoClass τ n, upperConst τ r * n ^ r := by
          refine Finset.sum_le_sum fun C _ => ?_
          induction C using Quotient.inductionOn with
          | h I => exact (desc_upper hr har (by omega) I).2
      _ = Fintype.card (IsoClass τ n) * (upperConst τ r * n ^ r) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ### A biased relation -/

open Classical in
/-- `μ` is a probability distribution on the structures on `Fin n` under which the relation `R₀`
contains each tuple independently with probability `p`: for every relation `Q`, the probability
that `R₀` is interpreted as `Q` is `∏_v p^{[v ∈ Q]} (1 - p)^{[v ∉ Q]}`. The joint law of the other
relations, and their dependence on `R₀`, are arbitrary. (That `μ` sums to one follows:
`IsBiasedLaw.sum_eq_one`.) -/
def IsBiasedLaw {n : ℕ} (μ : τ.Interp (Fin n) → ℝ) (R₀ : τ.Sym) (p : ℝ) : Prop :=
  (∀ I, 0 ≤ μ I) ∧ ∀ Q : (Fin (τ.arity R₀) → Fin n) → Prop,
    ∑ I ∈ Finset.univ.filter (fun I : τ.Interp (Fin n) => I R₀ = Q), μ I =
      ∏ v, if Q v then p else 1 - p

open Classical in
/-- An example of a biased law: `R₀` contains each tuple independently with probability `p`, and
all other relations are empty. -/
noncomputable def biasedExample (n : ℕ) (R₀ : τ.Sym) (p : ℝ) (I : τ.Interp (Fin n)) : ℝ :=
  if ∀ R, R ≠ R₀ → ∀ v, ¬ I R v then ∏ v, if I R₀ v then p else 1 - p else 0

/-- The hypothesis `IsBiasedLaw` is satisfiable for every `p ∈ [0, 1]`. -/
theorem isBiasedLaw_biasedExample {n : ℕ} (R₀ : τ.Sym) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsBiasedLaw (biasedExample n R₀ p) R₀ p := by
  classical
  refine ⟨fun I => ?_, fun Q => ?_⟩
  · unfold biasedExample
    split_ifs
    · exact Finset.prod_nonneg fun v _ => by split_ifs <;> linarith
    · exact le_rfl
  · let IQ : τ.Interp (Fin n) := Function.update (fun _ _ => False) R₀ Q
    have hIQ : IQ R₀ = Q := Function.update_self _ _ _
    have hIQ' : ∀ R, R ≠ R₀ → ∀ v, ¬ IQ R v := by
      intro R hR v
      simp [IQ, Function.update_of_ne hR]
    rw [Finset.sum_eq_single IQ]
    · unfold biasedExample
      rw [ite_eq_left hIQ', hIQ]
    · intro I hI hne
      unfold biasedExample
      rw [ite_eq_right]
      intro hall
      apply hne
      funext R
      by_cases hR : R = R₀
      · subst hR
        rw [hIQ]
        exact (Finset.mem_filter.1 hI).2
      · funext v
        apply propext
        constructor
        · intro h
          exact absurd h (hall R hR v)
        · intro h
          exact absurd h (hIQ' R hR v)
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ IQ, hIQ⟩) h

theorem IsBiasedLaw.sum_eq_one {n : ℕ} {μ : τ.Interp (Fin n) → ℝ} {R₀ : τ.Sym} {p : ℝ}
    (h : IsBiasedLaw μ R₀ p) : ∑ I, μ I = 1 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun I : τ.Interp (Fin n) => I R₀) μ]
  have h1 : ∀ Q : (Fin (τ.arity R₀) → Fin n) → Prop,
      ∑ I ∈ Finset.univ.filter (fun I : τ.Interp (Fin n) => I R₀ = Q), μ I =
        ∏ v, if Q v then p else 1 - p := by
    intro Q
    rw [← h.2 Q]
  rw [Finset.sum_congr rfl fun Q _ => h1 Q]
  rw [← Fintype.prod_sum (fun (_ : Fin (τ.arity R₀) → Fin n) (b : Prop) => if b then p else 1 - p)]
  simp

/-- The probability of one isomorphism class is at most `n! · q^(n^r)`, where `q` bounds `p` and
`1 - p`. -/
theorem IsBiasedLaw.sum_iso_le {n : ℕ} {μ : τ.Interp (Fin n) → ℝ} {R₀ : τ.Sym} {p q : ℝ}
    (h : IsBiasedLaw μ R₀ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpq : p ≤ q) (hpq' : 1 - p ≤ q)
    (I₀ : τ.Interp (Fin n)) (s : Finset (τ.Interp (Fin n)))
    (hs : ∀ I ∈ s, Nonempty (Iso I I₀)) :
    ∑ I ∈ s, μ I ≤ n.factorial * q ^ (n ^ τ.arity R₀) := by
  classical
  have hq0 : 0 ≤ q := le_trans hp0 hpq
  have key : ∀ I ∈ s, μ I ≤
      ∑ σ : Equiv.Perm (Fin n), if I R₀ = (pull σ I₀) R₀ then μ I else 0 := by
    intro I hI
    obtain ⟨e⟩ := hs I hI
    have he : I R₀ = (pull e.toEquiv I₀) R₀ := by
      have := eq_pull_of_iso e
      exact congrFun this R₀
    calc μ I = (if I R₀ = (pull e.toEquiv I₀) R₀ then μ I else 0) := by simp [he]
      _ ≤ ∑ σ : Equiv.Perm (Fin n), if I R₀ = (pull σ I₀) R₀ then μ I else 0 :=
        Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin n) =>
            if I R₀ = (pull σ I₀) R₀ then μ I else 0)
          (fun σ _ => by split_ifs <;> [exact h.1 I; exact le_rfl]) (Finset.mem_univ _)
  have hprod : ∀ Q : (Fin (τ.arity R₀) → Fin n) → Prop,
      (∏ v, if Q v then p else 1 - p) ≤ q ^ (n ^ τ.arity R₀) := by
    intro Q
    calc (∏ v, if Q v then p else 1 - p) ≤ ∏ _v : Fin (τ.arity R₀) → Fin n, q :=
          Finset.prod_le_prod₀ (fun v _ => by split_ifs <;> linarith)
            (fun v _ => by split_ifs <;> assumption)
      _ = q ^ (n ^ τ.arity R₀) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin]
  calc ∑ I ∈ s, μ I
      ≤ ∑ I ∈ s, ∑ σ : Equiv.Perm (Fin n), if I R₀ = (pull σ I₀) R₀ then μ I else 0 :=
        Finset.sum_le_sum key
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ I ∈ s, if I R₀ = (pull σ I₀) R₀ then μ I else 0 :=
        Finset.sum_comm
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∑ I, if I R₀ = (pull σ I₀) R₀ then μ I else 0 := by
        refine Finset.sum_le_sum fun σ _ => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun I _ _ => by split_ifs <;> [exact h.1 I; exact le_rfl])
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ v, if (pull σ I₀) R₀ v then p else 1 - p := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_filter, ← h.2 ((pull σ I₀) R₀)]
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), q ^ (n ^ τ.arity R₀) :=
        Finset.sum_le_sum fun σ _ => hprod _
    _ = n.factorial * q ^ (n ^ τ.arity R₀) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The probability that `descCard n I ≤ L` is at most `sentBound τ L · n! · q^(n^r)`. -/
theorem IsBiasedLaw.sum_lowSet_le {n L : ℕ} {μ : τ.Interp (Fin n) → ℝ} {R₀ : τ.Sym} {p q : ℝ}
    (h : IsBiasedLaw μ R₀ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpq : p ≤ q) (hpq' : 1 - p ≤ q)
    (hn : 0 < n) :
    ∑ I ∈ lowSet n L, μ I ≤ sentBound τ L * n.factorial * q ^ (n ^ τ.arity R₀) := by
  classical
  have hq0 : 0 ≤ q := le_trans hp0 hpq
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (isoSetoid (Fin n)))
    (t := (lowSet n L).image (Quotient.mk (isoSetoid (Fin n))))
    (fun I hI => Finset.mem_image_of_mem _ hI)]
  have hcl : ((lowSet (τ := τ) n L).image (Quotient.mk (isoSetoid (Fin n)))).card ≤
      sentBound τ L := by
    refine card_classes_le (fun _ => True) _ (fun _ _ => trivial) fun I hI => ?_
    obtain ⟨φ, hφ, hs⟩ := exists_descCard (exists_definesAmongCard hn I)
    have hI' : descCard n I ≤ L := (Finset.mem_filter.1 hI).2
    exact ⟨φ, hφ.1, hs ▸ hI', (definesAmongCard_iff.1 hφ).2⟩
  calc ∑ κ ∈ (lowSet n L).image (Quotient.mk (isoSetoid (Fin n))),
        ∑ I ∈ (lowSet n L).filter (fun I => Quotient.mk (isoSetoid (Fin n)) I = κ), μ I
      ≤ ∑ _κ ∈ (lowSet (τ := τ) n L).image (Quotient.mk (isoSetoid (Fin n))),
          (n.factorial * q ^ (n ^ τ.arity R₀) : ℝ) := by
        refine Finset.sum_le_sum fun κ hκ => ?_
        obtain ⟨I₀, -, rfl⟩ := Finset.mem_image.1 hκ
        exact h.sum_iso_le hp0 hp1 hpq hpq' I₀ _
          fun I hI => Quotient.exact (Finset.mem_filter.1 hI).2
    _ = ((lowSet (τ := τ) n L).image (Quotient.mk (isoSetoid (Fin n)))).card *
          (n.factorial * q ^ (n ^ τ.arity R₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (sentBound τ L : ℝ) * (n.factorial * q ^ (n ^ τ.arity R₀)) := by
        have hcl' : (((lowSet (τ := τ) n L).image (Quotient.mk (isoSetoid (Fin n)))).card : ℝ) ≤
            sentBound τ L := by exact_mod_cast hcl
        exact mul_le_mul_of_nonneg_right hcl' (by positivity)
    _ = sentBound τ L * n.factorial * q ^ (n ^ τ.arity R₀) := by ring

/-- **Tail bound for a biased relation.** Let `R₀` have the maximum arity `r`, let `p ∈ [0, 1]`
with `p^m ≤ 1/2` and `(1 - p)^m ≤ 1/2`, `m ≥ 1`, and `n ≥ 64 m²`. If
`lowConst τ r m · L · ⌊log₂ n⌋ ≤ n^r`, the probability that `descCard n I ≤ L` is at most
`2^{-⌊n^r/(2m)⌋}`. -/
theorem IsBiasedLaw.sum_lowSet_le_half_pow {r m n L : ℕ} {μ : τ.Interp (Fin n) → ℝ}
    {R₀ : τ.Sym} {p : ℝ} (h : IsBiasedLaw μ R₀ p) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hm : 1 ≤ m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpm : p ^ m ≤ 1 / 2)
    (hqm : (1 - p) ^ m ≤ 1 / 2) (hn : 64 * m ^ 2 ≤ n)
    (hL : lowConst τ r m * L * Nat.log 2 n ≤ n ^ r) :
    ∑ I ∈ lowSet n L, μ I ≤ (1 / 2) ^ (n ^ r / (2 * m)) := by
  have hn0 : 0 < n := by nlinarith
  set q := max p (1 - p) with hq
  have hq0 : 0 ≤ q := le_trans hp0 (le_max_left _ _)
  have hq1 : q ≤ 1 := max_le hp1 (by linarith)
  have hqm' : q ^ m ≤ 1 / 2 := by
    rcases le_total p (1 - p) with h' | h'
    · rw [hq, max_eq_right h']
      exact hqm
    · rw [hq, max_eq_left h']
      exact hpm
  have h1 := h.sum_lowSet_le (L := L) hp0 hp1 (le_max_left p (1 - p)) (le_max_right p (1 - p))
    hn0
  rw [hR₀] at h1
  have h2 : q ^ (n ^ r) ≤ (1 / 2) ^ (n ^ r / m) := by
    calc q ^ (n ^ r) ≤ q ^ (m * (n ^ r / m)) :=
          pow_le_pow_of_le_one hq0 hq1 (Nat.mul_div_le _ _)
      _ = (q ^ m) ^ (n ^ r / m) := by rw [pow_mul]
      _ ≤ (1 / 2) ^ (n ^ r / m) := pow_le_pow_left₀ (pow_nonneg hq0 m) hqm' _
  have h3 := sentBound_mul_le hr har hm hn hL
  have h3' : ((sentBound τ L * n.factorial : ℕ) : ℝ) * 2 ^ (n ^ r / (2 * m)) ≤
      2 ^ (n ^ r / m) := by
    exact_mod_cast h3
  have h4 : ((sentBound τ L * n.factorial : ℕ) : ℝ) * (1 / 2) ^ (n ^ r / m) ≤
      (1 / 2) ^ (n ^ r / (2 * m)) := by
    rw [one_div_pow, one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc ∑ I ∈ lowSet n L, μ I ≤ sentBound τ L * n.factorial * q ^ (n ^ r) := h1
    _ ≤ sentBound τ L * n.factorial * (1 / 2) ^ (n ^ r / m) := by
        gcongr
    _ = ((sentBound τ L * n.factorial : ℕ) : ℝ) * (1 / 2) ^ (n ^ r / m) := by push_cast; ring
    _ ≤ (1 / 2) ^ (n ^ r / (2 * m)) := h4

/-- **Expected value for a biased relation, lower bound.** Under the hypotheses of
`IsBiasedLaw.sum_lowSet_le_half_pow`, `n^r ≤ 2 lowConst τ r m · ⌊log₂ n⌋ · ∑_I μ(I) descCard n I`.
-/
theorem IsBiasedLaw.expect_lower {r m n : ℕ} {μ : τ.Interp (Fin n) → ℝ} {R₀ : τ.Sym} {p : ℝ}
    (h : IsBiasedLaw μ R₀ p) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r)
    (hm : 1 ≤ m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpm : p ^ m ≤ 1 / 2) (hqm : (1 - p) ^ m ≤ 1 / 2)
    (hn : 64 * m ^ 2 ≤ n) :
    (n : ℝ) ^ r ≤ 2 * (lowConst τ r m : ℝ) * (Nat.log 2 n : ℝ) * ∑ I, μ I * (descCard n I : ℝ) := by
  classical
  have hn2 : 2 ≤ n := by nlinarith
  set L := n ^ r / (lowConst τ r m * Nat.log 2 n)
  obtain ⟨hL, hL'⟩ := choice_L (τ := τ) (r := r) hm hn2
  have hP := h.sum_lowSet_le_half_pow hR₀ hr har hm hp0 hp1 hpm hqm hn hL
  have hX : (1 / 2 : ℝ) ^ (n ^ r / (2 * m)) ≤ 1 / 2 := by
    have := one_le_div_two_mul hr hm hn
    calc (1 / 2 : ℝ) ^ (n ^ r / (2 * m)) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) this
      _ = 1 / 2 := by norm_num
  have hsum := h.sum_eq_one
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun I : τ.Interp (Fin n) => descCard n I ≤ L) μ
  have hsplit2 := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun I : τ.Interp (Fin n) => descCard n I ≤ L) (fun I => μ I * (descCard n I : ℝ))
  have hlow : ∑ I ∈ Finset.univ.filter (fun I : τ.Interp (Fin n) => descCard n I ≤ L), μ I ≤
      1 / 2 := le_trans hP hX
  have hhigh : (L + 1 : ℝ) *
      ∑ I ∈ Finset.univ.filter (fun I : τ.Interp (Fin n) => ¬ descCard n I ≤ L), μ I ≤
      ∑ I ∈ Finset.univ.filter (fun I : τ.Interp (Fin n) => ¬ descCard n I ≤ L),
        μ I * (descCard n I : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI => ?_
    have h1 : ¬ descCard n I ≤ L := (Finset.mem_filter.1 hI).2
    have h2 : (L + 1 : ℝ) ≤ descCard n I := by
      have : L + 1 ≤ descCard n I := by omega
      exact_mod_cast this
    nlinarith [h.1 I]
  have hlowd : 0 ≤ ∑ I ∈ Finset.univ.filter (fun I : τ.Interp (Fin n) => descCard n I ≤ L),
      μ I * (descCard n I : ℝ) :=
    Finset.sum_nonneg fun I _ => mul_nonneg (h.1 I) (Nat.cast_nonneg _)
  have hE : (L + 1 : ℝ) ≤ 2 * ∑ I, μ I * (descCard n I : ℝ) := by
    have hL0 : (0 : ℝ) ≤ L + 1 := by positivity
    nlinarith
  have hL'' : (n : ℝ) ^ r ≤ (lowConst τ r m : ℝ) * (Nat.log 2 n : ℝ) * (L + 1 : ℝ) := by
    exact_mod_cast hL'
  have hc : (0 : ℝ) ≤ (lowConst τ r m : ℝ) * (Nat.log 2 n : ℝ) := by positivity
  calc (n : ℝ) ^ r ≤ (lowConst τ r m : ℝ) * (Nat.log 2 n : ℝ) * (L + 1 : ℝ) := hL''
    _ ≤ (lowConst τ r m : ℝ) * (Nat.log 2 n : ℝ) * (2 * ∑ I, μ I * (descCard n I : ℝ)) :=
        mul_le_mul_of_nonneg_left hE hc
    _ = 2 * (lowConst τ r m : ℝ) * (Nat.log 2 n : ℝ) * ∑ I, μ I * (descCard n I : ℝ) := by ring

/-- **Expected value, upper bound.** For every probability distribution `μ` on the structures on
`Fin n`, `n ≥ 2`, the expected value of `descAll` is at most
`upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem expect_upper {r n : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r) (hn : 2 ≤ n)
    {μ : τ.Interp (Fin n) → ℝ} (hμ0 : ∀ I, 0 ≤ μ I) (hμ1 : ∑ I, μ I = 1) :
    (∑ I, μ I * (descAll I : ℝ)) * ((Nat.log 2 n : ℝ) + 1) ≤ (upperConst τ r : ℝ) * (n : ℝ) ^ r := by
  rw [Finset.sum_mul]
  calc ∑ I, μ I * (descAll I : ℝ) * ((Nat.log 2 n : ℝ) + 1)
      ≤ ∑ I, μ I * ((upperConst τ r : ℝ) * (n : ℝ) ^ r) := by
        refine Finset.sum_le_sum fun I _ => ?_
        have h := (desc_upper hr har hn I).2
        have h' : (descAll I : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ (upperConst τ r : ℝ) * (n : ℝ) ^ r := by
          exact_mod_cast h
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h' (hμ0 I)
    _ = (upperConst τ r : ℝ) * (n : ℝ) ^ r := by
        rw [← Finset.sum_mul, hμ1, one_mul]

/-- For `0 < p < 1` and `m · min(p, 1 - p) ≥ 1`, both `p^m` and `(1 - p)^m` are at most `1/2`. -/
theorem pow_le_half_of_mul_min {p : ℝ} {m : ℕ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm : 1 ≤ m * min p (1 - p)) : p ^ m ≤ 1 / 2 ∧ (1 - p) ^ m ≤ 1 / 2 := by
  set x := min p (1 - p) with hx
  have hx0 : 0 < x := lt_min hp0 (by linarith)
  have hxp : x ≤ p := min_le_left _ _
  have hxq : x ≤ 1 - p := min_le_right _ _
  have he : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 - x → y ^ m ≤ 1 / 2 := by
    intro y hy0 hy
    calc y ^ m ≤ (1 - x) ^ m := pow_le_pow_left₀ hy0 hy m
      _ ≤ Real.exp (-x) ^ m := by
          refine pow_le_pow_left₀ (by linarith) ?_ m
          have := Real.add_one_le_exp (-x)
          linarith
      _ = Real.exp (m * (-x)) := (Real.exp_nat_mul (-x) m).symm
      _ ≤ Real.exp (-1) := by
          rw [Real.exp_le_exp]
          linarith
      _ ≤ 1 / 2 := he
  exact ⟨key p hp0.le (by linarith), key (1 - p) (by linarith) (by linarith)⟩

/-- The parameter `m = ⌈1 / min(p, 1 - p)⌉` of the biased lower bound. -/
noncomputable def biasM (p : ℝ) : ℕ := ⌈1 / min p (1 - p)⌉₊

theorem biasM_spec {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ biasM p ∧ p ^ biasM p ≤ 1 / 2 ∧ (1 - p) ^ biasM p ≤ 1 / 2 := by
  have hx0 : 0 < min p (1 - p) := lt_min hp0 (by linarith)
  have h1 : 1 / min p (1 - p) ≤ (biasM p : ℝ) := Nat.le_ceil _
  have h2 : 1 ≤ (biasM p : ℝ) * min p (1 - p) := by
    rw [div_le_iff₀ hx0] at h1
    linarith
  have h3 : 1 ≤ biasM p := by
    by_contra h0
    have : biasM p = 0 := by omega
    rw [this] at h2
    norm_num at h2
  exact ⟨h3, pow_le_half_of_mul_min hp0 hp1 h2⟩

/-- **`new:polycomp`, biased relation.** Let `R₀` be a symbol of the maximum arity `r ≥ 2` and
`0 < p < 1`, and put `m = ⌈1 / min(p, 1 - p)⌉`. For every probability distribution `μ` on the
structures on `Fin n` under which `R₀` contains each tuple independently with probability `p`, and
every `n ≥ 64 m²`, the expected description complexity satisfies
`n^r / (2 lowConst τ r m · ⌊log₂ n⌋) ≤ E[descCard n I] ≤ E[descAll I] ≤
upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem polycomp_biased {r n : ℕ} {p : ℝ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hp0 : 0 < p) (hp1 : p < 1) {μ : τ.Interp (Fin n) → ℝ}
    (hμ : IsBiasedLaw μ R₀ p) (hn : 64 * biasM p ^ 2 ≤ n) :
    (n : ℝ) ^ r ≤
        2 * (lowConst τ r (biasM p) : ℝ) * (Nat.log 2 n : ℝ) * ∑ I, μ I * (descCard n I : ℝ) ∧
      (∑ I, μ I * (descCard n I : ℝ)) ≤ ∑ I, μ I * (descAll I : ℝ) ∧
      (∑ I, μ I * (descAll I : ℝ)) * ((Nat.log 2 n : ℝ) + 1) ≤
        (upperConst τ r : ℝ) * (n : ℝ) ^ r := by
  obtain ⟨hm, hpm, hqm⟩ := biasM_spec hp0 hp1
  have hn2 : 2 ≤ n := by nlinarith
  refine ⟨hμ.expect_lower hR₀ hr har hm hp0.le hp1.le hpm hqm hn, ?_,
    expect_upper hr har hn2 hμ.1 hμ.sum_eq_one⟩
  refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 I)
  exact_mod_cast (desc_upper hr har hn2 I).1

end Lower

end DescGraph

end OpenProblems
