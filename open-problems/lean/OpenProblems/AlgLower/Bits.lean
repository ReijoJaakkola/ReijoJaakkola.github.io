import OpenProblems.AlgLower.Gadgets

/-!
# Binary counters in formulas

Section "Words of exponential bit length" of the manuscript (`alg:sec:fourfold`) works with
numbers written in binary by unary labels: the `m` labels of the sort `I`, the depth labels of the
tree, and the `L`-bit words read through a binary relation. This file provides the arithmetic.

* `bval f n` is the value of the bits `f 0, …, f (n - 1)`, least significant first.
* `eqB`, `ltB`, `zeroB`, `oneB` and `succB` are formulas comparing two numbers given by bit
  formulas `X j`, `Y j`: equality, `x < y`, `x = 0`, `x = 2ⁿ - 1` and `y = x + 1`. Their sizes are
  linear, linear, linear, linear and quadratic in `n`.
* `inc f` is the bitwise increment: bit `i` of `f` is flipped exactly when all lower bits are one.
  `bval_inc` says that it adds one modulo `2ⁿ`; this is the reading of `B⁺` in the manuscript.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

/-! ### Values of bit strings -/

/-- The value of the first `n` bits of `f`, least significant first. -/
def bval (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bval f n + 2 ^ n * (f n).toNat

@[simp] theorem bval_zero (f : ℕ → Bool) : bval f 0 = 0 := rfl

theorem bval_succ (f : ℕ → Bool) (n : ℕ) : bval f (n + 1) = bval f n + 2 ^ n * (f n).toNat := rfl

theorem bval_lt (f : ℕ → Bool) : ∀ n, bval f n < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have := bval_lt f n
    rw [bval_succ, Nat.pow_succ]
    cases f n <;> simp <;> omega

theorem bval_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ i < n, f i = g i) : bval f n = bval g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bval_succ, bval_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem bval_eq_iff {f g : ℕ → Bool} {n : ℕ} : bval f n = bval g n ↔ ∀ i < n, f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := bval_lt f n
    have h2 := bval_lt g n
    rw [bval_succ, bval_succ]
    constructor
    · intro h i hi
      cases hf : f n <;> cases hg : g n <;> rw [hf, hg] at h <;> simp at h
      all_goals first
        | omega
        | (rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
           · exact ih.mp (by omega) i hi
           · simp [hf, hg])
    · intro h
      rw [ih.mpr (fun i hi => h i (by omega)), h n (by omega)]

theorem bval_false : ∀ n, bval (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by rw [bval_succ, bval_false n]; simp

theorem bval_eq_zero_iff {f : ℕ → Bool} {n : ℕ} : bval f n = 0 ↔ ∀ i < n, f i = false := by
  have := bval_eq_iff (f := f) (g := fun _ => false) (n := n)
  rw [bval_false] at this
  exact this

theorem bval_eq_max_iff {f : ℕ → Bool} {n : ℕ} : bval f n + 1 = 2 ^ n ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := bval_lt f n
    rw [bval_succ, Nat.pow_succ]
    constructor
    · intro h i hi
      cases hf : f n <;> rw [hf] at h <;> simp at h
      · omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact ih.mp (by omega) i hi
        · exact hf
    · intro h
      have := ih.mpr (fun i hi => h i (by omega))
      rw [h n (by omega)]
      simp
      omega

theorem bval_lt_iff {f g : ℕ → Bool} {n : ℕ} :
    bval f n < bval g n ↔
      ∃ j < n, f j = false ∧ g j = true ∧ ∀ i, j < i → i < n → f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := bval_lt f n
    have h2 := bval_lt g n
    rw [bval_succ, bval_succ]
    cases hf : f n <;> cases hg : g n
    · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero, ih]
      constructor
      · rintro ⟨j, hj, h3, h4, h5⟩
        refine ⟨j, by omega, h3, h4, fun i hi hi' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
        · exact h5 i hi hi'
        · rw [hf, hg]
      · rintro ⟨j, hj, h3, h4, h5⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact ⟨j, hj, h3, h4, fun i hi hi' => h5 i hi (by omega)⟩
        · rw [hf] at h3; rw [hg] at h4; exact absurd h4 (by simp)
    · simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      constructor
      · intro _
        exact ⟨n, by omega, hf, hg, fun i hi hi' => by omega⟩
      · intro _; omega
    · simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      constructor
      · intro h; omega
      · rintro ⟨j, hj, h3, h4, h5⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · have := h5 n hj (by omega); rw [hf, hg] at this; exact absurd this (by simp)
        · rw [hf] at h3; exact absurd h3 (by simp)
    · simp only [Bool.toNat_true, Nat.mul_one, Nat.add_lt_add_iff_right, ih]
      constructor
      · rintro ⟨j, hj, h3, h4, h5⟩
        refine ⟨j, by omega, h3, h4, fun i hi hi' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
        · exact h5 i hi hi'
        · rw [hf, hg]
      · rintro ⟨j, hj, h3, h4, h5⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact ⟨j, hj, h3, h4, fun i hi hi' => h5 i hi (by omega)⟩
        · rw [hf] at h3; exact absurd h3 (by simp)

/-- The bits of a number. -/
theorem bval_testBit (v : ℕ) : ∀ n, bval (fun i => v.testBit i) n = v % 2 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [bval_succ, bval_testBit v n, Nat.pow_succ]
    have key : v % (2 ^ n * 2) = v % 2 ^ n + 2 ^ n * (v / 2 ^ n % 2) := by
      rw [Nat.mod_mul, Nat.add_comm]
    rw [key, Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ n) with h | h <;> simp [h]

theorem bval_testBit_of_lt {v n : ℕ} (h : v < 2 ^ n) : bval (fun i => v.testBit i) n = v := by
  rw [bval_testBit, Nat.mod_eq_of_lt h]

/-! ### Increment -/

/-- Bitwise increment: bit `i` flips exactly when all lower bits are one. -/
def inc (f : ℕ → Bool) (i : ℕ) : Bool := xor (f i) (decide (∀ j < i, f j = true))

theorem bval_inc (f : ℕ → Bool) : ∀ n, bval (inc f) n = (bval f n + 1) % 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have h1 := bval_lt f n
    rw [bval_succ, bval_succ, bval_inc f n]
    by_cases hall : ∀ j < n, f j = true
    · have hmax := bval_eq_max_iff.mpr hall
      have hd : decide (∀ j < n, f j = true) = true := decide_eq_true hall
      simp only [inc, hd]
      rw [hmax, Nat.mod_self, Nat.pow_succ]
      cases f n
      · simp only [Bool.xor_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.mul_one,
          Nat.mul_zero, Nat.add_zero, Nat.zero_add]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [Bool.xor_true, Bool.not_true, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero,
          Nat.mul_one, Nat.zero_add]
        rw [show bval f n + 2 ^ n + 1 = 2 ^ n * 2 by omega, Nat.mod_self]
    · have hd : decide (∀ j < n, f j = true) = false := decide_eq_false hall
      have hlt : bval f n + 1 < 2 ^ n := by
        rcases Nat.lt_or_ge (bval f n + 1) (2 ^ n) with h | h
        · exact h
        · exact absurd (bval_eq_max_iff.mp (by omega)) hall
      simp only [inc, hd, Bool.xor_false]
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt]
      · omega
      · rw [Nat.pow_succ]; cases f n <;> simp <;> omega

/-! ### Comparison formulas -/

variable {σ : Vocab}

/-- `x = y` on the first `n` bits. -/
def eqB (X Y : ℕ → Fm σ) : ℕ → Fm σ
  | 0 => .tt
  | n + 1 => .and (eqB X Y n) (.iff (X n) (Y n))

/-- `x < y` on the first `n` bits. -/
def ltB (X Y : ℕ → Fm σ) : ℕ → Fm σ
  | 0 => .ff
  | n + 1 => .or (.and (.neg (X n)) (Y n)) (.and (.iff (X n) (Y n)) (ltB X Y n))

/-- All of the first `n` bits are zero. -/
def zeroB (X : ℕ → Fm σ) : ℕ → Fm σ
  | 0 => .tt
  | n + 1 => .and (zeroB X n) (.neg (X n))

/-- All of the first `n` bits are one. -/
def oneB (X : ℕ → Fm σ) : ℕ → Fm σ
  | 0 => .tt
  | n + 1 => .and (oneB X n) (X n)

/-- `y = x + 1` on the first `n` bits. -/
def succB (X Y : ℕ → Fm σ) : ℕ → Fm σ
  | 0 => .ff
  | n + 1 => .or (.and (.iff (X n) (Y n)) (succB X Y n))
      (.and (.neg (X n)) (.and (Y n) (.and (oneB X n) (zeroB Y n))))

section Sem

variable {A : Type} {J : LInterp σ A} {l : List A} {X Y : ℕ → Fm σ} {x y : ℕ → Bool}

theorem holds_eqB (hX : ∀ j, (X j).Holds J l ↔ x j = true) (hY : ∀ j, (Y j).Holds J l ↔ y j = true) :
    ∀ n, (eqB X Y n).Holds J l ↔ bval x n = bval y n
  | 0 => by simp [eqB]
  | n + 1 => by
    have h1 := bval_lt x n
    have h2 := bval_lt y n
    simp only [eqB, Fm.holds_and, Fm.holds_iff, hX, hY, holds_eqB hX hY n, bval_succ]
    cases x n <;> cases y n <;> simp <;> omega

theorem holds_ltB (hX : ∀ j, (X j).Holds J l ↔ x j = true) (hY : ∀ j, (Y j).Holds J l ↔ y j = true) :
    ∀ n, (ltB X Y n).Holds J l ↔ bval x n < bval y n
  | 0 => by simp [ltB]
  | n + 1 => by
    have h1 := bval_lt x n
    have h2 := bval_lt y n
    simp only [ltB, Fm.holds_or, Fm.holds_and, Fm.holds_neg, Fm.holds_iff, hX, hY,
      holds_ltB hX hY n, bval_succ]
    cases x n <;> cases y n <;> simp <;> omega

theorem holds_zeroB (hX : ∀ j, (X j).Holds J l ↔ x j = true) :
    ∀ n, (zeroB X n).Holds J l ↔ bval x n = 0
  | 0 => by simp [zeroB]
  | n + 1 => by
    simp only [zeroB, Fm.holds_and, Fm.holds_neg, hX, holds_zeroB hX n, bval_succ]
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    cases x n <;> simp

theorem holds_oneB (hX : ∀ j, (X j).Holds J l ↔ x j = true) :
    ∀ n, (oneB X n).Holds J l ↔ bval x n + 1 = 2 ^ n
  | 0 => by simp [oneB]
  | n + 1 => by
    have h1 := bval_lt x n
    simp only [oneB, Fm.holds_and, hX, holds_oneB hX n, bval_succ, Nat.pow_succ]
    cases x n <;> simp <;> omega

theorem holds_succB (hX : ∀ j, (X j).Holds J l ↔ x j = true)
    (hY : ∀ j, (Y j).Holds J l ↔ y j = true) :
    ∀ n, (succB X Y n).Holds J l ↔ bval y n = bval x n + 1
  | 0 => by simp [succB]
  | n + 1 => by
    have h1 := bval_lt x n
    have h2 := bval_lt y n
    simp only [succB, Fm.holds_or, Fm.holds_and, Fm.holds_neg, Fm.holds_iff, hX, hY,
      holds_succB hX hY n, holds_oneB hX n, holds_zeroB hY n, bval_succ]
    cases x n <;> cases y n <;> simp <;> omega

end Sem

/-! ### Scoping and size -/

section Scope

variable {N k : ℕ} {X Y : ℕ → Fm σ}

theorem eqB_scoped (hk : k ≤ N) (hX : ∀ j, (X j).Scoped N k) (hY : ∀ j, (Y j).Scoped N k) :
    ∀ n, (eqB X Y n).Scoped N k
  | 0 => hk
  | n + 1 => ⟨eqB_scoped hk hX hY n, scoped_iff.mpr ⟨hX n, hY n⟩⟩

theorem ltB_scoped (hk : k ≤ N) (hX : ∀ j, (X j).Scoped N k) (hY : ∀ j, (Y j).Scoped N k) :
    ∀ n, (ltB X Y n).Scoped N k
  | 0 => hk
  | n + 1 => ⟨⟨hX n, hY n⟩, scoped_iff.mpr ⟨hX n, hY n⟩, ltB_scoped hk hX hY n⟩

theorem zeroB_scoped (hk : k ≤ N) (hX : ∀ j, (X j).Scoped N k) : ∀ n, (zeroB X n).Scoped N k
  | 0 => hk
  | n + 1 => ⟨zeroB_scoped hk hX n, hX n⟩

theorem oneB_scoped (hk : k ≤ N) (hX : ∀ j, (X j).Scoped N k) : ∀ n, (oneB X n).Scoped N k
  | 0 => hk
  | n + 1 => ⟨oneB_scoped hk hX n, hX n⟩

theorem succB_scoped (hk : k ≤ N) (hX : ∀ j, (X j).Scoped N k) (hY : ∀ j, (Y j).Scoped N k) :
    ∀ n, (succB X Y n).Scoped N k
  | 0 => hk
  | n + 1 => ⟨⟨scoped_iff.mpr ⟨hX n, hY n⟩, succB_scoped hk hX hY n⟩,
      hX n, hY n, oneB_scoped hk hX n, zeroB_scoped hk hY n⟩

variable (hX : ∀ j, (X j).size = 1) (hY : ∀ j, (Y j).size = 1)
include hX hY

theorem size_eqB : ∀ n, (eqB X Y n).size = 12 * n + 1
  | 0 => rfl
  | n + 1 => by
    simp only [eqB, Fm.size, Fm.iff, Fm.imp, hX, hY, size_eqB n]
    omega

theorem size_ltB : ∀ n, (ltB X Y n).size = 20 * n + 2
  | 0 => rfl
  | n + 1 => by
    simp only [ltB, Fm.size, Fm.or, Fm.iff, Fm.imp, hX, hY, size_ltB n]
    omega

omit hY in
theorem size_zeroB : ∀ n, (zeroB X n).size = 3 * n + 1
  | 0 => rfl
  | n + 1 => by
    simp only [zeroB, Fm.size, hX, size_zeroB n]
    omega

omit hY in
theorem size_oneB : ∀ n, (oneB X n).size = 2 * n + 1
  | 0 => rfl
  | n + 1 => by
    simp only [oneB, Fm.size, hX, size_oneB n]
    omega

theorem size_succB : ∀ n, (succB X Y n).size ≤ 30 * (n + 1) ^ 2
  | 0 => by simp [succB, Fm.ff, Fm.size]
  | n + 1 => by
    have ih := size_succB n
    simp only [succB, Fm.size, Fm.or, Fm.iff, Fm.imp, hX, hY, size_oneB hX, size_zeroB hY]
    have : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [this]
    omega

end Scope

end AlgLower

end OpenProblems
