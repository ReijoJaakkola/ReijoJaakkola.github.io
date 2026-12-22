import OpenProblems.PBML.CountComplete
import OpenProblems.PBML.CountReduce

/-!
# Theorem `mod:th:count`, upper bound

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), Theorem `mod:th:count`: satisfiability of graded
`PML(p, s, ¬)` (`GFml`, `Graded.lean`), with arbitrary arities and binary thresholds, over models
of any cardinality. The upper bound is stated as a witness bound: a formula is satisfiable iff it
has a valid certificate (`Cert.Valid`, `CountCert.lean`) whose unbounded data are small
(`count_upper`):

* at most `dnB φ` distinguished elements,
* at most `suppB φ` profiles of positive multiplicity,
* every multiplicity and every red total is `∞` or below `valB φ`.

The remaining data of a certificate are tables over the parts, the cells and the profiles listed
above, and at most `B` listed tuples per cell. `count_counts` bounds the numbers of parts, cells,
rows and profiles and the cutoff `K` in terms of `|φ|` (binary size), and `count_size` turns all
bounds into closed forms: with `n = |φ|`, at most `2^(4 (n + 3)²)` parts, cells and distinguished
elements, at most `2^(12 (n + 3)²)` profiles of positive multiplicity, finite numbers below
`2^(2^(16 (n + 3)²))`, and at most `2^(2^(16 (n + 3)²))` profiles in all, so that every profile
and every finite number has a description of `2^(16 (n + 3)²)` bits. `count_upper_size` is the
witness bound with these closed forms.

The proof combines soundness (`Sound.sound`, `CountSound.lean`), completeness (`complete`,
`CountComplete.lean`) and the reduction of the support and of the magnitudes (`reduce`,
`CountReduce.lean`). Differences from the manuscript are listed in those files; in particular,
models of every cardinality are covered directly, without Löwenheim–Skolem, and complexity classes
are not formalized.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model)

namespace CountUp

open Count (H B)

variable {σ : Sig}

/-- The bound on the number of distinguished elements. -/
noncomputable def dnB (φ : GFml σ) : ℕ :=
  Fintype.card (Part φ) + Fintype.card (Cell φ) * (B (cutK φ) * φ.size)

/-- The bound on the finite multiplicities and red totals. -/
noncomputable def valB (φ : GFml σ) : ℕ :=
  Gap.lev (cutK φ) ((dnB φ + suppB φ) * cutK φ + 1) (suppB φ + 1)

/-- **Theorem `mod:th:count`, upper bound.** A graded formula of `PML(p, s, ¬)` is satisfiable iff
it has a valid certificate with at most `dnB φ` distinguished elements, at most `suppB φ` profiles
of positive multiplicity, and multiplicities and red totals that are infinite or below
`valB φ`. -/
theorem count_upper (φ : GFml σ) :
    GSatisfiable.{u} φ ↔ ∃ C : Cert φ, C.Valid ∧ C.dn ≤ dnB φ ∧
      (Finset.univ.filter fun p => C.mult p ≠ 0).card ≤ suppB φ ∧
      (∀ p, C.mult p = ⊤ ∨ C.mult p < valB φ) ∧ (∀ c, C.MQ c = ⊤ ∨ C.MQ c < valB φ) := by
  constructor
  · intro h
    obtain ⟨C, hV, hdn⟩ := complete h
    have hA : (C.dn + suppB φ) * cutK φ + 1 ≤ (dnB φ + suppB φ) * cutK φ + 1 := by
      have : C.dn ≤ dnB φ := hdn
      gcongr
    obtain ⟨C', hV', hdn', hs, hm, hq⟩ := reduce hV hA
    exact ⟨C', hV', hdn'.trans_le hdn, hs, hm, hq⟩
  · rintro ⟨C, hV, -⟩
    exact Sound.sound hV

/-! ### Counts -/

theorem card_part_le (φ : GFml σ) : Fintype.card (Part φ) ≤ 2 ^ φ.size * (H (cutK φ) + 1) := by
  classical
  simp only [Part, GType, Fintype.card_prod, Fintype.card_fun, Fintype.card_prop,
    Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (length_gsubs_le φ))

theorem card_cell_le (φ : GFml σ) :
    Fintype.card (Cell φ) ≤ φ.size * Fintype.card (Part φ) ^ φ.size := by
  classical
  have hP : 1 ≤ Fintype.card (Part φ) := Fintype.card_pos
  rw [Fintype.card_sigma]
  calc ∑ R : ORel φ, Fintype.card (Fin (σ.nargs R.1 + 2) → Part φ)
      ≤ ∑ _R : ORel φ, Fintype.card (Part φ) ^ φ.size := Finset.sum_le_sum fun R _ => by
        rw [Fintype.card_fun, Fintype.card_fin]
        exact Nat.pow_le_pow_right hP (ORel.arity_le R)
    _ = Fintype.card (ORel φ) * Fintype.card (Part φ) ^ φ.size := by simp
    _ ≤ φ.size * Fintype.card (Part φ) ^ φ.size :=
        Nat.mul_le_mul_right _ (ORel.card_le.trans (length_gsubs_le φ))

theorem card_row_le (φ : GFml σ) : Fintype.card (Row φ) ≤
    Fintype.card (Part φ) * (1 + 2 * Fintype.card (Cell φ)) + Fintype.card (Cell φ) * φ.size := by
  classical
  have h : ∑ c : Cell φ, (σ.nargs c.1.1 + 2) ≤ Fintype.card (Cell φ) * φ.size := by
    calc ∑ c : Cell φ, (σ.nargs c.1.1 + 2) ≤ ∑ _c : Cell φ, φ.size :=
          Finset.sum_le_sum fun c _ => ORel.arity_le c.1
      _ = Fintype.card (Cell φ) * φ.size := by simp
  have e : Fintype.card (Row φ) = Fintype.card (Part φ) +
      (Fintype.card (Cell φ) * (2 * Fintype.card (Part φ)) +
        ∑ c : Cell φ, (σ.nargs c.1.1 + 2)) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod (Cell φ) (Bool × Part φ),
      Fintype.card_prod Bool (Part φ), Fintype.card_bool,
      Fintype.card_sigma (α := fun c : Cell φ => Fin (σ.nargs c.1.1 + 2))]
    simp only [Fintype.card_fin]
  rw [e]
  nlinarith [h]

theorem card_profile_le (φ : GFml σ) : Fintype.card (Profile φ) ≤
    Fintype.card (Part φ) *
      (2 ^ Fintype.card (Cell φ) * (cutK φ + 1) ^ (Fintype.card (Cell φ) * φ.size)) := by
  classical
  let _ : DecidableEq (Cell φ) := Classical.decEq _
  rw [← Fintype.card_congr (Profile.equiv φ)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_pi,
    Fintype.card_fin]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  calc ∏ c : Cell φ, (cutK φ + 1) ^ (σ.nargs c.1.1 + 2)
      ≤ ∏ _c : Cell φ, (cutK φ + 1) ^ φ.size :=
        Finset.prod_le_prod fun c _ => Nat.pow_le_pow_right (Nat.succ_pos _) (ORel.arity_le c.1)
    _ = (cutK φ + 1) ^ (Fintype.card (Cell φ) * φ.size) := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

/-- **Counts.** The cutoff, and the numbers of parts, cells, rows and profiles, in terms of the
binary size `|φ|`. -/
theorem count_counts (φ : GFml σ) :
    cutK φ ≤ 2 ^ φ.size ∧
    Fintype.card (Part φ) ≤ 2 ^ φ.size * (H (cutK φ) + 1) ∧
    Fintype.card (Cell φ) ≤ φ.size * Fintype.card (Part φ) ^ φ.size ∧
    Fintype.card (Row φ) ≤
      Fintype.card (Part φ) * (1 + 2 * Fintype.card (Cell φ)) + Fintype.card (Cell φ) * φ.size ∧
    Fintype.card (Profile φ) ≤ Fintype.card (Part φ) *
      (2 ^ Fintype.card (Cell φ) * (cutK φ + 1) ^ (Fintype.card (Cell φ) * φ.size)) :=
  ⟨cutK_le φ, card_part_le φ, card_cell_le φ, card_row_le φ, card_profile_le φ⟩

/-! ### Closed forms -/

theorem eleven_mul_le_two_pow {m : ℕ} (hm : 64 ≤ m) : 11 * m ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have e : 2 ^ (k + 4) = 2 ^ k * 16 := by rw [pow_add]; norm_num
  rw [e]
  omega

theorem poly1 {X : ℕ} (h : 16 ≤ X) : 12 * X ^ 2 + 2 * X ≤ X ^ 3 := by
  have h1 : 16 * X ^ 2 ≤ X ^ 3 := by
    calc 16 * X ^ 2 ≤ X * X ^ 2 := Nat.mul_le_mul_right _ h
      _ = X ^ 3 := by ring
  have h2 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
  omega

theorem poly2 {X : ℕ} (h : 16 ≤ X) : (X + X ^ 3) * X + X ≤ X ^ 5 := by
  have e : (X + X ^ 3) * X + X = X ^ 2 + X ^ 4 + X := by ring
  have h1 : 16 * X ^ 4 ≤ X ^ 5 := by
    calc 16 * X ^ 4 ≤ X * X ^ 4 := Nat.mul_le_mul_right _ h
      _ = X ^ 5 := by ring
  have h2 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : X ≤ X ^ 4 := Nat.le_self_pow (by norm_num) X
  rw [e]
  omega

theorem poly3 {X : ℕ} (h : 16 ≤ X) : X + (X + X * (X * X)) ≤ X ^ 4 := by
  have e : X + (X + X * (X * X)) = 2 * X + X ^ 3 := by ring
  have h1 : 16 * X ^ 3 ≤ X ^ 4 := by
    calc 16 * X ^ 3 ≤ X * X ^ 3 := Nat.mul_le_mul_right _ h
      _ = X ^ 4 := by ring
  have h3 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
  rw [e]
  omega

/-- The arithmetic behind `count_size`, for `n = |φ|`, the cutoff `K`, and the numbers `P`, `C`,
`D` of parts, cells and rows. -/
theorem closed_arith {n K P C D : ℕ} (hn : 1 ≤ n) (hK : K ≤ 2 ^ n)
    (hP : P ≤ 2 ^ n * (H K + 1)) (hC : C ≤ n * P ^ n)
    (hD : D ≤ P * (1 + 2 * C) + C * n) :
    P ≤ 2 ^ (4 * (n + 3) ^ 2) ∧ C ≤ 2 ^ (4 * (n + 3) ^ 2) ∧
    P + C * (B K * n) ≤ 2 ^ (4 * (n + 3) ^ 2) ∧
    D + esT D K ≤ 2 ^ (12 * (n + 3) ^ 2) ∧
    Gap.lev K ((P + C * (B K * n) + (D + esT D K)) * K + 1) (D + esT D K + 1) ≤
      2 ^ (2 ^ (16 * (n + 3) ^ 2)) ∧
    P * (2 ^ C * (K + 1) ^ (C * n)) ≤ 2 ^ (2 ^ (16 * (n + 3) ^ 2)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = 4 * (n + 3) ^ 2 := ⟨_, rfl⟩
  have e12 : 12 * (n + 3) ^ 2 = 3 * m := by rw [hm]; ring
  have e16 : 16 * (n + 3) ^ 2 = 4 * m := by rw [hm]; ring
  rw [← hm, e12, e16]
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ m := ⟨_, rfl⟩
  have hX3 : 2 ^ (3 * m) = X ^ 3 := by rw [hX, ← pow_mul, mul_comm]
  have hX4 : 2 ^ (4 * m) = X ^ 4 := by rw [hX, ← pow_mul, mul_comm]
  rw [← hX, hX3, hX4]
  have esq : (n + 3) ^ 2 = n ^ 2 + 6 * n + 9 := by ring
  have hm64 : 64 ≤ m := by
    have : 4 ^ 2 ≤ (n + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hma : 3 * n ^ 2 + 12 * n + 11 ≤ m := by omega
  have hnm : n + 1 ≤ m := by omega
  have h11 : 11 * m ≤ X := hX ▸ eleven_mul_le_two_pow hm64
  have hX16 : 16 ≤ X := by omega
  -- the cutoff
  have hn1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hK1 : K + 1 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
  have hKX : K + 1 ≤ X := hK1.trans (hX ▸ Nat.pow_le_pow_right (by norm_num) hnm)
  have hK2 : (K + 1) ^ 2 ≤ 2 ^ (2 * n + 2) := by
    calc (K + 1) ^ 2 ≤ (2 ^ (n + 1)) ^ 2 := Nat.pow_le_pow_left hK1 2
      _ = 2 ^ (2 * n + 2) := by rw [← pow_mul]; congr 1; ring
  have hq1 : 1 ≤ 2 ^ (2 * n + 2) := Nat.one_le_two_pow
  have hH : H K + 1 ≤ 2 ^ (2 * n + 8) := by
    have e : 2 ^ (2 * n + 8) = 2 ^ (2 * n + 2) * 64 := by
      rw [show 2 * n + 8 = (2 * n + 2) + 6 by ring, pow_add]; norm_num
    show 32 * (K + 1) ^ 2 + 1 ≤ _
    rw [e]
    omega
  -- parts, cells, rows
  have hP' : P ≤ 2 ^ (3 * n + 8) := by
    calc P ≤ 2 ^ n * (H K + 1) := hP
      _ ≤ 2 ^ n * 2 ^ (2 * n + 8) := Nat.mul_le_mul_left _ hH
      _ = 2 ^ (3 * n + 8) := by rw [← pow_add]; congr 1; ring
  have hC' : C ≤ 2 ^ (3 * n ^ 2 + 9 * n) := by
    calc C ≤ n * P ^ n := hC
      _ ≤ 2 ^ n * (2 ^ (3 * n + 8)) ^ n :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hP' n)
      _ = 2 ^ (3 * n ^ 2 + 9 * n) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hY1 : 1 ≤ 2 ^ (3 * n ^ 2 + 9 * n) := Nat.one_le_two_pow
  have hD' : D ≤ 2 ^ (3 * n ^ 2 + 12 * n + 11) := by
    have h1 : 1 + 2 * C ≤ 2 ^ (3 * n ^ 2 + 9 * n + 2) := by
      have e : 2 ^ (3 * n ^ 2 + 9 * n + 2) = 2 ^ (3 * n ^ 2 + 9 * n) * 4 := by
        rw [pow_add]; norm_num
      rw [e]
      omega
    have h2 : P * (1 + 2 * C) ≤ 2 ^ (3 * n ^ 2 + 12 * n + 10) := by
      calc P * (1 + 2 * C) ≤ 2 ^ (3 * n + 8) * 2 ^ (3 * n ^ 2 + 9 * n + 2) :=
            Nat.mul_le_mul hP' h1
        _ = 2 ^ (3 * n ^ 2 + 12 * n + 10) := by rw [← pow_add]; congr 1; ring
    have h3 : C * n ≤ 2 ^ (3 * n ^ 2 + 12 * n + 10) := by
      calc C * n ≤ 2 ^ (3 * n ^ 2 + 9 * n) * 2 ^ n := Nat.mul_le_mul hC' Nat.lt_two_pow_self.le
        _ = 2 ^ (3 * n ^ 2 + 10 * n) := by rw [← pow_add]; congr 1; ring
        _ ≤ 2 ^ (3 * n ^ 2 + 12 * n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2 ^ (3 * n ^ 2 + 12 * n + 11) = 2 ^ (3 * n ^ 2 + 12 * n + 10) * 2 := by
      rw [pow_succ]
    rw [e]
    omega
  have hXa : 2 ^ (3 * n ^ 2 + 12 * n + 11) ≤ X := hX ▸ Nat.pow_le_pow_right (by norm_num) hma
  have hDX : D ≤ X := hD'.trans hXa
  have hPX : P ≤ X :=
    hP'.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hXa)
  have hCX : C ≤ X :=
    hC'.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hXa)
  -- distinguished elements
  have hB : B K * n ≤ 2 ^ (3 * n + 5) := by
    have h1 : B K ≤ 2 ^ (2 * n + 5) := by
      show 8 * (K + 1) ^ 2 ≤ _
      have e : 2 ^ (2 * n + 5) = 2 ^ (2 * n + 2) * 8 := by
        rw [show 2 * n + 5 = (2 * n + 2) + 3 by ring, pow_add]; norm_num
      rw [e]
      omega
    calc B K * n ≤ 2 ^ (2 * n + 5) * 2 ^ n := Nat.mul_le_mul h1 Nat.lt_two_pow_self.le
      _ = 2 ^ (3 * n + 5) := by rw [← pow_add]; congr 1; ring
  have hdn : P + C * (B K * n) ≤ X := by
    have h1 : C * (B K * n) ≤ 2 ^ (3 * n ^ 2 + 12 * n + 5) := by
      calc C * (B K * n) ≤ 2 ^ (3 * n ^ 2 + 9 * n) * 2 ^ (3 * n + 5) := Nat.mul_le_mul hC' hB
        _ = 2 ^ (3 * n ^ 2 + 12 * n + 5) := by rw [← pow_add]; congr 1; ring
    have h2 : P ≤ 2 ^ (3 * n ^ 2 + 12 * n + 5) :=
      hP'.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 : 2 ^ (3 * n ^ 2 + 12 * n + 5) * 2 ≤ X := by
      rw [← pow_succ]
      exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hXa
    omega
  -- the support
  have hKX' : K ≤ X := by omega
  have hsupp : D + esT D K ≤ X ^ 3 := by
    unfold esT
    calc D + (D * (4 * (D + K + 2)) + 1) ≤ X + (X * (4 * (X + X + X)) + X) := by
          gcongr <;> omega
      _ = 12 * X ^ 2 + 2 * X := by ring
      _ ≤ X ^ 3 := poly1 hX16
  -- the magnitudes
  have hA : (P + C * (B K * n) + (D + esT D K)) * K + 1 ≤ X ^ 5 := by
    calc (P + C * (B K * n) + (D + esT D K)) * K + 1 ≤ (X + X ^ 3) * X + X := by
          gcongr <;> omega
      _ ≤ X ^ 5 := poly2 hX16
  have hX3' : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hexp : m * (5 * X ^ 3 + 6) ≤ X ^ 4 := by
    calc m * (5 * X ^ 3 + 6) ≤ m * (11 * X ^ 3) := Nat.mul_le_mul_left _ (by omega)
      _ = 11 * m * X ^ 3 := by ring
      _ ≤ X * X ^ 3 := Nat.mul_le_mul_right _ h11
      _ = X ^ 4 := by ring
  have hval : Gap.lev K ((P + C * (B K * n) + (D + esT D K)) * K + 1) (D + esT D K + 1) ≤
      2 ^ (X ^ 4) := by
    unfold Gap.lev
    calc (K + 1) * ((P + C * (B K * n) + (D + esT D K)) * K + 1) ^ (D + esT D K + 1)
        ≤ X * (X ^ 5) ^ (X ^ 3 + 1) :=
          Nat.mul_le_mul hKX ((Nat.pow_le_pow_left hA _).trans
            (Nat.pow_le_pow_right (by positivity) (by omega)))
      _ = X ^ (5 * X ^ 3 + 6) := by ring
      _ = (2 ^ m) ^ (5 * X ^ 3 + 6) := by rw [← hX]
      _ = 2 ^ (m * (5 * X ^ 3 + 6)) := (pow_mul 2 m _).symm
      _ ≤ 2 ^ (X ^ 4) := Nat.pow_le_pow_right (by norm_num) hexp
  -- profiles
  have hprof : P * (2 ^ C * (K + 1) ^ (C * n)) ≤ 2 ^ (X ^ 4) := by
    have hnX : n ≤ X := by omega
    have hmX : m ≤ X := by omega
    have h1 : (K + 1) ^ (C * n) ≤ X ^ (X * X) :=
      (Nat.pow_le_pow_left hKX _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul hCX hnX))
    have h2 : 2 ^ C ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hCX
    have h3 : m + (X + m * (X * X)) ≤ X ^ 4 := by
      calc m + (X + m * (X * X)) ≤ X + (X + X * (X * X)) := by gcongr
        _ ≤ X ^ 4 := poly3 hX16
    calc P * (2 ^ C * (K + 1) ^ (C * n)) ≤ X * (2 ^ X * X ^ (X * X)) :=
          Nat.mul_le_mul hPX (Nat.mul_le_mul h2 h1)
      _ = 2 ^ m * (2 ^ X * (2 ^ m) ^ (X * X)) := by rw [← hX]
      _ = 2 ^ (m + (X + m * (X * X))) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (X ^ 4) := Nat.pow_le_pow_right (by norm_num) h3
  exact ⟨hPX, hCX, hdn, hsupp, hval, hprof⟩

/-- **Closed forms.** With `n = |φ|` (binary size): at most `2^(4 (n + 3)²)` parts, cells and
distinguished elements, at most `2^(12 (n + 3)²)` profiles of positive multiplicity, finite
multiplicities and red totals below `2^(2^(16 (n + 3)²))`, and at most `2^(2^(16 (n + 3)²))`
profiles in all (so a profile has a description of `2^(16 (n + 3)²)` bits). -/
theorem count_size (φ : GFml σ) :
    dnB φ ≤ 2 ^ (4 * (φ.size + 3) ^ 2) ∧
    suppB φ ≤ 2 ^ (12 * (φ.size + 3) ^ 2) ∧
    valB φ ≤ 2 ^ (2 ^ (16 * (φ.size + 3) ^ 2)) ∧
    Fintype.card (Part φ) ≤ 2 ^ (4 * (φ.size + 3) ^ 2) ∧
    Fintype.card (Cell φ) ≤ 2 ^ (4 * (φ.size + 3) ^ 2) ∧
    Fintype.card (Profile φ) ≤ 2 ^ (2 ^ (16 * (φ.size + 3) ^ 2)) := by
  obtain ⟨hK, hP, hC, hD, hPr⟩ := count_counts φ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := closed_arith (one_le_gsize φ) hK hP hC hD
  exact ⟨h3, h4, h5, h1, h2, hPr.trans h6⟩

/-- **Theorem `mod:th:count`, upper bound, closed form.** With `n = |φ|` (binary size), `φ` is
satisfiable iff it has a valid certificate with at most `2^(4 (n + 3)²)` distinguished elements,
at most `2^(12 (n + 3)²)` profiles of positive multiplicity, and multiplicities and red totals
that are infinite or below `2^(2^(16 (n + 3)²))`. -/
theorem count_upper_size (φ : GFml σ) :
    GSatisfiable.{u} φ ↔ ∃ C : Cert φ, C.Valid ∧ C.dn ≤ 2 ^ (4 * (φ.size + 3) ^ 2) ∧
      (Finset.univ.filter fun p => C.mult p ≠ 0).card ≤ 2 ^ (12 * (φ.size + 3) ^ 2) ∧
      (∀ p, C.mult p = ⊤ ∨ C.mult p < ((2 ^ (2 ^ (16 * (φ.size + 3) ^ 2)) : ℕ) : ℕ∞)) ∧
      (∀ c, C.MQ c = ⊤ ∨ C.MQ c < ((2 ^ (2 ^ (16 * (φ.size + 3) ^ 2)) : ℕ) : ℕ∞)) := by
  obtain ⟨h1, h2, h3, -⟩ := count_size φ
  have h3' : ((valB φ : ℕ) : ℕ∞) ≤ ((2 ^ (2 ^ (16 * (φ.size + 3) ^ 2)) : ℕ) : ℕ∞) := by
    exact_mod_cast h3
  constructor
  · intro h
    obtain ⟨C, hV, hdn, hs, hm, hq⟩ := (count_upper.{u} φ).1 h
    refine ⟨C, hV, hdn.trans h1, hs.trans h2, fun p => ?_, fun c => ?_⟩
    · rcases hm p with hp | hp
      · exact Or.inl hp
      · exact Or.inr (hp.trans_le h3')
    · rcases hq c with hc | hc
      · exact Or.inl hc
      · exact Or.inr (hc.trans_le h3')
  · rintro ⟨C, hV, -⟩
    exact Sound.sound hV

end CountUp

end PBML

end OpenProblems