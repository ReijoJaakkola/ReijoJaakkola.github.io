import OpenProblems.PBML.CountCert
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Nat.Log

/-!
# Small certificates for graded `PML(p, s, ¬)`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:count`, upper bound,
§"Size of a certificate". A valid certificate (`Cert.Valid`, `CountCert.lean`) can be replaced by
a valid certificate with the same distinguished elements, few profiles of positive multiplicity,
and small finite multiplicities and red totals (`reduce`).

* The *rows* (`Row`) are the aggregate quantities through which validity depends on the
  multiplicities: the population of every part, the number of elements of a part choosing a sign
  in a cell (case 2), and the total of the red values at a position of a cell (case 4). Every
  entry of a row is at most `K` (`rowF_le`). Validity survives every change of the multiplicities
  that keeps the support inside the old one and turns every row `x` into `cap T x` (unchanged
  below `T`, infinite from `T` on) for a fixed `T > K`, the red totals being capped in the same way
  (`valid_cap`). With `T = ∞` the rows are unchanged.
* **Support** (`Support.reduceE`): one profile of infinite multiplicity is kept for every infinite
  row; the finite multiplicities are reduced by the pigeonhole argument of Eisenbrand and Shmonin:
  among `t` profiles of the support with `(tK + 1)^D < 2^t`, two different subsets have equal row
  sums, and moving weight from one to the other removes a profile from the support.
* **Magnitudes** (`Gap`): with at most `s` profiles in the support, one of the `s + 1` intervals
  `[lev j, lev (j + 1))`, `lev j = (K + 1) A^j`, contains no multiplicity; every multiplicity above
  this interval becomes `∞`, and then every row is capped at `lev (j + 1)` (`Gap.row_cap`).

Differences from the manuscript: the certificates use the support bound
`D + D · 4 (D + K + 2) + 1` for `D` rows (`esT`); the manuscript's bound `D + 2 D log₂ (4 D K)` is
proved as `Support.reduceE_log`, with the logarithm rounded up and for `D, K ≥ 1`. Both are
singly exponential in `|φ|`. The sizes of the finite numbers come from the gap argument above, in
place of the bound of Papadimitriou on solutions of integer programs.
-/

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model)

namespace CountUp

open Count (H B)

/-! ### Capping -/

/-- Capping at `T`: values below `T` are kept, the others become `∞`. -/
def cap (T x : ℕ∞) : ℕ∞ := if x < T then x else ⊤

theorem le_cap (T x : ℕ∞) : x ≤ cap T x := by
  unfold cap
  split_ifs
  · exact le_rfl
  · exact le_top

theorem cap_of_lt {T x : ℕ∞} (h : x < T) : cap T x = x := by
  unfold cap
  exact ite_eq_left h

theorem cap_of_le {T x : ℕ∞} (h : T ≤ x) : cap T x = ⊤ := by
  unfold cap
  exact ite_eq_right (not_lt.2 h)

theorem cap_mono (T : ℕ∞) {x y : ℕ∞} (h : x ≤ y) : cap T x ≤ cap T y := by
  by_cases hy : y < T
  · rw [cap_of_lt hy, cap_of_lt (h.trans_lt hy)]
    exact h
  · rw [cap_of_le (not_lt.1 hy)]
    exact le_top

theorem cap_top (x : ℕ∞) : cap ⊤ x = x := by
  by_cases hx : x = ⊤
  · rw [hx, cap_of_le le_rfl]
  · exact cap_of_lt (lt_top_iff_ne_top.2 hx)

theorem cap_zero {T : ℕ∞} (hT : 0 < T) : cap T 0 = 0 := cap_of_lt hT

/-! ### The support reduction -/

namespace Support

variable {P ι : Type*} [Fintype P] [Fintype ι]

/-- The support of a vector of natural multiplicities. -/
def supp (l : P → ℕ) : Finset P := Finset.univ.filter fun p => l p ≠ 0

theorem mem_supp {l : P → ℕ} {p : P} : p ∈ supp l ↔ l p ≠ 0 := by
  simp [supp]

/-- Moving weight from one side of a balanced pair of disjoint sets to the other side. -/
theorem shift (v : P → ι → ℕ) (l : P → ℕ) (A₁ A₂ : Finset P) (hd : Disjoint A₁ A₂)
    (h₁ : A₁ ⊆ supp l) (h₂ : A₂ ⊆ supp l) (hne : A₁.Nonempty)
    (heq : ∀ r, ∑ p ∈ A₁, v p r = ∑ p ∈ A₂, v p r) :
    ∃ l' : P → ℕ, supp l' ⊆ supp l ∧ (supp l').card < (supp l).card ∧
      ∀ r, ∑ p, l' p * v p r = ∑ p, l p * v p r := by
  classical
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image A₁ l hne
  let l' : P → ℕ := fun p =>
    if p ∈ A₁ then l p - l p₀ else if p ∈ A₂ then l p + l p₀ else l p
  have key : ∀ p, l' p + (if p ∈ A₁ then l p₀ else 0) = l p + (if p ∈ A₂ then l p₀ else 0) := by
    intro p
    by_cases hp1 : p ∈ A₁
    · have hp2 : p ∉ A₂ := Finset.disjoint_left.1 hd hp1
      simp only [l', hp1, hp2, ite_true, ite_false, add_zero]
      exact Nat.sub_add_cancel (hmin p hp1)
    · by_cases hp2 : p ∈ A₂
      · simp [l', hp1, hp2]
      · simp [l', hp1, hp2]
  have hsub : supp l' ⊆ supp l := by
    intro p hp
    rw [mem_supp] at hp ⊢
    by_cases hp1 : p ∈ A₁
    · intro h0
      apply hp
      simp only [l', hp1, ite_true, h0, Nat.zero_sub]
    · by_cases hp2 : p ∈ A₂
      · exact mem_supp.1 (h₂ hp2)
      · simpa [l', hp1, hp2] using hp
  refine ⟨l', hsub, Finset.card_lt_card ⟨hsub, fun h => ?_⟩, fun r => ?_⟩
  · have := h (h₁ hp₀)
    rw [mem_supp] at this
    apply this
    simp [l', hp₀]
  · have h1 : ∑ p, (l' p + (if p ∈ A₁ then l p₀ else 0)) * v p r =
        ∑ p, (l p + (if p ∈ A₂ then l p₀ else 0)) * v p r :=
      Finset.sum_congr rfl fun p _ => by rw [key p]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul] at h1
    rw [Finset.sum_ite_mem_eq, Finset.sum_ite_mem_eq, ← Finset.mul_sum, ← Finset.mul_sum,
      heq r] at h1
    exact Nat.add_right_cancel h1

/-- One step of the pigeonhole argument of Eisenbrand and Shmonin. -/
theorem step (v : P → ι → ℕ) (K : ℕ) (hv : ∀ p r, v p r ≤ K) (t : ℕ)
    (ht : (t * K + 1) ^ Fintype.card ι < 2 ^ t) (l : P → ℕ) (hl : t ≤ (supp l).card) :
    ∃ l' : P → ℕ, supp l' ⊆ supp l ∧ (supp l').card < (supp l).card ∧
      ∀ r, ∑ p, l' p * v p r = ∑ p, l p * v p r := by
  classical
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hl
  have hmaps : ∀ A ∈ S.powerset, (fun r => ∑ p ∈ A, v p r) ∈
      Fintype.piFinset (fun _ : ι => Finset.range (t * K + 1)) := by
    intro A hA
    rw [Fintype.mem_piFinset]
    intro r
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc ∑ p ∈ A, v p r ≤ ∑ _p ∈ A, K := Finset.sum_le_sum fun p _ => hv p r
      _ = A.card * K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ t * K := Nat.mul_le_mul_right _ (hSc ▸ Finset.card_le_card (Finset.mem_powerset.1 hA))
  have hc : (Fintype.piFinset fun _ : ι => Finset.range (t * K + 1)).card < S.powerset.card := by
    rw [Fintype.card_piFinset, Finset.card_powerset, hSc]
    simpa using ht
  obtain ⟨A, hA, A', hA', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have hA0 := Finset.mem_powerset.1 hA
  have hA0' := Finset.mem_powerset.1 hA'
  have hbal : ∀ r, ∑ p ∈ A \ A', v p r = ∑ p ∈ A' \ A, v p r := by
    intro r
    have h := congrFun heq r
    have e1 := Finset.sum_inter_add_sum_sdiff A A' fun p => v p r
    have e2 := Finset.sum_inter_add_sum_sdiff A' A fun p => v p r
    rw [Finset.inter_comm] at e2
    omega
  have hdisj : Disjoint (A \ A') (A' \ A) :=
    Finset.disjoint_left.2 fun p h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
  have hsub1 : A \ A' ⊆ supp l := fun p hp => hS (hA0 (Finset.mem_sdiff.1 hp).1)
  have hsub2 : A' \ A ⊆ supp l := fun p hp => hS (hA0' (Finset.mem_sdiff.1 hp).1)
  by_cases h1 : (A \ A').Nonempty
  · exact shift v l (A \ A') (A' \ A) hdisj hsub1 hsub2 h1 hbal
  · have h2 : (A' \ A).Nonempty := by
      by_contra h2
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h1 h2
      exact hne (Finset.Subset.antisymm h1 h2)
    exact shift v l (A' \ A) (A \ A') hdisj.symm hsub2 hsub1 h2 fun r => (hbal r).symm

/-- The pigeonhole argument of Eisenbrand and Shmonin, iterated: natural multiplicities can be
replaced by multiplicities with fewer than `t` nonzero entries, inside the old support, with the
same row sums. -/
theorem reduce (v : P → ι → ℕ) (K : ℕ) (hv : ∀ p r, v p r ≤ K) (t : ℕ)
    (ht : (t * K + 1) ^ Fintype.card ι < 2 ^ t) :
    ∀ (n : ℕ) (l : P → ℕ), (supp l).card ≤ n → ∃ l' : P → ℕ, supp l' ⊆ supp l ∧
      (supp l').card < t ∧ ∀ r, ∑ p, l' p * v p r = ∑ p, l p * v p r := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  intro n
  induction n with
  | zero =>
    intro l hl
    exact ⟨l, subset_rfl, by omega, fun r => rfl⟩
  | succ n ih =>
    intro l hl
    by_cases hlt : (supp l).card < t
    · exact ⟨l, subset_rfl, hlt, fun r => rfl⟩
    · obtain ⟨l₁, hs₁, hc₁, he₁⟩ := step v K hv t ht l (not_lt.1 hlt)
      obtain ⟨l₂, hs₂, hc₂, he₂⟩ := ih l₁ (by omega)
      exact ⟨l₂, hs₂.trans hs₁, hc₂, fun r => (he₂ r).trans (he₁ r)⟩

/-- **Support reduction.** Multiplicities in `ℕ ∪ {∞}` can be replaced by multiplicities with
fewer than `D + t` nonzero entries, inside the old support, with the same row sums. -/
theorem reduceE (v : P → ι → ℕ) (K : ℕ) (hv : ∀ p r, v p r ≤ K) (t : ℕ)
    (ht : (t * K + 1) ^ Fintype.card ι < 2 ^ t) (m : P → ℕ∞) :
    ∃ m' : P → ℕ∞, (∀ p, m' p ≠ 0 → m p ≠ 0) ∧
      (∀ r, ∑ p, m' p * (v p r : ℕ∞) = ∑ p, m p * (v p r : ℕ∞)) ∧
      (Finset.univ.filter fun p => m' p ≠ 0).card < Fintype.card ι + t := by
  classical
  obtain ⟨l', hs, hc, he⟩ := reduce v K hv t ht _ (fun p => (m p).toNat) le_rfl
  have hex : ∀ r, ∑ p, m p * (v p r : ℕ∞) = ⊤ → ∃ p, m p = ⊤ ∧ v p r ≠ 0 := by
    intro r hr
    rw [ENat.sum_eq_top] at hr
    obtain ⟨p, -, hp⟩ := hr
    by_cases hm : m p = ⊤
    · refine ⟨p, hm, fun h0 => ?_⟩
      rw [hm, h0, Nat.cast_zero, mul_zero] at hp
      exact ENat.zero_ne_top hp
    · exfalso
      obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hm
      rw [← ha, ← Nat.cast_mul] at hp
      exact ENat.natCast_ne_top _ hp
  let pick : ι → Option P := fun r =>
    if h : ∑ p, m p * (v p r : ℕ∞) = ⊤ then some (hex r h).choose else none
  let U : Finset P := Finset.univ.biUnion fun r => (pick r).toFinset
  have hU : ∀ p ∈ U, m p = ⊤ := by
    intro p hp
    obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.1 hp
    rw [Option.mem_toFinset] at hr
    simp only [pick] at hr
    split_ifs at hr with h
    · rw [Option.mem_def, Option.some_inj] at hr
      rw [← hr]
      exact (hex r h).choose_spec.1
    · cases hr
  have hU2 : ∀ r, ∑ p, m p * (v p r : ℕ∞) = ⊤ → ∃ p ∈ U, v p r ≠ 0 := by
    intro r h
    refine ⟨(hex r h).choose, Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, ?_⟩,
      (hex r h).choose_spec.2⟩
    rw [Option.mem_toFinset]
    simp only [pick]
    rw [dite_eq_left h]
    rfl
  have hUc : U.card ≤ Fintype.card ι := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ r, (pick r).toFinset.card ≤ ∑ _r : ι, 1 :=
          Finset.sum_le_sum fun r _ => by
            cases pick r with
            | none => simp
            | some p => simp
      _ = Fintype.card ι := by simp
  have hl0 : ∀ p, m p = ⊤ → l' p = 0 := by
    intro p hp
    by_contra h0
    have := mem_supp.1 (hs (mem_supp.2 h0))
    rw [hp] at this
    exact this rfl
  refine ⟨fun p => if p ∈ U then ⊤ else (l' p : ℕ∞), ?_, ?_, ?_⟩
  · intro p hp
    by_cases hpU : p ∈ U
    · rw [hU p hpU]
      exact ENat.top_ne_zero
    · have hp' : (l' p : ℕ∞) ≠ 0 := by simpa [hpU] using hp
      have h1 : l' p ≠ 0 := by exact_mod_cast hp'
      have h2 := mem_supp.1 (hs (mem_supp.2 h1))
      intro h3
      rw [h3] at h2
      exact h2 rfl
  · intro r
    show ∑ p, (if p ∈ U then ⊤ else (l' p : ℕ∞)) * (v p r : ℕ∞) = _
    by_cases hr : ∑ p, m p * (v p r : ℕ∞) = ⊤
    · rw [hr, ENat.sum_eq_top]
      obtain ⟨p, hpU, hv0⟩ := hU2 r hr
      refine ⟨p, Finset.mem_univ _, ?_⟩
      rw [ite_eq_left hpU]
      exact ENat.top_mul (by exact_mod_cast hv0)
    · have hfin : ∀ p, m p = ⊤ → v p r = 0 := by
        intro p hp
        by_contra h0
        apply hr
        rw [ENat.sum_eq_top]
        refine ⟨p, Finset.mem_univ _, ?_⟩
        rw [hp]
        exact ENat.top_mul (by exact_mod_cast h0)
      have e1 : ∑ p, (if p ∈ U then ⊤ else (l' p : ℕ∞)) * (v p r : ℕ∞) =
          ((∑ p, l' p * v p r : ℕ) : ℕ∞) := by
        push_cast
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hpU : p ∈ U
        · rw [ite_eq_left hpU, hfin p (hU p hpU), hl0 p (hU p hpU)]
          simp
        · rw [ite_eq_right hpU]
      have e2 : ∑ p, m p * (v p r : ℕ∞) = ((∑ p, (m p).toNat * v p r : ℕ) : ℕ∞) := by
        push_cast
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : m p = ⊤
        · rw [hfin p hp]
          simp
        · rw [ENat.natCast_toNat hp]
      rw [e1, e2, he r]
  · have hsub : (Finset.univ.filter fun p => (if p ∈ U then ⊤ else (l' p : ℕ∞)) ≠ 0) ⊆
        U ∪ supp l' := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_union]
      by_cases hpU : p ∈ U
      · exact Or.inl hpU
      · right
        rw [mem_supp]
        have h1 : (l' p : ℕ∞) ≠ 0 := by simpa [hpU] using hp.2
        exact_mod_cast h1
    calc _ ≤ (U ∪ supp l').card := Finset.card_le_card hsub
      _ ≤ U.card + (supp l').card := Finset.card_union_le _ _
      _ < Fintype.card ι + t := by omega

end Support

/-- The number of profiles kept by the pigeonhole argument for `D` rows with entries at most
`K`. -/
def esT (D K : ℕ) : ℕ := D * (4 * (D + K + 2)) + 1

theorem esT_spec (D K : ℕ) : (esT D K * K + 1) ^ D < 2 ^ esT D K := by
  have key : ∀ L, D ≤ L → K ≤ L → 1 ≤ L → (D * (4 * L) + 1) * K + 1 < 2 ^ (4 * L) := by
    intro L hD hK hL
    calc (D * (4 * L) + 1) * K + 1 ≤ (L * (4 * L) + 1) * L + 1 := by gcongr
      _ < (L + 1) ^ 4 := by
          have e : (L + 1) ^ 4 = (L * (4 * L) + 1) * L + 1 + (L ^ 4 + 6 * L ^ 2 + 3 * L) := by
            ring
          rw [e]
          exact Nat.lt_add_of_pos_right
            (lt_of_lt_of_le (by omega : 0 < 3 * L) (Nat.le_add_left _ _))
      _ ≤ (2 ^ L) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self 4
      _ = 2 ^ (4 * L) := by rw [← pow_mul, mul_comm]
  have h1 := key (D + K + 2) (by omega) (by omega) (by omega)
  unfold esT
  calc ((D * (4 * (D + K + 2)) + 1) * K + 1) ^ D ≤ (2 ^ (4 * (D + K + 2))) ^ D :=
        Nat.pow_le_pow_left h1.le D
    _ = 2 ^ (D * (4 * (D + K + 2))) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (D * (4 * (D + K + 2)) + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The manuscript's parameter `2 D log₂ (4 D K)`, with the logarithm rounded up, also satisfies
the hypothesis of `Support.reduceE` when `D, K ≥ 1`. -/
theorem logT_spec {D K : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K) :
    (2 * D * Nat.clog 2 (4 * D * K) * K + 1) ^ D < 2 ^ (2 * D * Nat.clog 2 (4 * D * K)) := by
  set L := Nat.clog 2 (4 * D * K)
  have hL : 4 * D * K ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) _
  have hLt : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have h3 : 4 * D * K * (L + 1) ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hL hLt
  have h4 : 1 ≤ D * K := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h5 : 2 * D * L * K + 1 < 4 * D * K * (L + 1) := by
    nlinarith [h4, Nat.zero_le (D * K * L)]
  have key : 2 * D * L * K + 1 < 2 ^ (2 * L) := by
    rw [two_mul L, pow_add]
    exact lt_of_lt_of_le h5 h3
  calc (2 * D * L * K + 1) ^ D < (2 ^ (2 * L)) ^ D := Nat.pow_lt_pow_left key (by omega)
    _ = 2 ^ (2 * D * L) := by
        rw [← pow_mul]
        congr 1
        ring

/-- **Support reduction with the manuscript's bound.** For `D ≥ 1` rows with entries at most
`K ≥ 1`, multiplicities in `ℕ ∪ {∞}` can be replaced by multiplicities with fewer than
`D + 2 D ⌈log₂ (4 D K)⌉` nonzero entries, inside the old support, with the same row sums. -/
theorem Support.reduceE_log {P ι : Type*} [Fintype P] [Fintype ι] (v : P → ι → ℕ) (K : ℕ)
    (hK : 1 ≤ K) (hι : 1 ≤ Fintype.card ι) (hv : ∀ p r, v p r ≤ K) (m : P → ℕ∞) :
    ∃ m' : P → ℕ∞, (∀ p, m' p ≠ 0 → m p ≠ 0) ∧
      (∀ r, ∑ p, m' p * (v p r : ℕ∞) = ∑ p, m p * (v p r : ℕ∞)) ∧
      (Finset.univ.filter fun p => m' p ≠ 0).card <
        Fintype.card ι + 2 * Fintype.card ι * Nat.clog 2 (4 * Fintype.card ι * K) :=
  Support.reduceE v K hv _ (logT_spec hι hK) m

/-! ### The magnitude reduction -/

namespace Gap

variable {P : Type*} [Fintype P]

/-- The levels `(K + 1) A^j`. -/
def lev (K A j : ℕ) : ℕ := (K + 1) * A ^ j

theorem lev_mono {K A : ℕ} (hA : 1 ≤ A) {j j' : ℕ} (h : j ≤ j') : lev K A j ≤ lev K A j' :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA h)

theorem lev_succ (K A j : ℕ) : lev K A (j + 1) = lev K A j * A := by
  unfold lev
  rw [pow_succ, mul_assoc]

theorem K_lt_lev (K : ℕ) {A : ℕ} (hA : 1 ≤ A) (j : ℕ) : K < lev K A j := by
  unfold lev
  exact lt_of_lt_of_le (Nat.lt_succ_self K) (Nat.le_mul_of_pos_right _ (pow_pos hA j))

theorem one_le_lev (K : ℕ) {A : ℕ} (hA : 1 ≤ A) (j : ℕ) : 1 ≤ lev K A j :=
  lt_of_le_of_lt (Nat.zero_le K) (K_lt_lev K hA j)

/-- Among `s + 1` consecutive intervals of levels, one contains no multiplicity. -/
theorem exists_gap (m : P → ℕ∞) (S : Finset P) (hS : ∀ p, m p ≠ 0 → p ∈ S) {s : ℕ}
    (hs : S.card ≤ s) (K : ℕ) {A : ℕ} (hA : 1 ≤ A) :
    ∃ j ≤ s, ∀ p, ¬ (((lev K A j : ℕ) : ℕ∞) ≤ m p ∧ m p < ((lev K A (j + 1) : ℕ) : ℕ∞)) := by
  classical
  by_contra hcon
  push_neg at hcon
  have : Nonempty P := ⟨(hcon 0 (Nat.zero_le _)).choose⟩
  choose! f hf using hcon
  have hmaps : Set.MapsTo f (Finset.range (s + 1) : Set ℕ) (S : Set P) := by
    intro j hj
    have hj' : j ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    apply hS
    intro h0
    have h1 := (hf j hj').1
    rw [h0] at h1
    have h2 : ((1 : ℕ) : ℕ∞) ≤ ((lev K A j : ℕ) : ℕ∞) := by exact_mod_cast one_le_lev K hA j
    have h3 := h2.trans h1
    norm_num at h3
  have hinj : Set.InjOn f (Finset.range (s + 1) : Set ℕ) := by
    intro j hj j' hj' hjj
    have hj1 : j ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hj1' : j' ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 := (hf j hj1).2
      have h2 := (hf j' hj1').1
      rw [hjj] at h1
      have h3 : ((lev K A (j + 1) : ℕ) : ℕ∞) ≤ ((lev K A j' : ℕ) : ℕ∞) := by
        exact_mod_cast lev_mono hA (by omega)
      exact absurd (h3.trans h2) (not_le.2 h1)
    · have h1 := (hf j' hj1').2
      have h2 := (hf j hj1).1
      rw [← hjj] at h1
      have h3 : ((lev K A (j' + 1) : ℕ) : ℕ∞) ≤ ((lev K A j : ℕ) : ℕ∞) := by
        exact_mod_cast lev_mono hA (by omega)
      exact absurd (h3.trans h2) (not_le.2 h1)
  have := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at this
  omega

/-- After the multiplicities above a gap are replaced by `∞`, every row is capped at the top of
the gap. -/
theorem row_cap (m : P → ℕ∞) (S : Finset P) (hS : ∀ p, m p ≠ 0 → p ∈ S) {s : ℕ}
    (hs : S.card ≤ s) {K A d0 : ℕ} (hA : (d0 + s) * K + 1 ≤ A) {j : ℕ}
    (hj : ∀ p, ¬ (((lev K A j : ℕ) : ℕ∞) ≤ m p ∧ m p < ((lev K A (j + 1) : ℕ) : ℕ∞)))
    (f : P → ℕ) (hf : ∀ p, f p ≤ K) (b : ℕ) (hb : b ≤ d0 * K) :
    (b : ℕ∞) + ∑ p, cap (lev K A (j + 1) : ℕ) (m p) * (f p : ℕ∞) =
      cap (lev K A (j + 1) : ℕ) ((b : ℕ∞) + ∑ p, m p * (f p : ℕ∞)) := by
  classical
  have hA1 : 1 ≤ A := le_trans (Nat.le_add_left 1 _) hA
  by_cases hR : (b : ℕ∞) + ∑ p, m p * (f p : ℕ∞) < ((lev K A (j + 1) : ℕ) : ℕ∞)
  · rw [cap_of_lt hR]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hfp : f p = 0
    · simp [hfp]
    · have hmp : m p < ((lev K A (j + 1) : ℕ) : ℕ∞) := by
        calc m p ≤ m p * (f p : ℕ∞) :=
              le_mul_of_one_le_right' (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hfp)
          _ ≤ ∑ q, m q * (f q : ℕ∞) :=
              Finset.single_le_sum (f := fun q => m q * (f q : ℕ∞)) (fun _ _ => zero_le)
                (Finset.mem_univ p)
          _ ≤ (b : ℕ∞) + ∑ q, m q * (f q : ℕ∞) := le_add_self
          _ < _ := hR
      rw [cap_of_lt hmp]
  · rw [cap_of_le (not_lt.1 hR)]
    have hex : ∃ p, f p ≠ 0 ∧ ((lev K A (j + 1) : ℕ) : ℕ∞) ≤ m p := by
      by_contra hno
      push_neg at hno
      apply hR
      have hterm : ∀ p, m p * (f p : ℕ∞) ≤
          if p ∈ S then ((lev K A j * K : ℕ) : ℕ∞) else 0 := by
        intro p
        by_cases hpS : p ∈ S
        · rw [ite_eq_left hpS]
          by_cases hfp : f p = 0
          · simp [hfp]
          · have h1 := hno p hfp
            have h2 : m p < ((lev K A j : ℕ) : ℕ∞) := by
              by_contra h3
              exact hj p ⟨not_lt.1 h3, h1⟩
            push_cast
            exact mul_le_mul' h2.le (by exact_mod_cast hf p)
        · have : m p = 0 := by
            by_contra h0
            exact hpS (hS p h0)
          simp [this, hpS]
      have hl := one_le_lev K hA1 j
      have hnat : b + S.card * (lev K A j * K) < lev K A (j + 1) := by
        calc b + S.card * (lev K A j * K) ≤ d0 * K + s * (lev K A j * K) :=
              Nat.add_le_add hb (Nat.mul_le_mul_right _ hs)
          _ ≤ lev K A j * (d0 * K) + s * (lev K A j * K) :=
              Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hl) _
          _ < lev K A j * (d0 * K) + s * (lev K A j * K) + lev K A j :=
              Nat.lt_add_of_pos_right hl
          _ = lev K A j * ((d0 + s) * K + 1) := by ring
          _ ≤ lev K A j * A := Nat.mul_le_mul_left _ hA
          _ = lev K A (j + 1) := (lev_succ K A j).symm
      calc (b : ℕ∞) + ∑ p, m p * (f p : ℕ∞)
          ≤ (b : ℕ∞) + ∑ p, (if p ∈ S then ((lev K A j * K : ℕ) : ℕ∞) else 0) :=
            add_le_add_right (Finset.sum_le_sum fun p _ => hterm p) _
        _ = ((b + S.card * (lev K A j * K) : ℕ) : ℕ∞) := by
            rw [Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul]
            push_cast
            ring
        _ < _ := by exact_mod_cast hnat
    obtain ⟨p, hfp, hmp⟩ := hex
    have : ∑ q, cap (lev K A (j + 1) : ℕ) (m q) * (f q : ℕ∞) = ⊤ := by
      rw [ENat.sum_eq_top]
      refine ⟨p, Finset.mem_univ p, ?_⟩
      rw [cap_of_le hmp]
      exact ENat.top_mul (by exact_mod_cast hfp)
    rw [this]
    exact add_top _

end Gap

/-! ### Rows of a certificate -/

variable {σ : Sig} {φ : GFml σ}

/-- The rows: the population of a part, the number of elements of a part choosing a sign in a
cell (case 2), and the total of the red values at a position of a cell (case 4). -/
abbrev Row (φ : GFml σ) :=
  Part φ ⊕ (Cell φ × Bool × Part φ) ⊕ (Σ c : Cell φ, Fin (σ.nargs c.1.1 + 2))

open Classical in
/-- The entry of a profile in a row. -/
noncomputable def rowF : Row φ → Profile φ → ℕ
  | .inl X, p => if p.part = X then 1 else 0
  | .inr (.inl (c, s, X)), p => if p.part = X ∧ p.bit c = s then 1 else 0
  | .inr (.inr ⟨c, i⟩), p => if p.part = c.2 i then (p.ev c i : ℕ) else 0

theorem rowF_le (r : Row φ) (p : Profile φ) : rowF r p ≤ cutK φ := by
  rcases r with X | ⟨c, s, X⟩ | ⟨c, i⟩
  · simp only [rowF]
    split_ifs
    · exact one_le_cutK φ
    · exact Nat.zero_le _
  · simp only [rowF]
    split_ifs
    · exact one_le_cutK φ
    · exact Nat.zero_le _
  · simp only [rowF]
    split_ifs
    · exact Nat.lt_succ_iff.1 (p.ev c i).2
    · exact Nat.zero_le _

theorem pop_eq_row (C : Cert φ) (X : Part φ) : C.pop X = C.esum (rowF (.inl X)) := by
  unfold Cert.pop
  congr 1

theorem popSign_eq_row (C : Cert φ) (c : Cell φ) (s : Bool) (X : Part φ) :
    C.popSign c s X = C.esum (rowF (.inr (.inl (c, s, X)))) := by
  unfold Cert.popSign
  congr 1

theorem massSum_eq_row (C : Cert φ) (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) :
    C.massSum c i = C.esum (rowF (.inr (.inr ⟨c, i⟩))) := by
  unfold Cert.massSum
  congr 1

theorem esum_split (C : Cert φ) (f : Profile φ → ℕ) :
    C.esum f = ((∑ d, f (C.dprof d) : ℕ) : ℕ∞) + ∑ p, C.mult p * (f p : ℕ∞) := by
  unfold Cert.esum
  rw [Fintype.sum_sum_type]
  simp only [Cert.wt, Cert.prof, one_mul, Nat.cast_sum]

/-- The certificate with other multiplicities and red totals. -/
def Cert.withMult (C : Cert φ) (m : Profile φ → ℕ∞) (Q : Cell φ → ℕ∞) : Cert φ :=
  { C with mult := m, MQ := Q }

theorem prof_withMult (C : Cert φ) (m : Profile φ → ℕ∞) (Q : Cell φ → ℕ∞) (e : C.Elt) :
    (C.withMult m Q).prof e = C.prof e := by
  cases e <;> rfl

theorem lcount_withMult (C : Cert φ) (m : Profile φ → ℕ∞) (Q : Cell φ → ℕ∞) (c : Cell φ)
    (i : Fin (σ.nargs c.1.1 + 2)) (e : C.Elt) :
    (C.withMult m Q).lcount c i e = C.lcount c i e := by
  cases e <;> rfl

/-- Credits under capped rows. -/
theorem credit_cap {C : Cert φ} (m : Profile φ → ℕ∞) (Q : Cell φ → ℕ∞) (T : ℕ∞)
    (hps : ∀ c s X, (C.withMult m Q).popSign c s X = cap T (C.popSign c s X))
    (c : Cell φ) (i : Fin (σ.nargs c.1.1 + 2)) (s : Bool) (e : C.Elt) :
    C.credit c i s e ≤ (C.withMult m Q).credit c i s e ∧
      (C.credit c i s e < T → (C.withMult m Q).credit c i s e = C.credit c i s e) := by
  classical
  by_cases hr : C.realized c.2
  swap
  · rw [Cert.credit_unreal hr i s e, Cert.credit_unreal (C := C.withMult m Q) hr i s e]
    exact ⟨le_rfl, fun _ => rfl⟩
  by_cases h0 : (C.largePos c.2).card = 0
  · rw [Cert.credit_zero hr h0 i s e, Cert.credit_zero (C := C.withMult m Q) hr h0 i s e]
    exact ⟨le_rfl, fun _ => rfl⟩
  by_cases h1 : (C.largePos c.2).card = 1
  · by_cases hi : i ∈ C.largePos c.2
    · rw [Cert.credit_one_large hr h1 hi s e,
        Cert.credit_one_large (C := C.withMult m Q) hr h1 hi s e, prof_withMult C m Q e]
      exact ⟨le_rfl, fun _ => rfl⟩
    · rw [Cert.credit_one_single hr h1 hi s e,
        Cert.credit_one_single (C := C.withMult m Q) hr h1 hi s e]
      simp only [hps]
      constructor
      · exact Finset.sum_le_sum fun j _ => le_cap _ _
      · intro hlt
        refine Finset.sum_congr rfl fun j hj => cap_of_lt ?_
        exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => C.popSign c s (c.2 j))
          (fun _ _ => zero_le) hj) hlt
  have h2 : 2 ≤ (C.largePos c.2).card := by omega
  by_cases hs : s = redSign c ∧ bndSome c s
  · by_cases hsm : C.small c = true
    · rw [Cert.credit_red_small hr h2 hs hsm i e,
        Cert.credit_red_small (C := C.withMult m Q) hr h2 hs hsm i e, lcount_withMult C m Q c i e]
      exact ⟨le_rfl, fun _ => rfl⟩
    · have hsm' : C.small c = false := by simpa using hsm
      rw [Cert.credit_red_large hr h2 hs hsm' i e,
        Cert.credit_red_large (C := C.withMult m Q) hr h2 hs hsm' i e, prof_withMult C m Q e]
      exact ⟨le_rfl, fun _ => rfl⟩
  · rw [Cert.credit_blue hr h2 hs i e, Cert.credit_blue (C := C.withMult m Q) hr h2 hs i e]
    exact ⟨le_rfl, fun _ => rfl⟩

/-- **Transfer of validity.** Validity survives new multiplicities inside the old support that
cap every row at `T > K`, with the red totals capped at `T`. -/
theorem valid_cap {C : Cert φ} (hV : C.Valid) (m : Profile φ → ℕ∞) (T : ℕ∞)
    (hT : (cutK φ : ℕ∞) < T) (hsupp : ∀ p, m p ≠ 0 → C.mult p ≠ 0)
    (hrow : ∀ r : Row φ, (C.withMult m fun c => cap T (C.MQ c)).esum (rowF r) =
      cap T (C.esum (rowF r))) :
    (C.withMult m fun c => cap T (C.MQ c)).Valid := by
  set C' := C.withMult m fun c => cap T (C.MQ c) with hC'
  have hpop : ∀ X, C'.pop X = cap T (C.pop X) := fun X => by
    rw [pop_eq_row, pop_eq_row]
    exact hrow (.inl X)
  have hps : ∀ c s X, C'.popSign c s X = cap T (C.popSign c s X) := fun c s X => by
    rw [popSign_eq_row, popSign_eq_row]
    exact hrow (.inr (.inl (c, s, X)))
  have hms : ∀ c i, C'.massSum c i = cap T (C.massSum c i) := fun c i => by
    rw [massSum_eq_row, massSum_eq_row]
    exact hrow (.inr (.inr ⟨c, i⟩))
  have hcr := credit_cap (C := C) m (fun c => cap T (C.MQ c)) T hps
  exact {
    cons := hV.cons
    root := hV.root
    none_d := hV.none_d
    one_d := hV.one_d
    supp := fun p hp => hV.supp p (hsupp p hp)
    many := fun X hX => (hV.many X hX).trans_le (by rw [hpop]; exact le_cap _ _)
    polar := hV.polar
    lst_card := hV.lst_card
    lst_part := hV.lst_part
    mass := fun c hr h2 hred hsm => by
      obtain ⟨hB, hi⟩ := hV.mass c hr h2 hred hsm
      refine ⟨hB.trans_le (le_cap _ _), fun i => ⟨?_, fun hb => ?_⟩⟩
      · rw [hms]
        exact cap_mono _ (hi i).1
      · rw [hms]
        exact congrArg (cap T) ((hi i).2 hb)
    truth := fun e he h R ws args hm => by
      have he' : C.Live e := by
        cases e with
        | inl d => trivial
        | inr p => exact hsupp p he
      obtain ⟨h1, h2⟩ := hV.truth e he' h R ws args hm
      have hpe := prof_withMult C m (fun c => cap T (C.MQ c)) e
      have hle : C.csum e h R ws args hm ≤ C'.csum e h R ws args hm := by
        unfold Cert.csum
        rw [hpe]
        exact Finset.sum_le_sum fun Q _ => (hcr _ _ _ e).1
      have heq : C.csum e h R ws args hm < T →
          C'.csum e h R ws args hm = C.csum e h R ws args hm := by
        intro hlt
        unfold Cert.csum at hlt ⊢
        rw [hpe]
        refine Finset.sum_congr rfl fun Q hQ => (hcr _ _ _ e).2 ?_
        exact lt_of_le_of_lt (Finset.single_le_sum
          (f := fun Q => C.credit ⟨⟨R, h, ws, args, hm⟩, Q⟩ ((wperm (σ.nargs R) ws).symm 0)
            (!wneg ws) e) (fun _ _ => zero_le) hQ) hlt
      rw [hpe]
      refine ⟨fun hh => (h1 hh).trans hle, fun hh => ?_⟩
      have hlt := h2 hh
      have hK : (h : ℕ∞) ≤ cutK φ := by exact_mod_cast thr_le_cutK hm
      rw [heq (hlt.trans_le (hK.trans hT.le))]
      exact hlt }

/-- **Support step.** A valid certificate can be replaced by one with the same distinguished
elements and fewer than `D + esT D K` profiles of positive multiplicity, `D` the number of rows. -/
theorem reduce_support {C : Cert φ} (hV : C.Valid) :
    ∃ C' : Cert φ, C'.Valid ∧ C'.dn = C.dn ∧
      (Finset.univ.filter fun p => C'.mult p ≠ 0).card <
        Fintype.card (Row φ) + esT (Fintype.card (Row φ)) (cutK φ) := by
  classical
  obtain ⟨m, hm1, hm2, hm3⟩ := Support.reduceE (fun p r => rowF r p) (cutK φ)
    (fun p r => rowF_le r p) (esT (Fintype.card (Row φ)) (cutK φ)) (esT_spec _ _) C.mult
  refine ⟨C.withMult m (fun c => cap ⊤ (C.MQ c)), ?_, rfl, hm3⟩
  refine valid_cap hV m ⊤ (ENat.natCast_lt_top _) hm1 fun r => ?_
  rw [cap_top, esum_split, esum_split]
  congr 1
  exact hm2 r

/-- **Magnitude step.** A valid certificate with at most `s` profiles of positive multiplicity can
be replaced by one with the same distinguished elements and support whose multiplicities and red
totals are infinite or below `lev K A (s + 1)`, for every `A ≥ (dn + s) K + 1`. -/
theorem reduce_gap {C : Cert φ} (hV : C.Valid) {s A : ℕ}
    (hs : (Finset.univ.filter fun p => C.mult p ≠ 0).card ≤ s)
    (hA : (C.dn + s) * cutK φ + 1 ≤ A) :
    ∃ C' : Cert φ, C'.Valid ∧ C'.dn = C.dn ∧
      (Finset.univ.filter fun p => C'.mult p ≠ 0).card ≤ s ∧
      (∀ p, C'.mult p = ⊤ ∨ C'.mult p < Gap.lev (cutK φ) A (s + 1)) ∧
      (∀ c, C'.MQ c = ⊤ ∨ C'.MQ c < Gap.lev (cutK φ) A (s + 1)) := by
  classical
  have hS : ∀ p, C.mult p ≠ 0 → p ∈ Finset.univ.filter fun p => C.mult p ≠ 0 :=
    fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩
  have hA1 : 1 ≤ A := le_trans (Nat.le_add_left 1 _) hA
  obtain ⟨j, hjs, hj⟩ := Gap.exists_gap C.mult _ hS hs (cutK φ) hA1
  have hKT : (cutK φ : ℕ∞) < ((Gap.lev (cutK φ) A (j + 1) : ℕ) : ℕ∞) := by
    exact_mod_cast Gap.K_lt_lev (cutK φ) hA1 (j + 1)
  have hT0 : (0 : ℕ∞) < ((Gap.lev (cutK φ) A (j + 1) : ℕ) : ℕ∞) := lt_of_le_of_lt zero_le hKT
  have hlev : ((Gap.lev (cutK φ) A (j + 1) : ℕ) : ℕ∞) ≤ Gap.lev (cutK φ) A (s + 1) := by
    exact_mod_cast Gap.lev_mono hA1 (by omega)
  have hsupp : ∀ p, cap (Gap.lev (cutK φ) A (j + 1) : ℕ) (C.mult p) ≠ 0 → C.mult p ≠ 0 := by
    intro p hp h0
    apply hp
    rw [h0]
    exact cap_zero hT0
  refine ⟨C.withMult (fun p => cap (Gap.lev (cutK φ) A (j + 1) : ℕ) (C.mult p))
    (fun c => cap (Gap.lev (cutK φ) A (j + 1) : ℕ) (C.MQ c)), ?_, rfl, ?_, ?_, ?_⟩
  · refine valid_cap hV _ _ hKT hsupp fun r => ?_
    rw [esum_split, esum_split]
    refine Gap.row_cap C.mult _ hS hs hA hj (rowF r) (fun p => rowF_le r p) _ ?_
    calc ∑ d, rowF r (C.dprof d) ≤ ∑ _d : Fin C.dn, cutK φ :=
          Finset.sum_le_sum fun d _ => rowF_le r _
      _ = C.dn * cutK φ := by simp
  · refine le_trans (Finset.card_le_card fun p hp => ?_) hs
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hsupp p hp.2⟩
  · intro p
    show cap _ (C.mult p) = ⊤ ∨ cap _ (C.mult p) < _
    by_cases h : C.mult p < ((Gap.lev (cutK φ) A (j + 1) : ℕ) : ℕ∞)
    · right
      rw [cap_of_lt h]
      exact h.trans_le hlev
    · left
      exact cap_of_le (not_lt.1 h)
  · intro c
    show cap _ (C.MQ c) = ⊤ ∨ cap _ (C.MQ c) < _
    by_cases h : C.MQ c < ((Gap.lev (cutK φ) A (j + 1) : ℕ) : ℕ∞)
    · right
      rw [cap_of_lt h]
      exact h.trans_le hlev
    · left
      exact cap_of_le (not_lt.1 h)

/-- The bound on the number of profiles of positive multiplicity. -/
noncomputable def suppB (φ : GFml σ) : ℕ :=
  Fintype.card (Row φ) + esT (Fintype.card (Row φ)) (cutK φ)

/-- **Small certificates.** A valid certificate can be replaced by a valid certificate with the
same distinguished elements, at most `suppB φ` profiles of positive multiplicity, and
multiplicities and red totals that are infinite or below `lev K A (suppB φ + 1)`, for every
`A ≥ (dn + suppB φ) K + 1`. -/
theorem reduce {C : Cert φ} (hV : C.Valid) {A : ℕ} (hA : (C.dn + suppB φ) * cutK φ + 1 ≤ A) :
    ∃ C' : Cert φ, C'.Valid ∧ C'.dn = C.dn ∧
      (Finset.univ.filter fun p => C'.mult p ≠ 0).card ≤ suppB φ ∧
      (∀ p, C'.mult p = ⊤ ∨ C'.mult p < Gap.lev (cutK φ) A (suppB φ + 1)) ∧
      (∀ c, C'.MQ c = ⊤ ∨ C'.MQ c < Gap.lev (cutK φ) A (suppB φ + 1)) := by
  obtain ⟨C₁, hV₁, hdn₁, hs₁⟩ := reduce_support hV
  obtain ⟨C₂, hV₂, hdn₂, hs₂, hm₂, hq₂⟩ :=
    reduce_gap hV₁ (s := suppB φ) (A := A) hs₁.le (by rw [hdn₁]; exact hA)
  exact ⟨C₂, hV₂, hdn₂.trans hdn₁, hs₂, hm₂, hq₂⟩

end CountUp

end PBML

end OpenProblems
