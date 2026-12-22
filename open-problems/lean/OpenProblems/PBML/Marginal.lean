import OpenProblems.PBML.Polar
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Lemma `mod:lem:marginal`: realizing prescribed red degrees in a product

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), Section "Tuple counting", Lemma
`mod:lem:marginal`.

A product `Q = X₀ × ⋯ × X_{r-1}` of non-empty countable sets is given, each a singleton or of size
greater than `H = 32 (K + 1)²`, with at least two positions of size greater than `H`. At the
positions of a non-empty set `F` exact red degrees `e i v ∈ {0, …, K}` are prescribed, at the other
positions lower bounds. If `M ∈ ℕ ∪ {∞}` exceeds `B = 8 (K + 1)²`, the prescribed degrees at each
position of `F` sum to `M` and those at every other position sum to at most `M`, then some set of
`M` tuples (the red tuples) has exactly the prescribed degrees on `F`, at least the prescribed
degrees elsewhere, and leaves at least `K` tuples (blue) through every vertex at every position.

The sum `∑ᵥ e i v` is the number of *stubs* `(v, k)` with `k < e i v` (`mass`, in `ℕ∞`).

The proof follows the manuscript: a simple bipartite graph between a position `i₀ ∈ F` and a
second large position `j₀` carries the red tuples, and the remaining coordinates are assigned
along the edges. The bipartite graph is built differently from the manuscript, which appeals to
the Gale–Ryser theorem and to a greedy matching. Here the stubs of both sides are enumerated block
by block (`exists_stub_enum`), and the `n`-th left stub is matched with the `σ n`-th right stub for
an explicit permutation `σ` that moves stubs of one left vertex far apart: the transposition of a
grid with `K` rows (`gridσ`, `M` finite) or a rotation of `K × K` blocks (`blockσ`, `M` infinite).
When `M` is infinite and `X_{j₀}` is finite, the right vertices are used cyclically, as in the
manuscript.
-/

namespace OpenProblems

namespace PBML

namespace Count

/-- The manuscript's cutoff `B = 8 (K + 1)²`. -/
def B (K : ℕ) : ℕ := 8 * (K + 1) ^ 2

/-! ### Stubs, prefix sums and blocks -/

section Stubs

variable {α : Type*}

/-- The stubs of a degree function `d`: the pairs `(v, k)` with `k < d v`. -/
def stubs (d : α → ℕ) : Set (α × ℕ) := {p | p.2 < d p.1}

/-- The total `∑ᵥ d v ∈ ℕ ∪ {∞}`: the number of stubs. -/
noncomputable def mass (d : α → ℕ) : ℕ∞ := (stubs d).encard

theorem encard_Iio (n : ℕ) : (Set.Iio n).encard = n := by
  rw [← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

end Stubs

/-- Prefix sums `psum c j = c 0 + ⋯ + c (j - 1)`. -/
def psum (c : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, c i

theorem psum_zero (c : ℕ → ℕ) : psum c 0 = 0 := by simp [psum]

theorem psum_succ (c : ℕ → ℕ) (j : ℕ) : psum c (j + 1) = psum c j + c j :=
  Finset.sum_range_succ c j

theorem psum_mono (c : ℕ → ℕ) {j j' : ℕ} (h : j ≤ j') : psum c j ≤ psum c j' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem le_psum (c : ℕ → ℕ) (hc : ∀ j, 1 ≤ c j) (j : ℕ) : j ≤ psum c j := by
  induction j with
  | zero => simp [psum]
  | succ j ih => rw [psum_succ]; have := hc j; omega

open Classical in
/-- The block of `n`: the least `j` with `n < psum c (j + 1)`. -/
noncomputable def blk (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : ∃ j, n < psum c (j + 1) then Nat.find h else 0

theorem blk_spec (c : ℕ → ℕ) {n : ℕ} (h : ∃ j, n < psum c (j + 1)) :
    psum c (blk c n) ≤ n ∧ n < psum c (blk c n + 1) := by
  classical
  have hb : blk c n = Nat.find h := by
    unfold blk
    rw [dite_eq_left h]
  rw [hb]
  refine ⟨?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0, psum_zero]; exact Nat.zero_le _
  · have hmin := Nat.find_min h (Nat.sub_lt h0 one_pos)
    rw [Nat.sub_add_cancel (show 1 ≤ Nat.find h from h0)] at hmin
    omega

theorem blk_eq (c : ℕ → ℕ) {n j : ℕ} (h1 : psum c j ≤ n) (h2 : n < psum c (j + 1)) :
    blk c n = j := by
  obtain ⟨s1, s2⟩ := blk_spec c ⟨j, h2⟩
  rcases lt_trichotomy (blk c n) j with hlt | heq | hgt
  · have := psum_mono c (show blk c n + 1 ≤ j by omega); omega
  · exact heq
  · have := psum_mono c (show j + 1 ≤ blk c n by omega); omega

section Enum

variable {α : Type*}

/-- The `n`-th stub when the blocks `c 0, c 1, …` of stubs belong to `x 0, x 1, …`. -/
noncomputable def stubAt (x : ℕ → α) (c : ℕ → ℕ) (n : ℕ) : α × ℕ :=
  (x (blk c n), n - psum c (blk c n))

/-- Enumerating the stubs block by block is a bijection. -/
theorem bijOn_stubAt (d : α → ℕ) (x : ℕ → α) (c : ℕ → ℕ) (S : Set ℕ)
    (hS : ∀ j ∈ S, ∀ j' ≤ j, j' ∈ S) (hx : Set.InjOn x S) (hc : ∀ j ∈ S, c j = d (x j))
    (hV : ∀ v, 0 < d v → ∃ j ∈ S, x j = v) :
    Set.BijOn (stubAt x c) {n | ∃ j ∈ S, n < psum c (j + 1)} (stubs d) := by
  have key : ∀ n, (∃ j ∈ S, n < psum c (j + 1)) → blk c n ∈ S ∧ psum c (blk c n) ≤ n ∧
      n < psum c (blk c n + 1) := by
    rintro n ⟨j, hj, hn⟩
    obtain ⟨s1, s2⟩ := blk_spec c ⟨j, hn⟩
    refine ⟨hS j hj _ ?_, s1, s2⟩
    by_contra hlt
    have := psum_mono c (show j + 1 ≤ blk c n by omega)
    omega
  refine ⟨fun n hn => ?_, fun n hn n' hn' h => ?_, fun p hp => ?_⟩
  · obtain ⟨hb, s1, s2⟩ := key n hn
    show n - psum c (blk c n) < d (x (blk c n))
    rw [← hc _ hb]
    rw [psum_succ] at s2
    omega
  · obtain ⟨hb, s1, s2⟩ := key n hn
    obtain ⟨hb', s1', s2'⟩ := key n' hn'
    simp only [stubAt, Prod.mk.injEq] at h
    have he : blk c n = blk c n' := hx hb hb' h.1
    rw [he] at h s1
    omega
  · obtain ⟨v, k⟩ := p
    have hk : k < d v := hp
    obtain ⟨j, hj, rfl⟩ := hV v (by omega)
    have hcj := hc j hj
    have h1 : psum c j ≤ psum c j + k := Nat.le_add_right _ _
    have h2 : psum c j + k < psum c (j + 1) := by rw [psum_succ]; omega
    refine ⟨psum c j + k, ⟨j, hj, h2⟩, ?_⟩
    simp only [stubAt, blk_eq c h1 h2, Nat.add_sub_cancel_left]

/-- Stubs of one vertex are consecutive. -/
theorem stubAt_close (x : ℕ → α) (c : ℕ → ℕ) (S : Set ℕ) (hx : Set.InjOn x S)
    (hS : ∀ j ∈ S, ∀ j' ≤ j, j' ∈ S) {D : ℕ} (hD : ∀ j ∈ S, c j ≤ D) {n n' : ℕ}
    (hn : ∃ j ∈ S, n < psum c (j + 1)) (hn' : ∃ j ∈ S, n' < psum c (j + 1))
    (h : (stubAt x c n).1 = (stubAt x c n').1) (_hlt : n < n') : n' < n + D := by
  have key : ∀ n, (∃ j ∈ S, n < psum c (j + 1)) → blk c n ∈ S ∧ psum c (blk c n) ≤ n ∧
      n < psum c (blk c n + 1) := by
    rintro n ⟨j, hj, hn⟩
    obtain ⟨s1, s2⟩ := blk_spec c ⟨j, hn⟩
    refine ⟨hS j hj _ ?_, s1, s2⟩
    by_contra hlt
    have := psum_mono c (show j + 1 ≤ blk c n by omega)
    omega
  obtain ⟨hb, s1, s2⟩ := key n hn
  obtain ⟨hb', s1', s2'⟩ := key n' hn'
  have he : blk c n = blk c n' := hx hb hb' h
  rw [← he, psum_succ] at s2'
  have := hD _ hb
  omega

/-- The fibre of a vertex under a bijective stub enumeration has `d v` elements. -/
theorem encard_fiber {d : α → ℕ} {g : ℕ → α × ℕ} {E : Set ℕ} (hg : Set.BijOn g E (stubs d))
    (v : α) : {n | n ∈ E ∧ (g n).1 = v}.encard = d v := by
  have h1 : g '' {n | n ∈ E ∧ (g n).1 = v} = (fun k => (v, k)) '' Set.Iio (d v) := by
    ext ⟨w, k⟩
    constructor
    · rintro ⟨n, ⟨hn, hv⟩, hgn⟩
      have hs : g n ∈ stubs d := hg.mapsTo hn
      rw [hgn] at hs hv
      simp only at hv
      subst hv
      exact ⟨k, hs, rfl⟩
    · rintro ⟨k', hk', hkk⟩
      obtain ⟨n, hn, hgn⟩ := hg.surjOn (show (v, k') ∈ stubs d from hk')
      exact ⟨n, ⟨hn, by rw [hgn]⟩, hgn.trans hkk⟩
  have hinj : Set.InjOn g {n | n ∈ E ∧ (g n).1 = v} := hg.injOn.mono fun n hn => hn.1
  have hinj' : Set.InjOn (fun k : ℕ => (v, k)) (Set.Iio (d v)) := by
    intro k _ k' _ h
    simpa using h
  rw [← hinj.encard_image, h1, hinj'.encard_image, encard_Iio]

/-- **Block enumeration of stubs**: the stubs of a bounded degree function on a countable type
can be listed as `0, 1, …` (fewer than `mass d`) so that the stubs of each vertex are
consecutive. -/
theorem exists_stub_enum [Countable α] [Nonempty α] (d : α → ℕ) {D : ℕ} (hd : ∀ v, d v ≤ D) :
    ∃ g : ℕ → α × ℕ, Set.BijOn g {n : ℕ | (n : ℕ∞) < mass d} (stubs d) ∧
      ∀ n n' : ℕ, (n : ℕ∞) < mass d → (n' : ℕ∞) < mass d → (g n).1 = (g n').1 → n < n' →
        n' < n + D := by
  classical
  set V : Set α := {v | 0 < d v} with hVdef
  by_cases hV : V.Finite
  · have := hV.fintype
    set s := Fintype.card V
    let e : Fin s ≃ V := (Fintype.equivFin V).symm
    let x : ℕ → α := fun j => if h : j < s then (e ⟨j, h⟩).1 else Classical.arbitrary α
    let c : ℕ → ℕ := fun j => if j < s then d (x j) else 0
    let S : Set ℕ := {j | j < s}
    have hS : ∀ j ∈ S, ∀ j' ≤ j, j' ∈ S := fun j hj j' hj' => lt_of_le_of_lt hj' hj
    have hx : Set.InjOn x S := by
      intro j hj j' hj' h
      simp only [x, dite_eq_left (show j < s from hj), dite_eq_left (show j' < s from hj')] at h
      have := e.injective (Subtype.ext h)
      simpa using this
    have hc : ∀ j ∈ S, c j = d (x j) := fun j hj => ite_eq_left (show j < s from hj)
    have hVx : ∀ v, 0 < d v → ∃ j ∈ S, x j = v := by
      intro v hv
      obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      refine ⟨i.val, i.isLt, ?_⟩
      simp only [x, dite_eq_left i.isLt, Fin.eta, hi]
    have hbij := bijOn_stubAt d x c S hS hx hc hVx
    have hE : {n | ∃ j ∈ S, n < psum c (j + 1)} = Set.Iio (psum c s) := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_Iio, S]
      constructor
      · rintro ⟨j, hj, hn⟩
        exact lt_of_lt_of_le hn (psum_mono c hj)
      · intro hn
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · rw [h0, psum_zero] at hn; omega
        · exact ⟨s - 1, by omega, by rwa [Nat.sub_add_cancel h0]⟩
    have hmass : mass d = psum c s := by
      rw [mass, ← hbij.image_eq, (hbij.injOn).encard_image, hE, encard_Iio]
    refine ⟨stubAt x c, ?_, ?_⟩
    · have hset : {n : ℕ | (n : ℕ∞) < mass d} = {n | ∃ j ∈ S, n < psum c (j + 1)} := by
        rw [hE, hmass]
        ext n
        simp
      rw [hset]
      exact hbij
    · intro n n' hn hn' h hlt
      have hset : ∀ n : ℕ, (n : ℕ∞) < mass d → ∃ j ∈ S, n < psum c (j + 1) := by
        intro n hn
        have : n ∈ Set.Iio (psum c s) := by
          rw [hmass] at hn
          exact_mod_cast hn
        rw [← hE] at this
        exact this
      exact stubAt_close x c S hx hS (fun j hj => by rw [hc j hj]; exact hd _) (hset n hn)
        (hset n' hn') h hlt
  · have hVi : V.Infinite := hV
    have : Infinite V := hVi.to_subtype
    let _ : Encodable V := Encodable.ofCountable V
    let _ : Denumerable V := Denumerable.ofEncodableOfInfinite V
    let e : ℕ ≃ V := (Denumerable.eqv V).symm
    let x : ℕ → α := fun j => (e j).1
    let c : ℕ → ℕ := fun j => d (x j)
    have hc1 : ∀ j, 1 ≤ c j := fun j => (e j).2
    have hS : ∀ j ∈ (Set.univ : Set ℕ), ∀ j' ≤ j, j' ∈ (Set.univ : Set ℕ) :=
      fun _ _ _ _ => trivial
    have hx : Set.InjOn x Set.univ := fun j _ j' _ h => e.injective (Subtype.ext h)
    have hVx : ∀ v, 0 < d v → ∃ j ∈ (Set.univ : Set ℕ), x j = v := by
      intro v hv
      obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
      exact ⟨j, trivial, by simp only [x, hj]⟩
    have hbij := bijOn_stubAt d x c Set.univ hS hx (fun _ _ => rfl) hVx
    have hE : {n | ∃ j ∈ (Set.univ : Set ℕ), n < psum c (j + 1)} = Set.univ := by
      ext n
      simp only [Set.mem_univ, true_and, Set.mem_setOf_eq, iff_true]
      exact ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_psum c hc1 (n + 1))⟩
    have hmass : mass d = ⊤ := by
      rw [mass, ← hbij.image_eq, (hbij.injOn).encard_image, hE, Set.encard_univ,
        ENat.card_eq_top_of_infinite]
    refine ⟨stubAt x c, ?_, ?_⟩
    · have hset : {n : ℕ | (n : ℕ∞) < mass d} = {n | ∃ j ∈ (Set.univ : Set ℕ), n < psum c (j + 1)} := by
        rw [hE, hmass]
        ext n
        simp
      rw [hset]
      exact hbij
    · intro n n' _ _ h hlt
      have hset : ∀ n : ℕ, ∃ j ∈ (Set.univ : Set ℕ), n < psum c (j + 1) := by
        intro n
        have : n ∈ ({n | ∃ j ∈ (Set.univ : Set ℕ), n < psum c (j + 1)} : Set ℕ) := by
          rw [hE]; trivial
        exact this
      exact stubAt_close x c Set.univ hx hS (fun j _ => hd _) (hset n) (hset n') h hlt

/-- An enumeration of the vertices of positive degree, when there are infinitely many. -/
theorem exists_block_enum_inf [Countable α] (d : α → ℕ) (hinf : {v | 0 < d v}.Infinite) :
    ∃ x : ℕ → α, Function.Injective x ∧ (∀ j, 0 < d (x j)) ∧ (∀ v, 0 < d v → ∃ j, x j = v) := by
  set V : Set α := {v | 0 < d v}
  have : Infinite V := hinf.to_subtype
  let _ : Encodable V := Encodable.ofCountable V
  let _ : Denumerable V := Denumerable.ofEncodableOfInfinite V
  let e : ℕ ≃ V := (Denumerable.eqv V).symm
  refine ⟨fun j => (e j).1, fun j j' h => e.injective (Subtype.ext h), fun j => (e j).2,
    fun v hv => ?_⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
  exact ⟨j, by simp only [hj]⟩

end Enum

/-! ### Two permutations that separate consecutive stubs -/

section Grid

/-- The transposition of a grid with `ρ` rows, filled column by column with `0, …, m - 1`, into
row-major order (the last column may be partial). -/
def gridσ (m ρ n : ℕ) : ℕ := (n % ρ) * (m / ρ) + min (n % ρ) (m % ρ) + n / ρ

variable {m ρ : ℕ}

theorem grid_col (hρ : 0 < ρ) {n : ℕ} (hn : n < m) :
    (n % ρ < m % ρ → n / ρ ≤ m / ρ) ∧ (m % ρ ≤ n % ρ → n / ρ < m / ρ) := by
  have e1 := Nat.div_add_mod' n ρ
  have e2 := Nat.div_add_mod' m ρ
  have r1 := Nat.mod_lt n hρ
  have r2 := Nat.mod_lt m hρ
  constructor
  · intro _
    by_contra h
    have : (m / ρ + 1) * ρ ≤ n / ρ * ρ := Nat.mul_le_mul_right ρ (by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  · intro _
    by_contra h
    have : m / ρ * ρ ≤ n / ρ * ρ := Nat.mul_le_mul_right ρ (by omega)
    omega

theorem gridσ_lt (hρ : 0 < ρ) {n : ℕ} (hn : n < m) : gridσ m ρ n < m := by
  obtain ⟨h1, h2⟩ := grid_col hρ hn
  have e2 := Nat.div_add_mod' m ρ
  have r1 := Nat.mod_lt n hρ
  have hm : (n % ρ + 1) * (m / ρ) ≤ ρ * (m / ρ) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul, Nat.mul_comm ρ] at hm
  unfold gridσ
  rcases lt_or_ge (n % ρ) (m % ρ) with hrs | hrs
  · have := h1 hrs; rw [min_eq_left hrs.le]; omega
  · have := h2 hrs; rw [min_eq_right hrs]; omega

theorem grid_arith_lt {q s r c r' c' : ℕ} (hrr : r < r') (hc1 : r < s → c ≤ q)
    (hc2 : s ≤ r → c < q) : r * q + min r s + c < r' * q + min r' s + c' := by
  have hm : (r + 1) * q ≤ r' * q := Nat.mul_le_mul_right q hrr
  rw [Nat.add_mul, one_mul] at hm
  rcases lt_or_ge r s with hrs | hrs
  · have := hc1 hrs
    rw [min_eq_left hrs.le]
    rcases le_total r' s with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  · have := hc2 hrs
    rw [min_eq_right hrs, min_eq_right (show s ≤ r' by omega)]
    omega

theorem gridσ_lt_of_mod_lt (hρ : 0 < ρ) {n n' : ℕ} (hn : n < m) (h : n % ρ < n' % ρ) :
    gridσ m ρ n < gridσ m ρ n' := by
  obtain ⟨h1, h2⟩ := grid_col hρ hn
  unfold gridσ
  exact grid_arith_lt h h1 h2

theorem gridσ_injOn (hρ : 0 < ρ) : Set.InjOn (gridσ m ρ) (Set.Iio m) := by
  intro n hn n' hn' h
  have hn : n < m := hn
  have hn' : n' < m := hn'
  rcases lt_trichotomy (n % ρ) (n' % ρ) with hl | he | hg
  · exact absurd h (gridσ_lt_of_mod_lt hρ hn hl).ne
  · unfold gridσ at h
    rw [he] at h
    have hc : n / ρ = n' / ρ := by omega
    rw [← Nat.div_add_mod' n ρ, ← Nat.div_add_mod' n' ρ, hc, he]
  · exact absurd h (gridσ_lt_of_mod_lt hρ hn' hg).ne'

theorem gridσ_bijOn (hρ : 0 < ρ) : Set.BijOn (gridσ m ρ) (Set.Iio m) (Set.Iio m) := by
  have hfin : (Set.Iio m).Finite := by rw [← Finset.coe_range]; exact Finset.finite_toSet _
  exact (hfin.injOn_iff_bijOn_of_mapsTo fun _ hn => gridσ_lt hρ hn).1 (gridσ_injOn hρ)

/-- Stubs closer than `ρ` are sent at least `m / ρ - 1` apart. -/
theorem gridσ_spread (hρ : 0 < ρ) {D n n' : ℕ} (hD : D + 1 ≤ m / ρ) (hlt : n < n')
    (hclose : n' < n + ρ) :
    gridσ m ρ n + D ≤ gridσ m ρ n' ∨ gridσ m ρ n' + D ≤ gridσ m ρ n := by
  have e1 := Nat.div_add_mod' n ρ
  have e1' := Nat.div_add_mod' n' ρ
  have r1 := Nat.mod_lt n hρ
  have r1' := Nat.mod_lt n' hρ
  have hcc : n / ρ ≤ n' / ρ := by
    by_contra h
    have : (n' / ρ + 1) * ρ ≤ n / ρ * ρ := Nat.mul_le_mul_right ρ (by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hcc' : n' / ρ ≤ n / ρ + 1 := by
    by_contra h
    have : (n / ρ + 2) * ρ ≤ n' / ρ * ρ := Nat.mul_le_mul_right ρ (by omega)
    rw [Nat.add_mul] at this
    omega
  unfold gridσ
  rcases Nat.eq_or_lt_of_le hcc with heq | hlt'
  · rw [← heq] at e1'
    have hrr : n % ρ < n' % ρ := by omega
    have hm : (n % ρ + 1) * (m / ρ) ≤ n' % ρ * (m / ρ) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hm
    have : min (n % ρ) (m % ρ) ≤ min (n' % ρ) (m % ρ) := min_le_min_right _ hrr.le
    left
    rw [← heq]
    omega
  · have hc' : n' / ρ = n / ρ + 1 := by omega
    rw [hc', Nat.add_mul, one_mul] at e1'
    have hrr : n' % ρ < n % ρ := by omega
    have hm : (n' % ρ + 1) * (m / ρ) ≤ n % ρ * (m / ρ) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hm
    have : min (n' % ρ) (m % ρ) ≤ min (n % ρ) (m % ρ) := min_le_min_right _ hrr.le
    right
    rw [hc']
    omega

end Grid

section Block

theorem div_eq_of_lt' {K y x : ℕ} (hx : x < K) : (y * K + x) / K = y := by
  rw [add_comm, Nat.add_mul_div_right x y (by omega), Nat.div_eq_of_lt hx, zero_add]

theorem mod_eq_of_lt' {K y x : ℕ} (hx : x < K) : (y * K + x) % K = x := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

theorem eq_of_mul_add {K y x y' x' : ℕ} (hx : x < K) (hx' : x' < K)
    (h : y * K + x = y' * K + x') : y = y' ∧ x = x' := by
  constructor
  · rw [← div_eq_of_lt' (y := y) hx, h, div_eq_of_lt' hx']
  · rw [← mod_eq_of_lt' (y := y) hx, h, mod_eq_of_lt' hx']

/-- Rotating `K × K` blocks: `(q K + a) K + b ↦ (q K + b) K + (K - 1 - a)` for `a, b < K`. -/
def blockσ (K n : ℕ) : ℕ := (n / K / K * K + n % K) * K + (K - 1 - n / K % K)

theorem decomp {K : ℕ} (hK : 0 < K) (n : ℕ) :
    ∃ q a b, a < K ∧ b < K ∧ n = (q * K + a) * K + b :=
  ⟨n / K / K, n / K % K, n % K, Nat.mod_lt _ hK, Nat.mod_lt _ hK, by
    rw [Nat.div_add_mod' (n / K) K, Nat.div_add_mod' n K]⟩

theorem blockσ_eq {K : ℕ} {q a b : ℕ} (ha : a < K) (hb : b < K) :
    blockσ K ((q * K + a) * K + b) = (q * K + b) * K + (K - 1 - a) := by
  unfold blockσ
  rw [div_eq_of_lt' hb, mod_eq_of_lt' hb, div_eq_of_lt' ha, mod_eq_of_lt' ha]

theorem blockσ_bijective {K : ℕ} (hK : 0 < K) : Function.Bijective (blockσ K) := by
  constructor
  · intro n n' h
    obtain ⟨q, a, b, ha, hb, rfl⟩ := decomp hK n
    obtain ⟨q', a', b', ha', hb', rfl⟩ := decomp hK n'
    rw [blockσ_eq ha hb, blockσ_eq ha' hb'] at h
    obtain ⟨h1, h2⟩ := eq_of_mul_add (by omega) (by omega) h
    obtain ⟨h3, h4⟩ := eq_of_mul_add hb hb' h1
    have h5 : a = a' := by omega
    rw [h3, h4, h5]
  · intro m
    obtain ⟨q, a, b, ha, hb, rfl⟩ := decomp hK m
    refine ⟨(q * K + (K - 1 - b)) * K + a, ?_⟩
    rw [blockσ_eq (show K - 1 - b < K by omega) ha, show K - 1 - (K - 1 - b) = b by omega]

/-- Stubs closer than `K` are sent at least `K` apart. -/
theorem blockσ_spread {K : ℕ} (hK : 0 < K) {n n' : ℕ} (hlt : n < n') (hclose : n' < n + K) :
    blockσ K n + K ≤ blockσ K n' ∨ blockσ K n' + K ≤ blockσ K n := by
  obtain ⟨q, a, b, ha, hb, rfl⟩ := decomp hK n
  obtain ⟨q', a', b', ha', hb', rfl⟩ := decomp hK n'
  rw [blockσ_eq ha hb, blockσ_eq ha' hb']
  obtain ⟨u, hu⟩ : ∃ u, u = q * K + a := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = q' * K + a' := ⟨_, rfl⟩
  rw [← hu, ← hu'] at hlt hclose
  have huu : u ≤ u' := by
    by_contra h
    have : (u' + 1) * K ≤ u * K := Nat.mul_le_mul_right K (by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have huu' : u' ≤ u + 1 := by
    by_contra h
    have : (u + 2) * K ≤ u' * K := Nat.mul_le_mul_right K (by omega)
    rw [Nat.add_mul] at this
    omega
  rcases Nat.eq_or_lt_of_le huu with heq | hlt'
  · obtain ⟨hq, ha2⟩ := eq_of_mul_add ha ha' (hu.symm.trans (heq.trans hu'))
    subst hq ha2 heq
    have hbb : b < b' := by omega
    have : (q * K + b + 1) * K ≤ (q * K + b') * K := Nat.mul_le_mul_right K (by omega)
    rw [Nat.add_mul, one_mul] at this
    left
    omega
  · have hu1 : u' = u + 1 := by omega
    rw [hu1, Nat.add_mul, one_mul] at hclose
    have hbb : b' < b := by omega
    rcases Nat.lt_or_ge (a + 1) K with ha1 | ha1
    · have h1 : q' * K + a' = q * K + (a + 1) := by omega
      obtain ⟨hq, ha2⟩ := eq_of_mul_add ha' ha1 h1
      subst hq
      have : (q' * K + b' + 1) * K ≤ (q' * K + b) * K := Nat.mul_le_mul_right K (by omega)
      rw [Nat.add_mul, one_mul] at this
      right
      omega
    · have h1 : q' * K + a' = (q + 1) * K + 0 := by rw [Nat.add_mul, one_mul]; omega
      obtain ⟨hq, ha2⟩ := eq_of_mul_add ha' hK h1
      subst hq ha2
      have : (q * K + b + 1) * K ≤ ((q + 1) * K + b') * K :=
        Nat.mul_le_mul_right K (by rw [Nat.add_mul, one_mul]; omega)
      rw [Nat.add_mul, one_mul] at this
      left
      omega

end Block

/-! ### Degree functions with a prescribed total -/

section Mass

variable {α : Type*}

theorem mass_add (d d' : α → ℕ) : mass (fun v => d v + d' v) = mass d + mass d' := by
  have hset : stubs (fun v => d v + d' v) =
      stubs d ∪ (fun p : α × ℕ => (p.1, d p.1 + p.2)) '' stubs d' := by
    ext ⟨v, k⟩
    simp only [stubs, Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · intro h
      by_cases hk : k < d v
      · exact Or.inl hk
      · exact Or.inr ⟨v, k - d v, by omega, rfl, by omega⟩
    · rintro (h | ⟨w, j, hj, rfl, rfl⟩)
      · omega
      · omega
  have hdisj : Disjoint (stubs d) ((fun p : α × ℕ => (p.1, d p.1 + p.2)) '' stubs d') := by
    rw [Set.disjoint_left]
    rintro ⟨v, k⟩ hk ⟨⟨w, j⟩, _, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [stubs, Set.mem_setOf_eq] at hk
    omega
  have hinj : Set.InjOn (fun p : α × ℕ => (p.1, d p.1 + p.2)) (stubs d') := by
    rintro ⟨v, k⟩ _ ⟨w, j⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Prod.mk.injEq, true_and]
    omega
  rw [mass, hset, Set.encard_union_eq hdisj, hinj.encard_image]
  rfl

theorem mass_const (q : ℕ) : mass (fun _ : α => q) = ENat.card α * q := by
  have hset : stubs (fun _ : α => q) = Set.univ ×ˢ Set.Iio q := by
    ext ⟨v, k⟩
    simp [stubs]
  rw [mass, hset, Set.encard_prod, Set.encard_univ, encard_Iio]

theorem mass_indicator (T : Set α) [DecidablePred (· ∈ T)] :
    mass (fun v => if v ∈ T then 1 else 0) = T.encard := by
  have hset : stubs (fun v => if v ∈ T then 1 else 0) = (fun v => (v, 0)) '' T := by
    ext ⟨v, k⟩
    simp only [stubs, Set.mem_setOf_eq, Set.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hv : v ∈ T
      · rw [ite_eq_left hv] at h
        exact ⟨v, hv, rfl, by omega⟩
      · rw [ite_eq_right hv] at h
        omega
    · rintro ⟨w, hw, rfl, rfl⟩
      rw [ite_eq_left hw]
      exact one_pos
  rw [mass, hset, (Function.Injective.injOn fun v w h => by simpa using h).encard_image]

theorem mass_mono {d d' : α → ℕ} (h : ∀ v, d v ≤ d' v) : mass d ≤ mass d' :=
  Set.encard_le_encard fun p hp => lt_of_lt_of_le hp (h p.1)

theorem mass_le_card_mul {d : α → ℕ} {K : ℕ} (h : ∀ v, d v ≤ K) :
    mass d ≤ ENat.card α * K :=
  (mass_mono h).trans (mass_const K).le

theorem mass_eq_top_of_pos [Infinite α] {d : α → ℕ} (h : ∀ v, 1 ≤ d v) : mass d = ⊤ := by
  have : mass (fun _ : α => 1) = ⊤ := by
    rw [mass_const, ENat.card_eq_top_of_infinite, Nat.cast_one, mul_one]
  exact top_le_iff.1 (this ▸ mass_mono h)

/-- Spreading `R` extra units evenly over a finite set of `N` vertices. -/
theorem exists_spread_fin [Fintype α] [Nonempty α] (d : α → ℕ) (R : ℕ) :
    ∃ b : α → ℕ, (∀ v, d v ≤ b v) ∧ mass b = mass d + R ∧
      ∀ v, b v ≤ d v + R / Fintype.card α + 1 := by
  classical
  obtain ⟨T, -, hT⟩ := Set.exists_subset_encard_eq
    (s := (Set.univ : Set α)) (k := ((R % Fintype.card α : ℕ) : ℕ∞)) (by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
      exact_mod_cast (Nat.mod_lt _ Fintype.card_pos).le)
  refine ⟨fun v => d v + R / Fintype.card α + (if v ∈ T then 1 else 0),
    fun v => by dsimp only; generalize R / Fintype.card α = x; omega, ?_,
    fun v => by dsimp only; generalize R / Fintype.card α = x; split_ifs <;> omega⟩
  rw [mass_add, mass_add, mass_const, mass_indicator, hT, ENat.card_eq_coe_fintype_card,
    add_assoc]
  congr 1
  norm_cast
  rw [Nat.div_add_mod]

/-- Adding `R` extra units on distinct vertices of an infinite set. -/
theorem exists_spread_inf [Infinite α] (d : α → ℕ) (R : ℕ) :
    ∃ b : α → ℕ, (∀ v, d v ≤ b v) ∧ mass b = mass d + R ∧ ∀ v, b v ≤ d v + 1 := by
  classical
  obtain ⟨T, -, hT⟩ := Set.exists_subset_encard_eq
    (s := (Set.univ : Set α)) (k := (R : ℕ∞)) (by
      rw [Set.encard_univ, ENat.card_eq_top_of_infinite]
      exact le_top)
  refine ⟨fun v => d v + (if v ∈ T then 1 else 0), fun v => by dsimp only; omega, ?_,
    fun v => by dsimp only; split_ifs <;> omega⟩
  rw [mass_add, mass_indicator, hT]

end Mass

/-! ### The bipartite graph between two large positions -/

section Graph

variable {A Bt : Type*}

/-- A simple bipartite graph whose edges are the `n < M`, from `L n` to `R n`, with left degrees
`a`, right degrees at least `b0` (exactly `b0` under `exact`), and at least `K` non-neighbours at
every vertex. -/
structure BiGraph (A Bt : Type*) (K : ℕ) (M : ℕ∞) (a : A → ℕ) (b0 : Bt → ℕ) (exact : Prop) where
  L : ℕ → A
  R : ℕ → Bt
  simple : ∀ n n' : ℕ, (n : ℕ∞) < M → (n' : ℕ∞) < M → L n = L n' → R n = R n' → n = n'
  degL : ∀ v, {n : ℕ | (n : ℕ∞) < M ∧ L n = v}.encard = a v
  degR : ∀ w, (b0 w : ℕ∞) ≤ {n : ℕ | (n : ℕ∞) < M ∧ R n = w}.encard
  degRex : exact → ∀ w, {n : ℕ | (n : ℕ∞) < M ∧ R n = w}.encard = b0 w
  blueL : ∀ v, (K : ℕ∞) ≤ {w | ∀ n : ℕ, (n : ℕ∞) < M → ¬ (L n = v ∧ R n = w)}.encard
  blueR : ∀ w, (K : ℕ∞) ≤ {v | ∀ n : ℕ, (n : ℕ∞) < M → ¬ (L n = v ∧ R n = w)}.encard

theorem K_le_encard_compl {β : Type*} {S : Set β} {K D : ℕ} (hS : S.encard ≤ D)
    (hcard : ((D + K : ℕ) : ℕ∞) ≤ ENat.card β) : (K : ℕ∞) ≤ Sᶜ.encard := by
  by_contra h'
  have h := not_le.1 h'
  have h1 := Set.encard_add_encard_compl S
  obtain ⟨s, hs⟩ : ∃ s : ℕ, S.encard = s :=
    (ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top D) hS)).imp
      fun _ h => h.symm
  obtain ⟨t, ht⟩ : ∃ t : ℕ, Sᶜ.encard = t :=
    (ENat.ne_top_iff_exists.1 (ne_top_of_lt h)).imp fun _ h => h.symm
  rw [hs] at hS h1
  rw [ht] at h h1
  rw [← h1] at hcard
  have h2 : s ≤ D := by exact_mod_cast hS
  have h3 : t < K := by exact_mod_cast h
  have h4 : D + K ≤ s + t := by exact_mod_cast hcard
  omega

theorem compl_image_subset (L : ℕ → A) (R : ℕ → Bt) (M : ℕ∞) (v : A) :
    (R '' {n : ℕ | (n : ℕ∞) < M ∧ L n = v})ᶜ ⊆
      {w | ∀ n : ℕ, (n : ℕ∞) < M → ¬ (L n = v ∧ R n = w)} := by
  intro w hw n hn h
  exact hw ⟨n, ⟨hn, h.1⟩, h.2⟩

theorem compl_image_subset' (L : ℕ → A) (R : ℕ → Bt) (M : ℕ∞) (w : Bt) :
    (L '' {n : ℕ | (n : ℕ∞) < M ∧ R n = w})ᶜ ⊆
      {v | ∀ n : ℕ, (n : ℕ∞) < M → ¬ (L n = v ∧ R n = w)} := by
  intro v hv n hn h
  exact hv ⟨n, ⟨hn, h.2⟩, h.1⟩

/-- Matching the `n`-th left stub with the `σ n`-th right stub gives a simple graph with the
degrees of the stubs, when `σ` separates stubs of one left vertex. -/
theorem graph_of_perm {E : Set ℕ} {a : A → ℕ} {b : Bt → ℕ} {K Δ : ℕ} (hΔ : 1 ≤ Δ)
    {gL : ℕ → A × ℕ} {gR : ℕ → Bt × ℕ} (hgL : Set.BijOn gL E (stubs a))
    (hgR : Set.BijOn gR E (stubs b))
    (hcL : ∀ n n', n ∈ E → n' ∈ E → (gL n).1 = (gL n').1 → n < n' → n' < n + K)
    (hcR : ∀ n n', n ∈ E → n' ∈ E → (gR n).1 = (gR n').1 → n < n' → n' < n + Δ)
    {σ : ℕ → ℕ} (hσ : Set.BijOn σ E E)
    (hspread : ∀ n n', n ∈ E → n' ∈ E → n < n' → n' < n + K →
      σ n + Δ ≤ σ n' ∨ σ n' + Δ ≤ σ n) :
    (∀ n n', n ∈ E → n' ∈ E → (gL n).1 = (gL n').1 → (gR (σ n)).1 = (gR (σ n')).1 → n = n') ∧
    (∀ v, {n | n ∈ E ∧ (gL n).1 = v}.encard = a v) ∧
    (∀ w, {n | n ∈ E ∧ (gR (σ n)).1 = w}.encard = b w) := by
  refine ⟨?_, encard_fiber hgL, ?_⟩
  · have key : ∀ p p', p ∈ E → p' ∈ E → p < p' → (gL p).1 = (gL p').1 →
        (gR (σ p)).1 = (gR (σ p')).1 → False := by
      intro p p' hp hp' hlt h1 h2
      have hclose := hcL p p' hp hp' h1 hlt
      rcases hspread p p' hp hp' hlt hclose with h | h
      · have := hcR _ _ (hσ.mapsTo hp) (hσ.mapsTo hp') h2 (by omega)
        omega
      · have := hcR _ _ (hσ.mapsTo hp') (hσ.mapsTo hp) h2.symm (by omega)
        omega
    intro n n' hn hn' h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key n n' hn hn' hlt h1 h2
    · exact key n' n hn' hn hlt h1.symm h2.symm
  · intro w
    have h1 : σ '' {n | n ∈ E ∧ (gR (σ n)).1 = w} = {x | x ∈ E ∧ (gR x).1 = w} := by
      ext x
      constructor
      · rintro ⟨n, ⟨hn, hw⟩, rfl⟩
        exact ⟨hσ.mapsTo hn, hw⟩
      · rintro ⟨hx, hw⟩
        obtain ⟨n, hn, rfl⟩ := hσ.surjOn hx
        exact ⟨n, ⟨hn, hw⟩, rfl⟩
    have hinj : Set.InjOn σ {n | n ∈ E ∧ (gR (σ n)).1 = w} := hσ.injOn.mono fun n hn => hn.1
    rw [← hinj.encard_image, h1]
    exact encard_fiber hgR w

theorem setOf_lt_coe (m : ℕ) : {n : ℕ | (n : ℕ∞) < (m : ℕ∞)} = Set.Iio m := by
  ext n
  simp

theorem setOf_lt_top : {n : ℕ | (n : ℕ∞) < ⊤} = Set.univ := by
  ext n
  simp

theorem K_add_K_le_H (K : ℕ) : K + K ≤ H K := by unfold H; nlinarith

/-- The bipartite graph for a finite total `m`. -/
theorem graph_fin [Countable A] [Countable Bt] [Nonempty A] [Nonempty Bt] {K : ℕ} (hK : 0 < K)
    (hA : ((H K : ℕ) : ℕ∞) < ENat.card A) (hB : ((H K : ℕ) : ℕ∞) < ENat.card Bt)
    (a : A → ℕ) (ha : ∀ v, a v ≤ K) (b0 : Bt → ℕ) (hb0 : ∀ w, b0 w ≤ K) (m : ℕ)
    (hm : B K < m) (hmA : mass a = m) (hmB : mass b0 ≤ m) (exact : Prop)
    (hex : exact → mass b0 = m) : Nonempty (BiGraph A Bt K m a b0 exact) := by
  classical
  obtain ⟨b, Δ, hbb0, hbex, hbm, hbΔ, hΔm, hΔA, hΔ1⟩ : ∃ (b : Bt → ℕ) (Δ : ℕ),
      (∀ w, b0 w ≤ b w) ∧ (exact → ∀ w, b w = b0 w) ∧ mass b = m ∧ (∀ w, b w ≤ Δ) ∧
      K * (Δ + 1) ≤ m ∧ ((Δ + K : ℕ) : ℕ∞) ≤ ENat.card A ∧ 1 ≤ Δ := by
    by_cases hx : exact
    · refine ⟨b0, K, fun w => le_rfl, fun _ w => rfl, hex hx, hb0, ?_,
        le_trans (by exact_mod_cast K_add_K_le_H K) hA.le, hK⟩
      have : K * (K + 1) ≤ B K := by unfold B; nlinarith
      omega
    · obtain ⟨s2, hs2⟩ : ∃ s2 : ℕ, mass b0 = s2 :=
        (ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hmB)).imp
          fun _ h => h.symm
      have hs2m : s2 ≤ m := by rw [hs2] at hmB; exact_mod_cast hmB
      rcases finite_or_infinite Bt with hBf | hBi
      · have := Fintype.ofFinite Bt
        obtain ⟨b, hb1, hb2, hb3⟩ := exists_spread_fin b0 (m - s2)
        have hN2 : H K < Fintype.card Bt := by
          rw [ENat.card_eq_coe_fintype_card] at hB; exact_mod_cast hB
        have hxN : (m - s2) / Fintype.card Bt * Fintype.card Bt ≤ m :=
          (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
        generalize (m - s2) / Fintype.card Bt = x at hb3 hxN
        generalize Fintype.card Bt = N2 at hN2 hxN
        refine ⟨b, K + x + 1, hb1, fun h => absurd h hx, ?_,
          fun w => (hb3 w).trans (by have := hb0 w; omega), ?_, ?_, by omega⟩
        · rw [hb2, hs2]; norm_cast; omega
        · have h32 : 32 * K ≤ N2 := by unfold H at hN2; nlinarith
          have h1 : 32 * (K * x) ≤ x * N2 := by
            calc 32 * (K * x) = (32 * K) * x := by ring
              _ ≤ N2 * x := Nat.mul_le_mul_right x h32
              _ = x * N2 := by ring
          have h2 : 8 * (K * K + 2 * K) < m := by unfold B at hm; nlinarith
          have h3 : K * (K + x + 1 + 1) = K * K + K * x + 2 * K := by ring
          omega
        · rcases finite_or_infinite A with hAf | hAi
          · have := Fintype.ofFinite A
            have hN1 : H K < Fintype.card A := by
              rw [ENat.card_eq_coe_fintype_card] at hA; exact_mod_cast hA
            have hmN1 : m ≤ Fintype.card A * K := by
              have := mass_le_card_mul (d := a) ha
              rw [hmA, ENat.card_eq_coe_fintype_card] at this
              exact_mod_cast this
            rw [ENat.card_eq_coe_fintype_card]
            norm_cast
            generalize Fintype.card A = N1 at hN1 hmN1
            unfold H at hN1 hN2
            have h4 : x * (32 * (K + 1) ^ 2) ≤ N1 * K :=
              le_trans (Nat.mul_le_mul_left x hN2.le) (hxN.trans hmN1)
            have h32 : x * 32 ≤ N1 := by
              have h' : (x * 32) * (K + 1) ^ 2 ≤ N1 * (K + 1) ^ 2 := by
                calc (x * 32) * (K + 1) ^ 2 = x * (32 * (K + 1) ^ 2) := by ring
                  _ ≤ N1 * K := h4
                  _ ≤ N1 * (K + 1) ^ 2 := Nat.mul_le_mul_left N1 (by nlinarith)
              exact Nat.le_of_mul_le_mul_right h' (by positivity)
            have hP : 2 * K + 1 ≤ (K + 1) ^ 2 := by nlinarith
            generalize (K + 1) ^ 2 = P at hN1 hP
            omega
          · rw [ENat.card_eq_top_of_infinite]
            exact le_top
      · obtain ⟨b, hb1, hb2, hb3⟩ := exists_spread_inf b0 (m - s2)
        refine ⟨b, K + 1, hb1, fun h => absurd h hx, ?_,
          fun w => (hb3 w).trans (by have := hb0 w; omega), ?_, ?_, by omega⟩
        · rw [hb2, hs2]; norm_cast; omega
        · have : K * (K + 1 + 1) ≤ B K := by unfold B; nlinarith
          omega
        · refine le_trans ?_ hA.le
          have : K + 1 + K ≤ H K := by unfold H; nlinarith
          exact_mod_cast this
  obtain ⟨gL, hgL, hcL⟩ := exists_stub_enum a ha
  obtain ⟨gR, hgR, hcR⟩ := exists_stub_enum b hbΔ
  rw [hmA] at hgL hcL
  rw [hbm] at hgR hcR
  have hdiv : Δ + 1 ≤ m / K := (Nat.le_div_iff_mul_le hK).2 (by rw [Nat.mul_comm]; exact hΔm)
  have hσ : Set.BijOn (gridσ m K) {n : ℕ | (n : ℕ∞) < (m : ℕ∞)} {n : ℕ | (n : ℕ∞) < (m : ℕ∞)} := by
    rw [setOf_lt_coe]; exact gridσ_bijOn hK
  obtain ⟨hsimple, hdL, hdR⟩ := graph_of_perm hΔ1 hgL hgR hcL hcR hσ
    (fun n n' _ _ hlt hclose => gridσ_spread hK hdiv hlt hclose)
  have hdL' : ∀ v, {n : ℕ | (n : ℕ∞) < m ∧ (gL n).1 = v}.encard = a v := hdL
  have hdR' : ∀ w, {n : ℕ | (n : ℕ∞) < m ∧ (gR (gridσ m K n)).1 = w}.encard = b w := hdR
  refine ⟨{
    L := fun n => (gL n).1
    R := fun n => (gR (gridσ m K n)).1
    simple := hsimple
    degL := hdL'
    degR := fun w => ?_
    degRex := fun hx w => ?_
    blueL := fun v => ?_
    blueR := fun w => ?_ }⟩
  · rw [hdR' w]; exact_mod_cast hbb0 w
  · rw [hdR' w, hbex hx w]
  · refine le_trans ?_ (Set.encard_le_encard (compl_image_subset _ _ _ v))
    refine K_le_encard_compl (D := K) ((Set.encard_image_le _ _).trans ?_)
      (le_trans (by exact_mod_cast K_add_K_le_H K) hB.le)
    rw [hdL' v]; exact_mod_cast ha v
  · refine le_trans ?_ (Set.encard_le_encard (compl_image_subset' _ _ _ w))
    refine K_le_encard_compl (D := Δ) ((Set.encard_image_le _ _).trans ?_) hΔA
    rw [hdR' w]; exact_mod_cast hbΔ w

theorem eq_of_add_mod_eq {N j k k' : ℕ} (hk : k < N) (hk' : k' < N)
    (h : (j + k) % N = (j + k') % N) : k = k' := by
  have h2 : k % N = k' % N := Nat.ModEq.add_left_cancel' j h
  rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h2

theorem add_mod_ne {N i δ : ℕ} (hi : i < N) (hδ : 0 < δ) (hδN : δ < N) : (i + δ) % N ≠ i := by
  rcases lt_or_ge (i + δ) N with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

theorem infinite_of_mass_top {a : A → ℕ} {K : ℕ} (ha : ∀ v, a v ≤ K) (h : mass a = ⊤) :
    {v | 0 < a v}.Infinite := by
  intro hfin
  have hK : (Set.Iio K).Finite := by rw [← Finset.coe_range]; exact Finset.finite_toSet _
  have : (stubs a).Finite := (hfin.prod hK).subset fun p hp =>
    ⟨show 0 < a p.1 from lt_of_le_of_lt (Nat.zero_le _) hp,
      show p.2 < K from lt_of_lt_of_le hp (ha _)⟩
  exact absurd h (ne_of_lt this.encard_lt_top)

/-- The bipartite graph for an infinite total. -/
theorem graph_inf [Countable A] [Countable Bt] [Nonempty A] [Nonempty Bt] {K : ℕ} (hK : 0 < K)
    (hB : ((H K : ℕ) : ℕ∞) < ENat.card Bt) (a : A → ℕ) (ha : ∀ v, a v ≤ K) (b0 : Bt → ℕ)
    (hb0 : ∀ w, b0 w ≤ K) (hmA : mass a = ⊤) (exact : Prop) (hex : exact → mass b0 = ⊤) :
    Nonempty (BiGraph A Bt K ⊤ a b0 exact) := by
  classical
  have hAi : Infinite A := by
    by_contra h
    have : Finite A := not_infinite_iff_finite.1 h
    have := Fintype.ofFinite A
    have h1 := mass_le_card_mul (d := a) ha
    rw [hmA, ENat.card_eq_coe_fintype_card, ← Nat.cast_mul, top_le_iff] at h1
    exact ENat.natCast_ne_top _ h1
  rcases finite_or_infinite Bt with hBf | hBi
  · have := Fintype.ofFinite Bt
    have hN2 : H K < Fintype.card Bt := by
      rw [ENat.card_eq_coe_fintype_card] at hB; exact_mod_cast hB
    have hnx : ¬ exact := fun hx => by
      have h1 := mass_le_card_mul (d := b0) hb0
      rw [hex hx, ENat.card_eq_coe_fintype_card, ← Nat.cast_mul, top_le_iff] at h1
      exact ENat.natCast_ne_top _ h1
    have hKH : K + K ≤ H K := K_add_K_le_H K
    have hHpos : 0 < H K := by unfold H; positivity
    set N2 := Fintype.card Bt with hN2def
    let eB : Fin N2 ≃ Bt := (Fintype.equivFin Bt).symm
    have hN2pos : 0 < N2 := by omega
    obtain ⟨x, hxinj, hxpos, hxsurj⟩ := exists_block_enum_inf a (infinite_of_mass_top ha hmA)
    let c : ℕ → ℕ := fun j => a (x j)
    have hc1 : ∀ j, 1 ≤ c j := hxpos
    have hcK : ∀ j, c j ≤ K := fun j => ha _
    have hbij := bijOn_stubAt a x c Set.univ (fun _ _ _ _ => trivial) hxinj.injOn
      (fun _ _ => rfl) (fun v hv => let ⟨j, hj⟩ := hxsurj v hv; ⟨j, trivial, hj⟩)
    have hex' : ∀ n, ∃ j ∈ (Set.univ : Set ℕ), n < psum c (j + 1) := fun n =>
      ⟨n, trivial, lt_of_lt_of_le (Nat.lt_succ_self n) (le_psum c hc1 (n + 1))⟩
    have hblk : ∀ n, psum c (blk c n) ≤ n ∧ n < psum c (blk c n + 1) := fun n =>
      blk_spec c (let ⟨j, _, hj⟩ := hex' n; ⟨j, hj⟩)
    have hpsum : StrictMono (psum c) :=
      strictMono_nat_of_lt_succ fun j => by rw [psum_succ]; have := hc1 j; omega
    let L : ℕ → A := fun n => x (blk c n)
    let R : ℕ → Bt := fun n =>
      eB ⟨(blk c n + (n - psum c (blk c n))) % N2, Nat.mod_lt _ hN2pos⟩
    have hR : ∀ n w, R n = w ↔ (blk c n + (n - psum c (blk c n))) % N2 = (eB.symm w).val := by
      intro n w
      constructor
      · rintro rfl; simp only [R, Equiv.symm_apply_apply]
      · intro h
        simp only [R]
        rw [← Equiv.apply_symm_apply eB w]
        congr 1
        exact Fin.ext h
    have hfib : ∀ v, {n : ℕ | (n : ℕ∞) < ⊤ ∧ L n = v}.encard = a v := by
      intro v
      have h1 := encard_fiber hbij v
      have hset : {n : ℕ | (n : ℕ∞) < ⊤ ∧ L n = v} =
          {n | n ∈ {n | ∃ j ∈ (Set.univ : Set ℕ), n < psum c (j + 1)} ∧ (stubAt x c n).1 = v} := by
        ext n
        simp only [Set.mem_setOf_eq, ENat.natCast_lt_top, true_and]
        exact ⟨fun h => ⟨hex' n, h⟩, fun h => h.2⟩
      rw [hset, h1]
    refine ⟨{
      L := L
      R := R
      simple := fun n n' _ _ hL hR' => ?_
      degL := hfib
      degR := fun w => ?_
      degRex := fun hx => absurd hx hnx
      blueL := fun v => ?_
      blueR := fun w => ?_ }⟩
    · have hb : blk c n = blk c n' := hxinj hL
      have h1 := (hR n (R n')).1 hR'
      rw [Equiv.symm_apply_apply] at h1
      simp only [hb] at h1
      have hk := hblk n
      have hk' := hblk n'
      rw [hb, psum_succ] at hk
      rw [psum_succ] at hk'
      have := hcK (blk c n')
      have h2 := eq_of_add_mod_eq (N := N2) (by omega) (by omega) h1
      omega
    · have hinf : {n : ℕ | (n : ℕ∞) < ⊤ ∧ R n = w}.Infinite := by
        refine Set.infinite_of_injective_forall_mem (f := fun t => psum c ((eB.symm w).val + N2 * t))
          (fun t t' h => ?_) (fun t => ?_)
        · have := hpsum.injective h
          exact Nat.eq_of_mul_eq_mul_left hN2pos (by omega)
        · refine ⟨ENat.natCast_lt_top _, (hR _ w).2 ?_⟩
          have hj : blk c (psum c ((eB.symm w).val + N2 * t)) = (eB.symm w).val + N2 * t :=
            blk_eq c le_rfl (by rw [psum_succ]; have := hc1 ((eB.symm w).val + N2 * t); omega)
          rw [hj, Nat.sub_self, add_zero, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (eB.symm w).isLt]
      rw [hinf.encard_eq]
      exact le_top
    · refine le_trans ?_ (Set.encard_le_encard (compl_image_subset _ _ _ v))
      refine K_le_encard_compl (D := K) ((Set.encard_image_le _ _).trans ?_)
        (le_trans (by exact_mod_cast hKH) hB.le)
      rw [hfib v]; exact_mod_cast ha v
    · have hinf : {v | ∀ n : ℕ, (n : ℕ∞) < ⊤ → ¬ (L n = v ∧ R n = w)}.Infinite := by
        refine Set.infinite_of_injective_forall_mem
          (f := fun t => x ((eB.symm w).val + 1 + N2 * t)) (fun t t' h => ?_) (fun t => ?_)
        · have := hxinj h
          exact Nat.eq_of_mul_eq_mul_left hN2pos (by omega)
        · intro n _ ⟨hL, hRn⟩
          have hb : blk c n = (eB.symm w).val + 1 + N2 * t := hxinj hL
          have h1 := (hR n w).1 hRn
          have hk := hblk n
          rw [hb, psum_succ] at hk
          have := hcK ((eB.symm w).val + 1 + N2 * t)
          rw [hb, show (eB.symm w).val + 1 + N2 * t + (n - psum c ((eB.symm w).val + 1 + N2 * t)) =
            ((eB.symm w).val + (1 + (n - psum c ((eB.symm w).val + 1 + N2 * t)))) + N2 * t by ring,
            Nat.add_mul_mod_self_left] at h1
          exact add_mod_ne (eB.symm w).isLt (by omega) (by omega) h1
      rw [hinf.encard_eq]
      exact le_top
  · obtain ⟨b, hbb0, hbex, hbm, hbK⟩ : ∃ b : Bt → ℕ, (∀ w, b0 w ≤ b w) ∧
        (exact → ∀ w, b w = b0 w) ∧ mass b = ⊤ ∧ ∀ w, b w ≤ K := by
      by_cases hx : exact
      · exact ⟨b0, fun _ => le_rfl, fun _ _ => rfl, hex hx, hb0⟩
      · exact ⟨fun w => max 1 (b0 w), fun w => le_max_right _ _, fun h => absurd h hx,
          mass_eq_top_of_pos fun w => le_max_left _ _, fun w => max_le hK (hb0 w)⟩
    obtain ⟨gL, hgL, hcL⟩ := exists_stub_enum a ha
    obtain ⟨gR, hgR, hcR⟩ := exists_stub_enum b hbK
    rw [hmA] at hgL hcL
    rw [hbm] at hgR hcR
    have hσ : Set.BijOn (blockσ K) {n : ℕ | (n : ℕ∞) < ⊤} {n : ℕ | (n : ℕ∞) < ⊤} := by
      rw [setOf_lt_top]
      exact (blockσ_bijective hK).bijOn_univ
    obtain ⟨hsimple, hdL, hdR⟩ := graph_of_perm hK hgL hgR hcL hcR hσ
      (fun n n' _ _ hlt hclose => blockσ_spread hK hlt hclose)
    have hdL' : ∀ v, {n : ℕ | (n : ℕ∞) < ⊤ ∧ (gL n).1 = v}.encard = a v := hdL
    have hdR' : ∀ w, {n : ℕ | (n : ℕ∞) < ⊤ ∧ (gR (blockσ K n)).1 = w}.encard = b w := hdR
    have hKB : ((K + K : ℕ) : ℕ∞) ≤ ENat.card Bt := by
      rw [ENat.card_eq_top_of_infinite]; exact le_top
    have hKA : ((K + K : ℕ) : ℕ∞) ≤ ENat.card A := by
      rw [ENat.card_eq_top_of_infinite]; exact le_top
    refine ⟨{
      L := fun n => (gL n).1
      R := fun n => (gR (blockσ K n)).1
      simple := hsimple
      degL := hdL'
      degR := fun w => ?_
      degRex := fun hx w => ?_
      blueL := fun v => ?_
      blueR := fun w => ?_ }⟩
    · rw [hdR' w]; exact_mod_cast hbb0 w
    · rw [hdR' w, hbex hx w]
    · refine le_trans ?_ (Set.encard_le_encard (compl_image_subset _ _ _ v))
      refine K_le_encard_compl (D := K) ((Set.encard_image_le _ _).trans ?_) hKB
      rw [hdL' v]; exact_mod_cast ha v
    · refine le_trans ?_ (Set.encard_le_encard (compl_image_subset' _ _ _ w))
      refine K_le_encard_compl (D := K) ((Set.encard_image_le _ _).trans ?_) hKA
      rw [hdR' w]; exact_mod_cast hbK w

end Graph

/-! ### The lemma -/

section Lemma

variable {r : ℕ} {X : Fin r → Type*}

/-- The red degree: the number of tuples of `S` with entry `v` at position `i`. -/
noncomputable def rdeg (S : Set (∀ i, X i)) (i : Fin r) (v : X i) : ℕ∞ :=
  {t | t ∈ S ∧ t i = v}.encard

theorem encard_setOf_lt (M : ℕ∞) : {n : ℕ | (n : ℕ∞) < M}.encard = M := by
  by_cases hM : M = ⊤
  · rw [hM, setOf_lt_top, Set.encard_univ, ENat.card_eq_top_of_infinite]
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 hM
    rw [setOf_lt_coe, encard_Iio]

/-- **Lemma `mod:lem:marginal`.** Let `X₀, …, X_{r-1}` be non-empty countable sets, each a
singleton or of size greater than `H = 32 (K + 1)²`, at least two of them of size greater than `H`.
Let `F` be a non-empty set of positions and `e i v ∈ {0, …, K}` prescribed red degrees, exact on
`F` and lower bounds elsewhere. If `M ∈ ℕ ∪ {∞}` exceeds `B = 8 (K + 1)²`, the prescribed degrees
at each position of `F` sum to `M` and those at every other position sum to at most `M`, then
there is a set of `M` tuples realizing the specification such that every vertex at every position
lies in at least `K` tuples outside the set. -/
theorem marginal [∀ i, Countable (X i)] [∀ i, Nonempty (X i)] (K : ℕ)
    (hX : ∀ i, ENat.card (X i) = 1 ∨ ((H K : ℕ) : ℕ∞) < ENat.card (X i))
    {i₁ i₂ : Fin r} (h12 : i₁ ≠ i₂) (h₁ : ((H K : ℕ) : ℕ∞) < ENat.card (X i₁))
    (h₂ : ((H K : ℕ) : ℕ∞) < ENat.card (X i₂))
    (F : Finset (Fin r)) (hF : F.Nonempty) (e : ∀ i, X i → ℕ) (he : ∀ i v, e i v ≤ K)
    (M : ℕ∞) (hM : ((B K : ℕ) : ℕ∞) < M)
    (hmF : ∀ i ∈ F, mass (e i) = M) (hmO : ∀ i ∉ F, mass (e i) ≤ M) :
    ∃ Red : Set (∀ i, X i), Red.encard = M ∧
      (∀ i ∈ F, ∀ v, rdeg Red i v = e i v) ∧
      (∀ i ∉ F, ∀ v, (e i v : ℕ∞) ≤ rdeg Red i v) ∧
      (∀ i v, (K : ℕ∞) ≤ rdeg Redᶜ i v) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hF
  have hBK : K < B K := by unfold B; nlinarith
  have hlarge₀ : ((H K : ℕ) : ℕ∞) < ENat.card (X i₀) := by
    rcases hX i₀ with h | h
    · exfalso
      have h1 := mass_le_card_mul (d := e i₀) (he i₀)
      rw [hmF i₀ hi₀, h, one_mul] at h1
      have : B K < K := by exact_mod_cast lt_of_lt_of_le hM h1
      omega
    · exact h
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exfalso
      have h1 := mass_le_card_mul (d := e i₀) (he i₀)
      rw [hmF i₀ hi₀, h, Nat.cast_zero, mul_zero] at h1
      have := lt_of_lt_of_le hM h1
      simp at this
    · exact h
  obtain ⟨j₀, hj₀, hlarge₁⟩ : ∃ j₀, j₀ ≠ i₀ ∧ ((H K : ℕ) : ℕ∞) < ENat.card (X j₀) := by
    by_cases h : i₁ = i₀
    · exact ⟨i₂, fun h' => h12 (h.trans h'.symm), h₂⟩
    · exact ⟨i₁, h, h₁⟩
  have hmB : mass (e j₀) ≤ M := by
    by_cases hj : j₀ ∈ F
    · exact (hmF j₀ hj).le
    · exact hmO j₀ hj
  have hG : Nonempty (BiGraph (X i₀) (X j₀) K M (e i₀) (e j₀) (j₀ ∈ F)) := by
    by_cases hMt : M = ⊤
    · subst hMt
      exact graph_inf hK hlarge₁ (e i₀) (he i₀) (e j₀) (he j₀) (hmF i₀ hi₀) (j₀ ∈ F)
        (fun hj => hmF j₀ hj)
    · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 hMt
      exact graph_fin hK hlarge₀ hlarge₁ (e i₀) (he i₀) (e j₀) (he j₀) m (by exact_mod_cast hM)
        (hmF i₀ hi₀) hmB (j₀ ∈ F) (fun hj => hmF j₀ hj)
  obtain ⟨G⟩ := hG
  have hg : ∀ i, ∃ g : ℕ → X i × ℕ,
      Set.BijOn g {n : ℕ | (n : ℕ∞) < mass (e i)} (stubs (e i)) := fun i =>
    let ⟨g, hg, _⟩ := exists_stub_enum (e i) (he i)
    ⟨g, hg⟩
  choose g hgb using hg
  let t : ℕ → ∀ i, X i := fun n =>
    Function.update (Function.update (fun i => (g i n).1) i₀ (G.L n)) j₀ (G.R n)
  have ht₀ : ∀ n, t n i₀ = G.L n := fun n => by
    simp only [t, Function.update_of_ne hj₀.symm, Function.update_self]
  have ht₁ : ∀ n, t n j₀ = G.R n := fun n => by simp only [t, Function.update_self]
  have htO : ∀ n i, i ≠ i₀ → i ≠ j₀ → t n i = (g i n).1 := fun n i h0 h1 => by
    simp only [t, Function.update_of_ne h1, Function.update_of_ne h0]
  set E : Set ℕ := {n : ℕ | (n : ℕ∞) < M} with hE
  have hinj : Set.InjOn t E := by
    intro n hn n' hn' h
    have h0 := congrFun h i₀
    have h1 := congrFun h j₀
    rw [ht₀, ht₀] at h0
    rw [ht₁, ht₁] at h1
    exact G.simple n n' hn hn' h0 h1
  have hdeg : ∀ i v, rdeg (t '' E) i v = {n | n ∈ E ∧ t n i = v}.encard := by
    intro i v
    have : {s | s ∈ t '' E ∧ s i = v} = t '' {n | n ∈ E ∧ t n i = v} := by
      ext s
      constructor
      · rintro ⟨⟨n, hn, rfl⟩, hv⟩
        exact ⟨n, ⟨hn, hv⟩, rfl⟩
      · rintro ⟨n, ⟨hn, hv⟩, rfl⟩
        exact ⟨⟨n, hn, rfl⟩, hv⟩
    have hinj' : Set.InjOn t {n | n ∈ E ∧ t n i = v} := hinj.mono fun n hn => hn.1
    rw [rdeg, this, hinj'.encard_image]
  -- tuples outside the red set
  have hout : ∀ s : ∀ i, X i, (∀ n ∈ E, ¬ (G.L n = s i₀ ∧ G.R n = s j₀)) → s ∉ t '' E := by
    rintro s hs ⟨n, hn, rfl⟩
    exact hs n hn ⟨(ht₀ n).symm, (ht₁ n).symm⟩
  let base : ∀ i, X i := fun i => Classical.arbitrary (X i)
  let ext : X i₀ → X j₀ → ∀ i, X i := fun x y =>
    Function.update (Function.update base i₀ x) j₀ y
  have hext₀ : ∀ x y, ext x y i₀ = x := fun x y => by
    simp only [ext, Function.update_of_ne hj₀.symm, Function.update_self]
  have hext₁ : ∀ x y, ext x y j₀ = y := fun x y => by simp only [ext, Function.update_self]
  refine ⟨t '' E, hinj.encard_image.trans (encard_setOf_lt M), fun i hi v => ?_,
    fun i hi v => ?_, fun i v => ?_⟩
  · rw [hdeg]
    by_cases h0 : i = i₀
    · subst h0
      have : {n | n ∈ E ∧ t n i = v} = {n : ℕ | (n : ℕ∞) < M ∧ G.L n = v} := by
        ext n; simp only [Set.mem_setOf_eq, ht₀, hE]
      rw [this, G.degL v]
    · by_cases h1 : i = j₀
      · subst h1
        have : {n | n ∈ E ∧ t n i = v} = {n : ℕ | (n : ℕ∞) < M ∧ G.R n = v} := by
          ext n; simp only [Set.mem_setOf_eq, ht₁, hE]
        rw [this, G.degRex hi v]
      · have : {n | n ∈ E ∧ t n i = v} =
            {n | n ∈ {n : ℕ | (n : ℕ∞) < mass (e i)} ∧ (g i n).1 = v} := by
          ext n; simp only [Set.mem_setOf_eq, htO n i h0 h1, hE, hmF i hi]
        rw [this, encard_fiber (hgb i) v]
  · rw [hdeg]
    by_cases h0 : i = i₀
    · exact absurd (h0 ▸ hi₀) hi
    · by_cases h1 : i = j₀
      · subst h1
        have : {n | n ∈ E ∧ t n i = v} = {n : ℕ | (n : ℕ∞) < M ∧ G.R n = v} := by
          ext n; simp only [Set.mem_setOf_eq, ht₁, hE]
        rw [this]
        exact G.degR v
      · rw [← encard_fiber (hgb i) v]
        refine Set.encard_le_encard ?_
        intro n hn
        refine ⟨lt_of_lt_of_le hn.1 (hmO i hi), ?_⟩
        rw [htO n i h0 h1]
        exact hn.2
  · by_cases h0 : i = i₀
    · subst h0
      obtain ⟨Y, hY, hYK⟩ := Set.exists_subset_encard_eq (G.blueL v)
      have hinjY : Set.InjOn (fun y => ext v y) Y := fun y _ y' _ h => by
        have := congrFun h j₀
        simpa only [hext₁] using this
      rw [← hYK, ← hinjY.encard_image]
      refine Set.encard_le_encard ?_
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨hout _ fun n hn h => hY hy n hn ?_, hext₀ v y⟩
      simp only [hext₀, hext₁] at h
      exact h
    · by_cases h1 : i = j₀
      · subst h1
        obtain ⟨Y, hY, hYK⟩ := Set.exists_subset_encard_eq (G.blueR v)
        have hinjY : Set.InjOn (fun x => ext x v) Y := fun x _ x' _ h => by
          have := congrFun h i₀
          simpa only [hext₀] using this
        rw [← hYK, ← hinjY.encard_image]
        refine Set.encard_le_encard ?_
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨hout _ fun n hn h => hY hx n hn ?_, hext₁ x v⟩
        simp only [hext₀, hext₁] at h
        exact h
      · obtain ⟨Y, hY, hYK⟩ := Set.exists_subset_encard_eq (G.blueL (base i₀))
        let f : X j₀ → ∀ i, X i := fun y => Function.update (ext (base i₀) y) i v
        have hf₀ : ∀ y, f y i₀ = base i₀ := fun y => by
          simp only [f, Function.update_of_ne (Ne.symm h0), hext₀]
        have hf₁ : ∀ y, f y j₀ = y := fun y => by
          simp only [f, Function.update_of_ne (Ne.symm h1), hext₁]
        have hfi : ∀ y, f y i = v := fun y => by simp only [f, Function.update_self]
        have hinjY : Set.InjOn f Y := fun y _ y' _ h => by
          have := congrFun h j₀
          rwa [hf₁, hf₁] at this
        rw [← hYK, ← hinjY.encard_image]
        refine Set.encard_le_encard ?_
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨hout _ fun n hn h => hY hy n hn ?_, hfi y⟩
        simp only [hf₀, hf₁] at h
        exact h

end Lemma

end Count

end PBML

end OpenProblems
