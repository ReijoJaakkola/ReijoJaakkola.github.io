import OpenProblems.DescGraph.Count
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# 014: the upper bound by block decomposition

*Description complexity beyond graphs*, Theorem `new:polycomp`, first sentence: every `n`-element
structure over a finite relational vocabulary of maximum arity `r ≥ 2` has a first-order sentence
defining it up to isomorphism among all structures, of size `O(n^r / log n)`. The graph case is the
first claim of the Theorem of Section "A uniform upper bound and the typical lower bound" of
*Graph description complexity* (`OpenProblems.DescGraph.Graph`).

**Naming** (`named`). The sentence is
`∃a₀ ⋯ ∃a_{n-1} (cover ∧ distinct ∧ ⋀_R ∀x̄ (R(x̄) ↔ ψ_R(x̄)))`, where `a_i` is the variable `i` and
the coordinates `x_j` are the variables `n + j`.
* `cover` is `∀x ⋁_i x = a_i`.
* `distinct` is the bit-partition condition of the manuscript: for each bit position
  `j ≤ ⌊log₂ n⌋`, no element is named both by an index with bit `j` zero and by one with bit `j`
  one. It has size `O(n log n)` and holds exactly when the names are pairwise distinct.
* The biconditional is written in negation normal form with the dual `neg ψ_R`, so its size is
  `2|ψ_R| + O(arity)`.

`named_defines` is the general principle. If each `ψ_R` holds, under an injective naming, exactly
at the named tuples of `R`, the sentence defines the structure among all structures with a
non-empty domain. The circuit theorem reuses it (`OpenProblems.DescGraph.Circuit`).

**Blocks** (`blockFml`). For a relation of arity `k ≥ 2` the first coordinate is the row and the
others form the column. The rows are cut into blocks `B_t = {i : ⌊i/b⌋ = t}` of size at most
`b = max 1 ⌊⌊log₂ n⌋/2⌋`. For `S ⊆ B_t`, `Y_{t,S}` is the set of columns whose pattern on `B_t` is
`S`. `R(x̄)` is expressed as
`⋁_t ⋁_{S ⊆ B_t} [(⋁_{i∈S} x₀ = a_i) ∧ ⋁_{c ∈ Y_{t,S}} ⋀_{j≠0} x_j = a_{c_j}]`,
exactly as in the manuscript. Relations of arity at most one are listed (`listFml`).

**Size** (`polycomp_upper`): for `n ≥ 2`,
`|φ| · (⌊log₂ n⌋ + 1) ≤ upperConst τ r · n^r`, with `upperConst τ r = 32 + σ (21 r + 210)` and `σ`
the number of symbols. Since `⌊log₂ n⌋ + 1 > log₂ n`, this gives `|φ| ≤ upperConst τ r · n^r / log₂ n`.
-/

universe u

namespace OpenProblems

open Dissertation FO

namespace DescGraph

variable {τ : Vocab}

/-! ### Naming -/

/-- `∀x ⋁_{i<n} x = a_i`, with `x` the variable `n` and `a_i` the variable `i`. -/
noncomputable def cover (n : ℕ) : Fml τ := .all n (orF Finset.univ fun i : Fin n => .eq n i)

/-- The indices `i < n` with bit `j` equal to one (`b = true`) or zero (`b = false`). -/
def bitNames (n j : ℕ) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => Nat.testBit i j = b

/-- The names are pairwise distinct: for each bit position `j ≤ ⌊log₂ n⌋`, every `x` differs from
all names with bit `j` one or from all names with bit `j` zero. -/
noncomputable def distinct (n : ℕ) : Fml τ :=
  andF (Finset.range (Nat.log 2 n + 1)) fun j =>
    .all n (.or (andF (bitNames n j true) fun i => .neq n i)
      (andF (bitNames n j false) fun i => .neq n i))

/-- `∀x₀ ⋯ ∀x_{k-1} ((¬R(x̄) ∨ ψ) ∧ (R(x̄) ∨ ¬ψ))`, with `x_j` the variable `n + j` and `¬ψ` the
dual of `ψ`. -/
def bicond (n : ℕ) (R : τ.Sym) (ψ : Fml τ) : Fml τ :=
  alls n (τ.arity R)
    (.and (.or (.nrel R fun j => n + j) ψ) (.or (.rel R fun j => n + j) (neg ψ)))

/-- `∃a₀ ⋯ ∃a_{n-1} (cover ∧ distinct ∧ ⋀_R ∀x̄ (R(x̄) ↔ ψ_R))`. -/
noncomputable def named [Fintype τ.Sym] (n : ℕ) (ψ : τ.Sym → Fml τ) : Fml τ :=
  exs 0 n (.and (cover n) (.and (distinct n) (andF Finset.univ fun R => bicond n R (ψ R))))

section NamingSemantics

variable {B : Type u} {J : τ.Interp B}

theorem holds_cover {n : ℕ} {t : ℕ → B} :
    (cover n : Fml τ).Holds J t ↔ ∀ b : B, ∃ i : Fin n, b = t i := by
  simp only [cover, Fml.Holds, holds_orF, Finset.mem_univ, true_and]
  refine forall_congr' fun b => exists_congr fun i => ?_
  have hi : (i : ℕ) ≠ n := ne_of_lt i.isLt
  simp [Function.update_of_ne hi]

theorem exists_testBit_ne {n : ℕ} {i i' : Fin n} (h : i ≠ i') :
    ∃ j < Nat.log 2 n + 1, Nat.testBit i j ≠ Nat.testBit i' j := by
  by_contra hno
  push Not at hno
  apply h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < Nat.log 2 n + 1
  · exact hno j hj
  · have hp : n ≤ 2 ^ j :=
      le_trans (Nat.lt_pow_succ_log_self (by norm_num) n).le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le i.isLt hp),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le i'.isLt hp)]

theorem holds_distinct {n : ℕ} {t : ℕ → B} :
    (distinct n : Fml τ).Holds J t ↔ ∀ i i' : Fin n, t i = t i' → i = i' := by
  have hne : ∀ (i : Fin n) (x : B), Function.update t n x (i : ℕ) = t i := fun i x =>
    Function.update_of_ne (ne_of_lt i.isLt) _ _
  simp only [distinct, holds_andF, Finset.mem_range, Fml.Holds, bitNames, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.update_self, hne]
  constructor
  · intro h i i' hii'
    by_contra hne'
    obtain ⟨j, hj, hbit⟩ := exists_testBit_ne hne'
    rcases h j hj (t i) with h1 | h1
    · cases hb : Nat.testBit i j
      · have hb' : Nat.testBit i' j = true := by
          rw [hb] at hbit; cases h' : Nat.testBit i' j <;> simp_all
        exact h1 i' hb' hii'
      · exact h1 i hb rfl
    · cases hb : Nat.testBit i j
      · exact h1 i hb rfl
      · have hb' : Nat.testBit i' j = false := by
          rw [hb] at hbit; cases h' : Nat.testBit i' j <;> simp_all
        exact h1 i' hb' hii'
  · intro h j _ x
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨i, hi, hxi⟩, ⟨i', hi', hxi'⟩⟩ := hboth
    have := h i i' (hxi.symm.trans hxi')
    subst this
    rw [hi] at hi'
    exact Bool.noConfusion hi'

theorem holds_bicond {n : ℕ} {R : τ.Sym} {ψ : Fml τ} {t : ℕ → B} :
    (bicond n R ψ).Holds J t ↔ ∀ t' : ℕ → B, (∀ z, (z < n ∨ n + τ.arity R ≤ z) → t' z = t z) →
      (J R (fun j : Fin (τ.arity R) => t' (n + j)) ↔ ψ.Holds J t') := by
  rw [bicond, holds_alls]
  refine forall_congr' fun t' => forall_congr' fun _ => ?_
  simp only [Fml.Holds, holds_neg]
  have : (t' ∘ fun j : Fin (τ.arity R) => n + (j : ℕ)) =
      fun j : Fin (τ.arity R) => t' (n + j) := rfl
  rw [this]
  tauto

end NamingSemantics

theorem free_cover {n z : ℕ} (h : (cover n : Fml τ).Free z) : z < n := by
  simp only [cover, Fml.Free] at h
  obtain ⟨hz, h⟩ := h
  obtain ⟨i, -, h⟩ := free_orF h
  simp only [Fml.Free] at h
  have := i.isLt
  omega

theorem free_distinct {n z : ℕ} (h : (distinct n : Fml τ).Free z) : z < n := by
  obtain ⟨j, -, h⟩ := free_andF h
  simp only [Fml.Free] at h
  obtain ⟨hz, h | h⟩ := h
  · obtain ⟨i, -, h⟩ := free_andF h
    simp only [Fml.Free] at h
    have := i.isLt
    omega
  · obtain ⟨i, -, h⟩ := free_andF h
    simp only [Fml.Free] at h
    have := i.isLt
    omega

theorem free_bicond {n z : ℕ} {R : τ.Sym} {ψ : Fml τ} (hψ : ∀ z, ψ.Free z → z < n + τ.arity R)
    (h : (bicond n R ψ).Free z) : z < n := by
  obtain ⟨hz, h⟩ := free_alls _ n (τ.arity R) z h
  simp only [Fml.Free, free_neg] at h
  rcases h with (⟨j, hj⟩ | h) | (⟨j, hj⟩ | h)
  · have := j.isLt; omega
  · have := hψ z h; omega
  · have := j.isLt; omega
  · have := hψ z h; omega

theorem named_isSentence [Fintype τ.Sym] {n : ℕ} {ψ : τ.Sym → Fml τ}
    (hfree : ∀ R z, (ψ R).Free z → z < n + τ.arity R) : (named n ψ).IsSentence := by
  intro z h
  obtain ⟨hz, h⟩ := free_exs _ 0 n z h
  have hz : n ≤ z := by omega
  simp only [Fml.Free] at h
  rcases h with h | h | h
  · have := free_cover h; omega
  · have := free_distinct h; omega
  · obtain ⟨R, -, h⟩ := free_andF h
    have := free_bicond (hfree R) h
    omega

/-- **The naming principle.** Suppose that each `ψ_R` has its free variables among the names
`a_0, …, a_{n-1}` and the coordinates `x_0, …, x_{k-1}`, and that under an injective naming `e` it
holds at the coordinates `e(ī)` exactly when `ī ∈ I(R)`. Then `named n ψ` defines `(Fin n, I)` up
to isomorphism among all structures with a non-empty domain. -/
theorem named_defines [Fintype τ.Sym] {n : ℕ} (I : τ.Interp (Fin n)) (ψ : τ.Sym → Fml τ)
    (hfree : ∀ R z, (ψ R).Free z → z < n + τ.arity R)
    (hψ : ∀ (B : Type) (J : τ.Interp B) (e : Fin n → B), Function.Injective e →
      ∀ (R : τ.Sym) (t : ℕ → B) (ī : Fin (τ.arity R) → Fin n), (∀ i : Fin n, t i = e i) →
        (∀ j : Fin (τ.arity R), t (n + j) = e (ī j)) → ((ψ R).Holds J t ↔ I R ī)) :
    DefinesAmongAll (named n ψ) I := by
  refine ⟨named_isSentence hfree, fun B hB J => ?_⟩
  constructor
  · intro hm
    obtain ⟨b₀⟩ := hB
    have h := hm fun _ => b₀
    rw [named, holds_exs] at h
    obtain ⟨t, -, h⟩ := h
    simp only [Fml.Holds] at h
    obtain ⟨hcov, hdis, hdesc⟩ := h
    rw [holds_cover] at hcov
    rw [holds_distinct] at hdis
    rw [holds_andF] at hdesc
    let e : Fin n → B := fun i => t i
    have hinj : Function.Injective e := fun i i' h => hdis i i' h
    have hsurj : Function.Surjective e := fun b => by
      obtain ⟨i, hi⟩ := hcov b
      exact ⟨i, hi.symm⟩
    have key : ∀ (R : τ.Sym) (ī : Fin (τ.arity R) → Fin n), J R (e ∘ ī) ↔ I R ī := by
      intro R ī
      have hR := holds_bicond.1 (hdesc R (Finset.mem_univ R))
      let t' : ℕ → B := fun z =>
        if h : n ≤ z ∧ z < n + τ.arity R then e (ī ⟨z - n, by omega⟩) else t z
      have ht'1 : ∀ z, (z < n ∨ n + τ.arity R ≤ z) → t' z = t z := by
        intro z hz
        simp only [t']
        rw [dite_eq_right (by omega)]
      have ht'2 : ∀ j : Fin (τ.arity R), t' (n + j) = e (ī j) := by
        intro j
        simp only [t']
        rw [dite_eq_left (by have := j.isLt; omega)]
        congr 2
        ext
        simp
      have ht'3 : ∀ i : Fin n, t' i = e i := by
        intro i
        rw [ht'1 i (Or.inl i.isLt)]
      have h1 := hR t' ht'1
      have h2 : (fun j : Fin (τ.arity R) => t' (n + j)) = e ∘ ī := funext ht'2
      rw [h2] at h1
      rw [h1]
      exact hψ B J e hinj R t' ī ht'3 ht'2
    let f : Fin n ≃ B := Equiv.ofBijective e ⟨hinj, hsurj⟩
    refine ⟨⟨f.symm, fun R v => ?_⟩⟩
    have hv : v = e ∘ (f.symm ∘ v) := by
      funext j
      simp only [Function.comp]
      exact (Equiv.ofBijective_apply_symm_apply e ⟨hinj, hsurj⟩ (v j)).symm
    conv_lhs => rw [hv]
    exact key R _
  · rintro ⟨f⟩ s
    rw [named, holds_exs]
    let t : ℕ → B := fun z => if h : z < n then f.toEquiv.symm ⟨z, h⟩ else s z
    have ht : ∀ i : Fin n, t i = f.toEquiv.symm i := by
      intro i
      simp only [t, dite_eq_left i.isLt]
    refine ⟨t, fun z hz => ?_, ?_⟩
    · simp only [t]
      rw [dite_eq_right (by omega)]
    simp only [Fml.Holds]
    refine ⟨?_, ?_, ?_⟩
    · rw [holds_cover]
      intro b
      exact ⟨f.toEquiv b, by rw [ht]; simp⟩
    · rw [holds_distinct]
      intro i i' h
      rw [ht, ht] at h
      exact f.toEquiv.symm.injective h
    · rw [holds_andF]
      intro R _
      rw [holds_bicond]
      intro t' ht'
      let ī : Fin (τ.arity R) → Fin n := fun j => f.toEquiv (t' (n + j))
      have h1 : ∀ i : Fin n, t' i = f.toEquiv.symm i := by
        intro i
        rw [ht' i (Or.inl i.isLt), ht]
      have h2 : ∀ j : Fin (τ.arity R), t' (n + j) = f.toEquiv.symm (ī j) := by
        intro j
        simp [ī]
      rw [hψ B J f.toEquiv.symm f.toEquiv.symm.injective R t' ī h1 h2, f.map_rel R]
      rfl

/-! ### Formulas over the names -/

/-- `x̄ ∈ P` by listing the tuples of `P`: `⋁_{ī ∈ P} ⋀_j x_j = a_{ī_j}`. -/
noncomputable def listFml (n k : ℕ) (P : (Fin k → Fin n) → Prop) : Fml τ := by
  classical
  exact orF (Finset.univ.filter P) fun ī => andF Finset.univ fun j : Fin k => .eq (n + j) (ī j)

section Rows

/-- Block `t` of the rows: the indices `i` with `⌊i / b⌋ = t`. -/
def block (n b t : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) / b = t

/-- The blocks that occur. -/
def blocks (n b : ℕ) : Finset ℕ := Finset.univ.image fun i : Fin n => (i : ℕ) / b

/-- The columns of a relation of arity `k`: values for the coordinates other than the first. -/
abbrev Col (n k : ℕ) := {j : Fin k // (j : ℕ) ≠ 0} → Fin n

/-- The tuple with first coordinate `i` and the other coordinates `c`. -/
def join {n k : ℕ} (i : Fin n) (c : Col n k) : Fin k → Fin n :=
  fun j => if h : (j : ℕ) = 0 then i else c ⟨j, h⟩

/-- The column of a tuple. -/
def col {n k : ℕ} (ī : Fin k → Fin n) : Col n k := fun j => ī j.1

theorem join_col {n k : ℕ} (hk : 0 < k) (ī : Fin k → Fin n) : join (ī ⟨0, hk⟩) (col ī) = ī := by
  funext j
  by_cases h : (j : ℕ) = 0
  · have : j = ⟨0, hk⟩ := Fin.ext h
    subst this
    simp [join]
  · simp [join, col, h]

end Rows

open Classical in
/-- The pattern of the column `c` on block `t`: the rows `i ∈ B_t` with `join i c ∈ P`. -/
noncomputable def pattern {n k : ℕ} (P : (Fin k → Fin n) → Prop) (b t : ℕ) (c : Col n k) :
    Finset (Fin n) :=
  (block n b t).filter fun i => P (join i c)

open Classical in
/-- `Y_{t,S}`: the columns whose pattern on block `t` is `S`. -/
noncomputable def colClass {n k : ℕ} (P : (Fin k → Fin n) → Prop) (b t : ℕ) (S : Finset (Fin n)) :
    Finset (Col n k) :=
  Finset.univ.filter fun c => pattern P b t c = S

/-- `⋀_{j≠0} x_j = a_{c_j}`: the coordinates other than the first form the column `c`. -/
noncomputable def colTest (n k : ℕ) (c : Col n k) : Fml τ :=
  andF Finset.univ fun j : {j : Fin k // (j : ℕ) ≠ 0} => .eq (n + j.1) (c j)

/-- `(⋁_{i∈S} x₀ = a_i) ∧ ⋁_{c ∈ Y_{t,S}} colTest c`. -/
noncomputable def piece (n b k : ℕ) (P : (Fin k → Fin n) → Prop) (t : ℕ) (S : Finset (Fin n)) :
    Fml τ :=
  .and (orF S fun i => .eq n i) (orF (colClass P b t S) (colTest n k))

/-- The part of the block formula for block `t`: `⋁_{S ⊆ B_t} piece t S`. -/
noncomputable def inner (n b k : ℕ) (P : (Fin k → Fin n) → Prop) (t : ℕ) : Fml τ :=
  orF (block n b t).powerset (piece n b k P t)

/-- The block formula of the manuscript, for a relation `P` of arity `k ≥ 1`:
`⋁_t ⋁_{S ⊆ B_t} [(⋁_{i∈S} x₀ = a_i) ∧ ⋁_{c ∈ Y_{t,S}} ⋀_{j≠0} x_j = a_{c_j}]`. -/
noncomputable def blockFml (n b k : ℕ) (P : (Fin k → Fin n) → Prop) : Fml τ :=
  orF (blocks n b) (inner n b k P)

section FormulaSemantics

variable {B : Type u} {J : τ.Interp B}

theorem holds_listFml {n k : ℕ} {P : (Fin k → Fin n) → Prop} {e : Fin n → B}
    (he : Function.Injective e) {t : ℕ → B} {ī : Fin k → Fin n} (ht : ∀ i : Fin n, t i = e i)
    (htx : ∀ j : Fin k, t (n + j) = e (ī j)) : (listFml n k P : Fml τ).Holds J t ↔ P ī := by
  classical
  simp only [listFml, holds_orF, holds_andF, Finset.mem_filter, Finset.mem_univ, true_and,
    true_implies, Fml.Holds, htx, ht]
  constructor
  · rintro ⟨c, hc, h⟩
    have : c = ī := funext fun j => (he (h j)).symm
    rwa [← this]
  · intro h
    exact ⟨ī, h, fun j => rfl⟩

theorem holds_blockFml {n b k : ℕ} (hk : 0 < k) {P : (Fin k → Fin n) → Prop}
    {e : Fin n → B} (he : Function.Injective e) {t : ℕ → B} {ī : Fin k → Fin n}
    (ht : ∀ i : Fin n, t i = e i) (htx : ∀ j : Fin k, t (n + j) = e (ī j)) :
    (blockFml n b k P : Fml τ).Holds J t ↔ P ī := by
  classical
  have h0 : t n = e (ī ⟨0, hk⟩) := by simpa using htx ⟨0, hk⟩
  simp only [blockFml, inner, piece, colTest, holds_orF, Fml.Holds, holds_andF, Finset.mem_univ,
    true_implies, Finset.mem_powerset, h0, ht]
  simp only [htx]
  constructor
  · rintro ⟨t₀, -, S, hS, ⟨i, hi, hie⟩, c, hc, hcol⟩
    have hi' : ī ⟨0, hk⟩ = i := he hie
    have hc' : c = col ī := funext fun j => (he (hcol j)).symm
    simp only [colClass, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [← hc, hc'] at hi
    simp only [pattern, Finset.mem_filter] at hi
    rw [← hi', join_col hk] at hi
    exact hi.2
  · intro h
    let i₀ := ī ⟨0, hk⟩
    refine ⟨(i₀ : ℕ) / b, Finset.mem_image.2 ⟨i₀, Finset.mem_univ _, rfl⟩,
      pattern P b ((i₀ : ℕ) / b) (col ī), Finset.filter_subset _ _, ⟨i₀, ?_, rfl⟩, col ī,
      ?_, fun j => rfl⟩
    · rw [pattern, Finset.mem_filter, join_col hk]
      exact ⟨by simp [block], h⟩
    · simp [colClass]

end FormulaSemantics

theorem free_listFml {n k z : ℕ} {P : (Fin k → Fin n) → Prop}
    (h : (listFml n k P : Fml τ).Free z) : z < n + k := by
  classical
  simp only [listFml] at h
  obtain ⟨c, -, h⟩ := free_orF h
  obtain ⟨j, -, h⟩ := free_andF h
  simp only [Fml.Free] at h
  have := j.isLt
  have := (c j).isLt
  omega

theorem free_blockFml {n b k z : ℕ} (hk : 0 < k) {P : (Fin k → Fin n) → Prop}
    (h : (blockFml n b k P : Fml τ).Free z) : z < n + k := by
  obtain ⟨t, -, h⟩ := free_orF h
  obtain ⟨S, -, h⟩ := free_orF h
  simp only [piece, Fml.Free] at h
  rcases h with h | h
  · obtain ⟨i, -, h⟩ := free_orF h
    simp only [Fml.Free] at h
    have := i.isLt
    omega
  · obtain ⟨c, -, h⟩ := free_orF h
    obtain ⟨j, -, h⟩ := free_andF h
    simp only [Fml.Free] at h
    have := j.1.isLt
    have := (c j).isLt
    omega

/-! ### Sizes -/

theorem size_orF_const {α : Type*} (s : Finset α) (f : α → Fml τ) {c : ℕ}
    (h : ∀ a ∈ s, (f a).size = c) : (orF s f).size = s.card * (c + 1) + 2 := by
  rw [size_orF, Finset.sum_congr rfl fun a ha => by rw [h a ha], Finset.sum_const, smul_eq_mul]

theorem size_andF_const {α : Type*} (s : Finset α) (f : α → Fml τ) {c : ℕ}
    (h : ∀ a ∈ s, (f a).size = c) : (andF s f).size = s.card * (c + 1) + 2 := by
  rw [size_andF, Finset.sum_congr rfl fun a ha => by rw [h a ha], Finset.sum_const, smul_eq_mul]

theorem size_cover (n : ℕ) : (cover n : Fml τ).size = 2 * n + 3 := by
  rw [cover, Fml.size, size_orF_const _ _ (c := 1) (fun _ _ => rfl), Finset.card_univ,
    Fintype.card_fin]
  ring

theorem card_bitNames (n j : ℕ) : (bitNames n j true).card + (bitNames n j false).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => Nat.testBit i j = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem size_distinct (n : ℕ) :
    (distinct n : Fml τ).size = (Nat.log 2 n + 1) * (2 * n + 7) + 2 := by
  rw [distinct, size_andF_const _ _ (c := 2 * n + 6)]
  · rw [Finset.card_range]
  · intro j _
    simp only [Fml.size]
    rw [size_andF_const _ _ (c := 1) (fun _ _ => rfl),
      size_andF_const _ _ (c := 1) (fun _ _ => rfl)]
    have := card_bitNames n j
    omega

theorem size_bicond (n : ℕ) (R : τ.Sym) (ψ : Fml τ) :
    (bicond n R ψ).size = 2 * ψ.size + τ.arity R + 5 := by
  simp only [bicond, size_alls, Fml.size, size_neg]
  ring

theorem size_named [Fintype τ.Sym] (n : ℕ) (ψ : τ.Sym → Fml τ) :
    (named n ψ).size = 3 * n + 9 + (Nat.log 2 n + 1) * (2 * n + 7) +
      ∑ R, (2 * (ψ R).size + τ.arity R + 6) := by
  have hs : ∑ R, ((bicond n R (ψ R)).size + 1) = ∑ R, (2 * (ψ R).size + τ.arity R + 6) :=
    Finset.sum_congr rfl fun R _ => by rw [size_bicond]
  simp only [named, size_exs, Fml.size, size_cover, size_distinct, size_andF, hs]
  ring

theorem size_listFml_le (n k : ℕ) (P : (Fin k → Fin n) → Prop) :
    (listFml n k P : Fml τ).size ≤ n ^ k * (2 * k + 3) + 2 := by
  classical
  unfold listFml
  rw [size_orF_const _ _ (c := 2 * k + 2)]
  · calc _ * (2 * k + 2 + 1) + 2 ≤ n ^ k * (2 * k + 2 + 1) + 2 := by
          gcongr
          exact (Finset.card_le_univ _).trans (by simp)
      _ = n ^ k * (2 * k + 3) + 2 := by ring
  · intro c _
    rw [size_andF_const _ _ (c := 1) (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
    ring

theorem card_block_le {n b t : ℕ} (hb : 0 < b) : (block n b t).card ≤ b := by
  calc (block n b t).card ≤ (Finset.range b).card := by
        refine Finset.card_le_card_of_injOn (fun i => (i : ℕ) % b) ?_ ?_
        · intro i _
          simp [Nat.mod_lt _ hb]
        · intro i hi i' hi' h
          simp only [block, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hi hi'
          apply Fin.ext
          have h1 := Nat.div_add_mod (i : ℕ) b
          have h2 := Nat.div_add_mod (i' : ℕ) b
          simp only at h
          rw [hi] at h1
          rw [hi'] at h2
          omega
    _ = b := Finset.card_range b

theorem card_blocks_le (n b : ℕ) : (blocks n b).card ≤ n / b + 1 := by
  calc (blocks n b).card ≤ (Finset.range (n / b + 1)).card := by
        apply Finset.card_le_card
        intro t ht
        simp only [blocks, Finset.mem_image, Finset.mem_univ, true_and] at ht
        obtain ⟨i, rfl⟩ := ht
        simp only [Finset.mem_range]
        have : (i : ℕ) / b ≤ n / b := Nat.div_le_div_right i.isLt.le
        omega
    _ = n / b + 1 := Finset.card_range _

theorem card_coords {k : ℕ} (hk : 0 < k) : Fintype.card {j : Fin k // (j : ℕ) ≠ 0} = k - 1 := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun j : Fin k => (j : ℕ) ≠ 0) = Finset.univ.erase ⟨0, hk⟩ := by
    ext j
    simp [Fin.ext_iff]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem card_col {n k : ℕ} (hk : 0 < k) : Fintype.card (Col n k) = n ^ (k - 1) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_coords hk]

theorem sum_card_colClass {n k : ℕ} (P : (Fin k → Fin n) → Prop) (b t : ℕ) :
    ∑ S ∈ (block n b t).powerset, (colClass P b t S).card = Fintype.card (Col n k) := by
  classical
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := pattern P b t) (t := (block n b t).powerset)]
  · refine Finset.sum_congr rfl fun S _ => ?_
    unfold colClass
    congr
  · intro c _
    simp only [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ _

theorem size_colTest {n k : ℕ} (hk : 0 < k) (c : Col n k) :
    (colTest n k c : Fml τ).size = 2 * k := by
  rw [colTest, size_andF_const _ _ (c := 1) (fun _ _ => rfl), Finset.card_univ, card_coords hk]
  have : 1 ≤ k := hk
  zify [this]
  ring

theorem size_piece {n b k : ℕ} (hk : 0 < k) (P : (Fin k → Fin n) → Prop) (t : ℕ)
    (S : Finset (Fin n)) :
    (piece n b k P t S : Fml τ).size = 2 * S.card + (2 * k + 1) * (colClass P b t S).card + 5 := by
  rw [piece, Fml.size, size_orF_const _ _ (c := 1) (fun _ _ => rfl),
    size_orF_const _ _ (c := 2 * k) (fun c _ => size_colTest hk c)]
  ring

theorem size_inner_le {n b k : ℕ} (hk : 0 < k) (hb : 0 < b) (P : (Fin k → Fin n) → Prop)
    (t : ℕ) :
    (inner n b k P t : Fml τ).size + 1 ≤ 2 ^ b * (2 * b + 6) + (2 * k + 1) * n ^ (k - 1) + 3 := by
  rw [inner, size_orF]
  have h1 : ∑ S ∈ (block n b t).powerset, ((piece n b k P t S : Fml τ).size + 1) =
      ∑ S ∈ (block n b t).powerset, (2 * S.card + 6) +
        (2 * k + 1) * ∑ S ∈ (block n b t).powerset, (colClass P b t S).card := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [size_piece hk]
    ring
  have h2 : ∑ S ∈ (block n b t).powerset, (2 * S.card + 6) ≤ 2 ^ b * (2 * b + 6) := by
    calc ∑ S ∈ (block n b t).powerset, (2 * S.card + 6)
        ≤ ∑ _S ∈ (block n b t).powerset, (2 * b + 6) := by
          apply Finset.sum_le_sum
          intro S hS
          have := Finset.card_le_card (Finset.mem_powerset.1 hS)
          have := card_block_le (n := n) (t := t) hb
          omega
      _ = 2 ^ (block n b t).card * (2 * b + 6) := by
          rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
      _ ≤ 2 ^ b * (2 * b + 6) := by
          gcongr
          exact card_block_le hb
  rw [h1, sum_card_colClass, card_col hk]
  linarith

theorem size_blockFml_le {n b k : ℕ} (hk : 0 < k) (hb : 0 < b) (P : (Fin k → Fin n) → Prop) :
    (blockFml n b k P : Fml τ).size ≤
      (n / b + 1) * (2 ^ b * (2 * b + 6) + (2 * k + 1) * n ^ (k - 1) + 3) + 2 := by
  rw [blockFml, size_orF]
  calc ∑ t ∈ blocks n b, ((inner n b k P t : Fml τ).size + 1) + 2
      ≤ ∑ _t ∈ blocks n b, (2 ^ b * (2 * b + 6) + (2 * k + 1) * n ^ (k - 1) + 3) + 2 := by
        exact Nat.add_le_add_right (Finset.sum_le_sum fun t _ => size_inner_le hk hb P t) 2
    _ = (blocks n b).card * (2 ^ b * (2 * b + 6) + (2 * k + 1) * n ^ (k - 1) + 3) + 2 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n / b + 1) * (2 ^ b * (2 * b + 6) + (2 * k + 1) * n ^ (k - 1) + 3) + 2 := by
        gcongr
        exact card_blocks_le n b

/-! ### The defining sentence -/

/-- The block size `b = max 1 ⌊⌊log₂ n⌋ / 2⌋`. -/
def bsize (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

theorem bsize_pos (n : ℕ) : 0 < bsize n := by
  unfold bsize
  omega

theorem log_succ_le_four_bsize (n : ℕ) : Nat.log 2 n + 1 ≤ 4 * bsize n := by
  unfold bsize
  omega

theorem four_pow_bsize_le {n : ℕ} (hn : 2 ≤ n) : 4 ^ bsize n ≤ 2 * n := by
  unfold bsize
  rcases le_or_gt (Nat.log 2 n / 2) 1 with h | h
  · rw [max_eq_left h]
    omega
  · rw [max_eq_right h.le]
    calc 4 ^ (Nat.log 2 n / 2) = 2 ^ (2 * (Nat.log 2 n / 2)) := by
          rw [pow_mul]
          norm_num
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
      _ ≤ 2 * n := by omega

theorem log_succ_le_self {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 n + 1 ≤ n :=
  le_trans (Nat.lt_two_pow_self (n := Nat.log 2 n)) (Nat.pow_log_le_self 2 (by omega))

open Classical in
/-- `ψ_R`: the block formula for a relation of arity at least two, the list of its tuples
otherwise. -/
noncomputable def relFml (n : ℕ) (I : τ.Interp (Fin n)) (R : τ.Sym) : Fml τ :=
  if 2 ≤ τ.arity R then blockFml n (bsize n) (τ.arity R) (I R)
  else listFml n (τ.arity R) (I R)

/-- The defining sentence of `(Fin n, I)`. -/
noncomputable def descSentence [Fintype τ.Sym] (n : ℕ) (I : τ.Interp (Fin n)) : Fml τ :=
  named n (relFml n I)

/-- The sentence `descSentence n I` defines `(Fin n, I)` up to isomorphism among all structures
with a non-empty domain. -/
theorem descSentence_defines [Fintype τ.Sym] {n : ℕ} (I : τ.Interp (Fin n)) :
    DefinesAmongAll (descSentence n I) I := by
  apply named_defines
  · intro R z h
    unfold relFml at h
    split_ifs at h with h2
    · exact free_blockFml (by omega) h
    · exact free_listFml h
  · intro B J e he R t ī ht htx
    unfold relFml
    split_ifs with h2
    · exact holds_blockFml (by omega) he ht htx
    · exact holds_listFml he ht htx

/-- Every finite structure over a finite vocabulary has a defining sentence. -/
theorem exists_definesAmongAll [Fintype τ.Sym] {n : ℕ} (I : τ.Interp (Fin n)) :
    ∃ φ : Fml τ, DefinesAmongAll φ I :=
  ⟨_, descSentence_defines I⟩

theorem size_relFml_le {r n : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r) (hn : 2 ≤ n)
    (I : τ.Interp (Fin n)) (R : τ.Sym) :
    (2 * (relFml n I R).size + τ.arity R + 6) * (Nat.log 2 n + 1) ≤ (21 * r + 210) * n ^ r := by
  set ℓ := Nat.log 2 n with hℓ
  have hℓn : ℓ + 1 ≤ n := log_succ_le_self (by omega)
  have hk := har R
  have hn2r : n ^ 2 ≤ n ^ r := Nat.pow_le_pow_right (by omega) hr
  have hn1r : n ≤ n ^ r := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  unfold relFml
  split_ifs with h2
  · set k := τ.arity R with hkdef
    set b := bsize n with hbdef
    set F := (blockFml n b k (I R) : Fml τ).size with hF
    have hb : 0 < b := bsize_pos n
    have hsz : F ≤ (n / b + 1) * (2 ^ b * (2 * b + 6) + (2 * k + 1) * n ^ (k - 1) + 3) + 2 :=
      size_blockFml_le (by omega) hb (I R)
    have hℓb : ℓ + 1 ≤ 4 * b := log_succ_le_four_bsize n
    have h4b : 4 ^ b ≤ 2 * n := four_pow_bsize_le hn
    have hbb : 2 ^ b * (2 * b + 6) ≤ 16 * n := by
      have h1 : b < 2 ^ b := Nat.lt_two_pow_self
      have h2 : 2 ^ b * 2 ^ b = 4 ^ b := by
        rw [← mul_pow]
        norm_num
      nlinarith
    have hblk : (n / b + 1) * (ℓ + 1) ≤ 5 * n := by
      have h1 : n / b * (ℓ + 1) ≤ n / b * (4 * b) := Nat.mul_le_mul_left _ hℓb
      have h2 : n / b * b ≤ n := Nat.div_mul_le_self n b
      nlinarith
    have hnk : n ^ (k - 1) * n = n ^ k := by
      rw [← pow_succ]
      congr 1
      omega
    have hkr : n ^ k ≤ n ^ r := Nat.pow_le_pow_right (by omega) hk
    set Y := 2 ^ b * (2 * b + 6) + (2 * k + 1) * n ^ (k - 1) + 3 with hY
    have e1 : (2 * F + k + 6) * (ℓ + 1) ≤ 2 * Y * ((n / b + 1) * (ℓ + 1)) + (k + 10) * (ℓ + 1) := by
      calc (2 * F + k + 6) * (ℓ + 1) ≤ (2 * ((n / b + 1) * Y) + k + 10) * (ℓ + 1) :=
            Nat.mul_le_mul_right _ (by linarith)
        _ = 2 * Y * ((n / b + 1) * (ℓ + 1)) + (k + 10) * (ℓ + 1) := by ring
    have e2 : 2 * Y * ((n / b + 1) * (ℓ + 1)) ≤ 2 * Y * (5 * n) := Nat.mul_le_mul_left _ hblk
    have e3 : Y ≤ 16 * n + (2 * k + 1) * n ^ (k - 1) + 3 := by
      rw [hY]
      linarith
    have e4 : 2 * Y * (5 * n) ≤ 10 * n * (16 * n + (2 * k + 1) * n ^ (k - 1) + 3) := by
      have := Nat.mul_le_mul_left (10 * n) e3
      linarith
    have e5 : 10 * n * (16 * n + (2 * k + 1) * n ^ (k - 1) + 3) =
        160 * n ^ 2 + 10 * (2 * k + 1) * n ^ k + 30 * n := by
      rw [← hnk]
      ring
    have e6 : (k + 10) * (ℓ + 1) ≤ (k + 10) * n := Nat.mul_le_mul_left _ hℓn
    have f2 : 10 * (2 * k + 1) * n ^ k ≤ 10 * (2 * r + 1) * n ^ r :=
      Nat.mul_le_mul (by omega) hkr
    have f3 : (k + 10) * n ≤ (r + 10) * n ^ r := Nat.mul_le_mul (by omega) hn1r
    nlinarith
  · set k := τ.arity R with hkdef
    set F := (listFml n k (I R) : Fml τ).size with hF
    have hsz : F ≤ n ^ k * (2 * k + 3) + 2 := size_listFml_le n k (I R)
    have hk1 : k ≤ 1 := by omega
    have hnk : n ^ k ≤ n := by
      calc n ^ k ≤ n ^ 1 := Nat.pow_le_pow_right (by omega) hk1
        _ = n := pow_one n
    have hF5 : F ≤ 5 * n + 2 := by
      have : n ^ k * (2 * k + 3) ≤ n * 5 := Nat.mul_le_mul hnk (by omega)
      omega
    have e1 : (2 * F + k + 6) * (ℓ + 1) ≤ (10 * n + 11) * n :=
      Nat.mul_le_mul (by omega) hℓn
    nlinarith

/-- The constant of the upper bound: `32 + σ(21r + 210)`, `σ` the number of symbols. -/
def upperConst (τ : Vocab) [Fintype τ.Sym] (r : ℕ) : ℕ := 32 + Fintype.card τ.Sym * (21 * r + 210)

/-- **`new:polycomp`, upper bound.** Let every symbol of the finite vocabulary `τ` have arity at
most `r ≥ 2`. Every structure on `Fin n`, `n ≥ 2`, has a sentence defining it up to isomorphism
among all structures with a non-empty domain, of size at most
`upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem polycomp_upper [Fintype τ.Sym] {r : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r) {n : ℕ}
    (hn : 2 ≤ n) (I : τ.Interp (Fin n)) :
    ∃ φ : Fml τ, DefinesAmongAll φ I ∧ φ.size * (Nat.log 2 n + 1) ≤ upperConst τ r * n ^ r := by
  refine ⟨descSentence n I, descSentence_defines I, ?_⟩
  rw [descSentence, size_named]
  set ℓ := Nat.log 2 n with hℓ
  have hℓn : ℓ + 1 ≤ n := log_succ_le_self (by omega)
  have hsq : (ℓ + 1) ^ 2 ≤ 4 * n :=
    (sq_succ_le_four_mul_two_pow ℓ).trans (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (by omega)))
  have hn2r : n ^ 2 ≤ n ^ r := Nat.pow_le_pow_right (by omega) hr
  have h3 : (∑ R, (2 * (relFml n I R).size + τ.arity R + 6)) * (ℓ + 1) ≤
      Fintype.card τ.Sym * ((21 * r + 210) * n ^ r) := by
    rw [Finset.sum_mul]
    calc ∑ R, (2 * (relFml n I R).size + τ.arity R + 6) * (ℓ + 1)
        ≤ ∑ _R : τ.Sym, (21 * r + 210) * n ^ r :=
          Finset.sum_le_sum fun R _ => size_relFml_le hr har hn I R
      _ = Fintype.card τ.Sym * ((21 * r + 210) * n ^ r) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h1 : (3 * n + 9) * (ℓ + 1) ≤ (3 * n + 9) * n := Nat.mul_le_mul_left _ hℓn
  have h2 : (ℓ + 1) * (2 * n + 7) * (ℓ + 1) ≤ 4 * n * (2 * n + 7) := by
    calc (ℓ + 1) * (2 * n + 7) * (ℓ + 1) = (ℓ + 1) ^ 2 * (2 * n + 7) := by ring
      _ ≤ 4 * n * (2 * n + 7) := Nat.mul_le_mul_right _ hsq
  unfold upperConst
  nlinarith

end DescGraph

end OpenProblems