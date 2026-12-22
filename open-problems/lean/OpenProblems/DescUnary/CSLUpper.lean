import OpenProblems.DescUnary.Examples
import Mathlib.Data.List.Sort

/-!
# 015: the upper bound of Theorem 1 of the CSL 2025 paper

Theorem 1 of the CSL 2025 paper (R. Jaakkola, A. Kuusisto and M. Vilander, *Description
Complexity of Unary Structures in First-Order Logic with Links to Entropy*, CSL 2025, LIPIcs 326,
Article 17) bounds the description complexity of a unary structure `𝔐` by the multiplicities of
its two most frequent complete types. If `π₁, …, π_ℓ` are the realized types listed by increasing
multiplicity, then

  `C(𝔐) ≤ min(3|π_ℓ|, 6|π_{ℓ−1}|) + O(1)`.

Here `|π_ℓ| = m₁(𝔐)` is the largest multiplicity and `|π_{ℓ−1}| = m₂(𝔐)` the second-largest one,
with ties and zeros counted (so `m₂(𝔐) = 0` when a single type is realized). `C` and the size
measure are those of the rest of 015.

* `csl_upper`: `C(𝔐) ≤ min(3 m₁(𝔐), 6 m₂(𝔐)) + cCSL k` with `cCSL k = (2^k + 3)(8k + 21)`, for
  every number `k` of predicates and every domain size `n`;
* `csl_upper_m₁` and `csl_upper_m₂`: the two halves `C(𝔐) ≤ 3 m₁(𝔐) + cCSL k` and
  `C(𝔐) ≤ 6 m₂(𝔐) + cCSL k`.

The defining sentences use the variables `z = x₀`, `y = x₁` and the witnesses `x₂, x₃, …`. Write
`c(π) = |π|_𝔐`, and let `L` be a list of realized types sorted by `c`.
* `upF`: `∀z ∃x₂ ⋯ ∃x_{M+1} ∀y (π(y) ≠ π(z) ∨ Up)`. For `z` of type `π ∈ L`, the chain `Up`
  (`upT`) says `y ∈ {x₂, …, x_{c(π)+1}}`:
  `Up = ⋁_{0<j≤c(π₁)} y = x_{j+1} ∨ (¬π₁(z) ∧ (⋁_{c(π₁)<j≤c(π₂)} y = x_{j+1} ∨ (¬π₂(z) ∧ ⋯)))`.
  Each witness and each equality is written once, so every type of `L` has at most `c(π)`
  elements, with `3M + O(2^k k)` symbols.
* `loF`: `∀z ∀x₂ ⋯ ∀x_M (π*(z) ∨ ∃y (π(y) = π(z) ∧ Lo))`, where the chain `Lo` (`loT`) says
  `y ∉ {x₂, …, x_{c(π)}}`; so every type of `L` other than `π*` has at least `c(π)` elements.

For `3m₁`, `Supp ∧ upF` with `M = m₁` and `L` all realized types defines `𝔐` (`defines_phiA`):
no multiplicity exceeds that of `𝔐`, and both add up to `n`. For `6m₂`, `π*` is a most frequent
type, every other type has multiplicity at most `m₂`, and `Supp ∧ upF ∧ loF` with `M = m₂` and `L`
the realized types other than `π*` fixes every multiplicity except that of `π*`, which is
determined by `n` (`defines_phiB`). Here `Supp` (`suppF`) says which types are realized.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

variable {k n : ℕ}

/-! ## Sizes of big connectives -/

theorem size_bigOr_map_le {σ : Vocab} {α : Type*} (l : List α) (g : α → Fml σ) (B : ℕ)
    (h : ∀ a, (g a).size ≤ B) : (bigOr (l.map g)).size ≤ l.length * (B + 1) + 2 := by
  have h1 := size_bigOr_le (l.map g)
  have h2 := sum_map_size_le B (l.map g) (by
    intro ψ hψ
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hψ
    exact h a)
  rw [List.length_map] at h1 h2
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem size_bigAnd_map_le {σ : Vocab} {α : Type*} (l : List α) (g : α → Fml σ) (B : ℕ)
    (h : ∀ a, (g a).size ≤ B) : (bigAnd (l.map g)).size ≤ l.length * (B + 1) + 2 := by
  have h1 := size_bigAnd_le (l.map g)
  have h2 := sum_map_size_le B (l.map g) (by
    intro ψ hψ
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hψ
    exact h a)
  rw [List.length_map] at h1 h2
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-! ## Comparing the types of two elements -/

/-- `π(x) ≠ π(y)`: some predicate separates `x` and `y`. -/
def diffF (x y : ℕ) : Fml (uvoc k) :=
  bigOr ((List.finRange k).map fun i =>
    .or (.and (lit i true x) (lit i false y)) (.and (lit i false x) (lit i true y)))

/-- `π(x) = π(y)`: every predicate takes the same value at `x` and `y`. -/
def sameF (x y : ℕ) : Fml (uvoc k) :=
  bigAnd ((List.finRange k).map fun i =>
    .or (.and (lit i true x) (lit i true y)) (.and (lit i false x) (lit i false y)))

section Compare

variable {A : Type*} (J : (uvoc k).Interp A)

theorem holds_diffF (x y : ℕ) (s : ℕ → A) :
    (diffF x y : Fml (uvoc k)).Holds J s ↔ typeOf J (s x) ≠ typeOf J (s y) := by
  rw [diffF, holds_bigOr]
  simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and, Fml.Holds,
    holds_lit]
  rw [Ne, funext_iff, not_forall]
  refine exists_congr fun i => ?_
  cases typeOf J (s x) i <;> cases typeOf J (s y) i <;> simp

theorem holds_sameF (x y : ℕ) (s : ℕ → A) :
    (sameF x y : Fml (uvoc k)).Holds J s ↔ typeOf J (s x) = typeOf J (s y) := by
  rw [sameF, holds_bigAnd]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, Fml.Holds, holds_lit]
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  cases typeOf J (s x) i <;> cases typeOf J (s y) i <;> simp

end Compare

theorem free_diffF {x y z : ℕ} (h : (diffF x y : Fml (uvoc k)).Free z) : z = x ∨ z = y := by
  obtain ⟨ψ, hψ, hz⟩ := free_bigOr h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
  rcases hz with (hz | hz) | (hz | hz)
  · exact Or.inl (free_lit hz)
  · exact Or.inr (free_lit hz)
  · exact Or.inl (free_lit hz)
  · exact Or.inr (free_lit hz)

theorem free_sameF {x y z : ℕ} (h : (sameF x y : Fml (uvoc k)).Free z) : z = x ∨ z = y := by
  obtain ⟨ψ, hψ, hz⟩ := free_bigAnd h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
  rcases hz with (hz | hz) | (hz | hz)
  · exact Or.inl (free_lit hz)
  · exact Or.inr (free_lit hz)
  · exact Or.inl (free_lit hz)
  · exact Or.inr (free_lit hz)

theorem size_diffF (x y : ℕ) : (diffF x y : Fml (uvoc k)).size ≤ 8 * k + 2 := by
  unfold diffF
  refine (size_bigOr_map_le _ _ 7 fun i => ?_).trans ?_
  · simp [Fml.size, size_lit]
  · rw [List.length_finRange]; omega

theorem size_sameF (x y : ℕ) : (sameF x y : Fml (uvoc k)).size ≤ 8 * k + 2 := by
  unfold sameF
  refine (size_bigAnd_map_le _ _ 7 fun i => ?_).trans ?_
  · simp [Fml.size, size_lit]
  · rw [List.length_finRange]; omega

/-! ## The chains -/

/-- The chain of the upper bounds. For `z` of type `π ∈ L` (with `L` sorted by `f`), it says
`y ∈ {x_{p+2}, …, x_{f(π)+1}}` (`holds_upT`); for a type outside `L` it is true
(`holds_upT_of_not_mem`). -/
def upT (f : UType k → ℕ) : ℕ → List (UType k) → Fml (uvoc k)
  | _, [] => top
  | p, π :: L => .or (isA 1 (List.range' (p + 2) (f π - p))) (.and (ntyF π 0) (upT f (f π) L))

/-- The chain of the lower bounds. For `z` of type `π ∈ L` (with `L` sorted by `f`), it says
`y ∉ {x_{p+1}, …, x_{f(π)}}` (`holds_loT`). -/
def loT (f : UType k → ℕ) : ℕ → List (UType k) → Fml (uvoc k)
  | _, [] => top
  | p, π :: L => .and (notA 1 (List.range' (p + 1) (f π - p))) (.or (tyF π 0) (loT f (f π) L))

section Chains

variable {A : Type*} (J : (uvoc k).Interp A)

theorem holds_isA_range (p v : ℕ) (s : ℕ → A) :
    (isA 1 (List.range' (p + 2) (v - p)) : Fml (uvoc k)).Holds J s ↔
      ∃ w, p + 2 ≤ w ∧ w < v + 2 ∧ s 1 = s w := by
  rw [holds_isA]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [List.mem_range'_1] at hw
    exact ⟨w, hw.1, by omega, h⟩
  · rintro ⟨w, h1, h2, h⟩
    exact ⟨w, List.mem_range'_1.mpr ⟨h1, by omega⟩, h⟩

theorem holds_notA_range (p v : ℕ) (s : ℕ → A) :
    (notA 1 (List.range' (p + 1) (v - p)) : Fml (uvoc k)).Holds J s ↔
      ∀ w, p + 1 ≤ w → w < v + 1 → s 1 ≠ s w := by
  rw [holds_notA]
  constructor
  · intro h w h1 h2
    exact h w (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  · intro h w hw
    rw [List.mem_range'_1] at hw
    exact h w hw.1 (by omega)

/-- **Meaning of the upper chain.** -/
theorem holds_upT (f : UType k → ℕ) (s : ℕ → A) :
    ∀ (L : List (UType k)) (p : ℕ), L.Pairwise (fun a b => f a ≤ f b) → (∀ π ∈ L, p ≤ f π) →
      typeOf J (s 0) ∈ L →
      ((upT f p L).Holds J s ↔ ∃ w, p + 2 ≤ w ∧ w < f (typeOf J (s 0)) + 2 ∧ s 1 = s w) := by
  intro L
  induction L with
  | nil => intro p _ _ h; simp at h
  | cons π L ih =>
    intro p hL hp hmem
    rw [List.pairwise_cons] at hL
    have hpπ := hp π List.mem_cons_self
    simp only [upT, Fml.Holds, holds_isA_range, holds_ntyF]
    by_cases h : typeOf J (s 0) = π
    · rw [h]
      constructor
      · rintro (⟨w, h1, h2, h3⟩ | ⟨h1, -⟩)
        · exact ⟨w, h1, h2, h3⟩
        · exact absurd rfl h1
      · rintro ⟨w, h1, h2, h3⟩
        exact Or.inl ⟨w, h1, h2, h3⟩
    · have hmem' : typeOf J (s 0) ∈ L := (List.mem_cons.mp hmem).resolve_left h
      have hle : f π ≤ f (typeOf J (s 0)) := hL.1 _ hmem'
      rw [ih (f π) hL.2 (fun ρ hρ => hL.1 ρ hρ) hmem']
      constructor
      · rintro (⟨w, h1, h2, h3⟩ | ⟨-, w, h1, h2, h3⟩)
        · exact ⟨w, h1, by omega, h3⟩
        · exact ⟨w, by omega, h2, h3⟩
      · rintro ⟨w, h1, h2, h3⟩
        by_cases hw : w < f π + 2
        · exact Or.inl ⟨w, h1, hw, h3⟩
        · exact Or.inr ⟨h, w, by omega, h2, h3⟩

/-- The upper chain holds when the type of `z` is not in the list. -/
theorem holds_upT_of_not_mem (f : UType k → ℕ) (s : ℕ → A) :
    ∀ (L : List (UType k)) (p : ℕ), typeOf J (s 0) ∉ L → (upT f p L).Holds J s := by
  intro L
  induction L with
  | nil => intro p _; exact holds_top J s
  | cons π L ih =>
    intro p h
    simp only [List.mem_cons, not_or] at h
    simp only [upT, Fml.Holds, holds_ntyF]
    exact Or.inr ⟨h.1, ih (f π) h.2⟩

/-- **Meaning of the lower chain.** -/
theorem holds_loT (f : UType k → ℕ) (s : ℕ → A) :
    ∀ (L : List (UType k)) (p : ℕ), L.Pairwise (fun a b => f a ≤ f b) → (∀ π ∈ L, p ≤ f π) →
      typeOf J (s 0) ∈ L →
      ((loT f p L).Holds J s ↔ ∀ w, p + 1 ≤ w → w < f (typeOf J (s 0)) + 1 → s 1 ≠ s w) := by
  intro L
  induction L with
  | nil => intro p _ _ h; simp at h
  | cons π L ih =>
    intro p hL hp hmem
    rw [List.pairwise_cons] at hL
    have hpπ := hp π List.mem_cons_self
    simp only [loT, Fml.Holds, holds_notA_range, holds_tyF]
    by_cases h : typeOf J (s 0) = π
    · rw [h]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', Or.inl rfl⟩⟩
    · have hmem' : typeOf J (s 0) ∈ L := (List.mem_cons.mp hmem).resolve_left h
      have hle : f π ≤ f (typeOf J (s 0)) := hL.1 _ hmem'
      rw [ih (f π) hL.2 (fun ρ hρ => hL.1 ρ hρ) hmem']
      constructor
      · rintro ⟨h1, h2 | h2⟩ w hw1 hw2
        · exact absurd h2 h
        · by_cases hw : w < f π + 1
          · exact h1 w hw1 hw
          · exact h2 w (by omega) hw2
      · intro h'
        exact ⟨fun w hw1 _ => h' w hw1 (by omega), Or.inr fun w hw1 hw2 => h' w (by omega) hw2⟩

end Chains

theorem free_upT (f : UType k → ℕ) (M : ℕ) {z : ℕ} :
    ∀ (L : List (UType k)) (p : ℕ), (∀ π ∈ L, f π ≤ M) → (upT f p L).Free z →
      z = 0 ∨ z = 1 ∨ (2 ≤ z ∧ z < M + 2) := by
  intro L
  induction L with
  | nil => intro p _ h; exact absurd h (not_free_top z)
  | cons π L ih =>
    intro p hM h
    have hπ := hM π List.mem_cons_self
    rcases h with h | h | h
    · rcases free_isA h with h | h
      · exact Or.inr (Or.inl h)
      · rw [List.mem_range'_1] at h
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inl (free_ntyF h)
    · exact ih (f π) (fun ρ hρ => hM ρ (List.mem_cons_of_mem _ hρ)) h

theorem free_loT (f : UType k → ℕ) (M : ℕ) {z : ℕ} :
    ∀ (L : List (UType k)) (p : ℕ), (∀ π ∈ L, f π ≤ M) → (loT f p L).Free z →
      z = 0 ∨ z = 1 ∨ (2 ≤ z ∧ z < M + 1) := by
  intro L
  induction L with
  | nil => intro p _ h; exact absurd h (not_free_top z)
  | cons π L ih =>
    intro p hM h
    have hπ := hM π List.mem_cons_self
    rcases h with h | h | h
    · rcases free_notA h with h | h
      · exact Or.inr (Or.inl h)
      · rw [List.mem_range'_1] at h
        by_cases hz : z = 1
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inl (free_tyF h)
    · exact ih (f π) (fun ρ hρ => hM ρ (List.mem_cons_of_mem _ hρ)) h

/-- Each step of a chain costs at most `2k + 7` symbols besides its equalities, and the
equalities of all steps together number at most `M − p`. -/
theorem size_upT (f : UType k → ℕ) (M : ℕ) :
    ∀ (L : List (UType k)) (p : ℕ), L.Pairwise (fun a b => f a ≤ f b) →
      (∀ π ∈ L, p ≤ f π ∧ f π ≤ M) →
      (upT f p L).size ≤ 2 * (M - p) + L.length * (2 * k + 7) + 2 := by
  intro L
  induction L with
  | nil => intro p _ _; simp only [upT, size_top, List.length_nil, Nat.zero_mul]; omega
  | cons π L ih =>
    intro p hL hp
    rw [List.pairwise_cons] at hL
    obtain ⟨hpπ, hπM⟩ := hp π List.mem_cons_self
    have h1 := size_isA_le (σ := uvoc k) 1 (List.range' (p + 2) (f π - p))
    have h2 := size_ntyF_le π 0
    have h3 := ih (f π) hL.2 fun ρ hρ => ⟨hL.1 ρ hρ, (hp ρ (List.mem_cons_of_mem _ hρ)).2⟩
    rw [List.length_range'] at h1
    simp only [upT, Fml.size, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem size_loT (f : UType k → ℕ) (M : ℕ) :
    ∀ (L : List (UType k)) (p : ℕ), L.Pairwise (fun a b => f a ≤ f b) →
      (∀ π ∈ L, p ≤ f π ∧ f π ≤ M) →
      (loT f p L).size ≤ 2 * (M - p) + L.length * (2 * k + 7) + 2 := by
  intro L
  induction L with
  | nil => intro p _ _; simp only [loT, size_top, List.length_nil, Nat.zero_mul]; omega
  | cons π L ih =>
    intro p hL hp
    rw [List.pairwise_cons] at hL
    obtain ⟨hpπ, hπM⟩ := hp π List.mem_cons_self
    have h1 := size_notA_le (σ := uvoc k) 1 (List.range' (p + 1) (f π - p))
    have h2 := size_tyF_le π 0
    have h3 := ih (f π) hL.2 fun ρ hρ => ⟨hL.1 ρ hρ, (hp ρ (List.mem_cons_of_mem _ hρ)).2⟩
    rw [List.length_range'] at h1
    simp only [loT, Fml.size, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ## The bounding formulas -/

/-- `∀z ∃x₂ ⋯ ∃x_{M+1} ∀y (π(y) ≠ π(z) ∨ Up)`: every type `π ∈ L` has at most `f(π)` elements. -/
def upF (f : UType k → ℕ) (M : ℕ) (L : List (UType k)) : Fml (uvoc k) :=
  .all 0 (exL (List.range' 2 M) (.all 1 (.or (diffF 1 0) (upT f 0 L))))

/-- `∀z ∀x₂ ⋯ ∀x_M (π*(z) ∨ ∃y (π(y) = π(z) ∧ Lo))`: every type `π ∈ L` other than `π*` has at
least `f(π)` elements. -/
def loF (f : UType k → ℕ) (M : ℕ) (πs : UType k) (L : List (UType k)) : Fml (uvoc k) :=
  .all 0 (allL (List.range' 2 (M - 1)) (.or (tyF πs 0) (.ex 1 (.and (sameF 1 0) (loT f 1 L)))))

theorem isSentence_upF (f : UType k → ℕ) (M : ℕ) (L : List (UType k))
    (hM : ∀ π ∈ L, f π ≤ M) : (upF f M L).IsSentence := by
  intro z hz
  obtain ⟨hz0, hz⟩ := hz
  rw [free_exL] at hz
  obtain ⟨⟨hz1, hz⟩, hzM⟩ := hz
  rw [List.mem_range'_1] at hzM
  rcases hz with hz | hz
  · rcases free_diffF hz with h | h <;> omega
  · rcases free_upT f M L 0 hM hz with h | h | h <;> omega

theorem isSentence_loF (f : UType k → ℕ) (M : ℕ) (πs : UType k) (L : List (UType k))
    (hM : ∀ π ∈ L, f π ≤ M) : (loF f M πs L).IsSentence := by
  intro z hz
  obtain ⟨hz0, hz⟩ := hz
  rw [free_allL] at hz
  obtain ⟨hz, hzM⟩ := hz
  rw [List.mem_range'_1] at hzM
  rcases hz with hz | ⟨hz1, hz | hz⟩
  · exact hz0 (free_tyF hz)
  · rcases free_sameF hz with h | h <;> omega
  · rcases free_loT f M L 1 hM hz with h | h | h <;> omega

theorem size_upF (f : UType k → ℕ) (M : ℕ) (L : List (UType k))
    (hL : L.Pairwise (fun a b => f a ≤ f b)) (hM : ∀ π ∈ L, f π ≤ M) :
    (upF f M L).size ≤ 3 * M + L.length * (2 * k + 7) + 8 * k + 7 := by
  have h1 := size_diffF (k := k) 1 0
  have h2 := size_upT f M L 0 hL fun π hπ => ⟨Nat.zero_le _, hM π hπ⟩
  simp only [upF, Fml.size, size_exL, List.length_range']
  omega

theorem size_loF (f : UType k → ℕ) (M : ℕ) (πs : UType k) (L : List (UType k))
    (hL : L.Pairwise (fun a b => f a ≤ f b)) (hM : ∀ π ∈ L, 1 ≤ f π ∧ f π ≤ M) :
    (loF f M πs L).size ≤ 3 * M + L.length * (2 * k + 7) + 10 * k + 10 := by
  have h1 := size_sameF (k := k) 1 0
  have h2 := size_loT f M L 1 hL hM
  have h3 := size_tyF_le πs 0
  simp only [loF, Fml.size, size_allL, List.length_range']
  omega

/-- The values `x (0), …, x (N − 1)` placed at the variables `2, …, N + 1`. -/
theorem exists_fill {α : Type*} (s' : ℕ → α) (x : ℕ → α) (N : ℕ) :
    ∃ g : ℕ → α, (∀ w, w ∉ List.range' 2 N → g w = s' w) ∧ ∀ p, p < N → g (p + 2) = x p := by
  refine ⟨fun w => if w ∈ List.range' 2 N then x (w - 2) else s' w, fun w hw => ite_eq_right hw,
    fun p hp => ?_⟩
  have hmem : p + 2 ∈ List.range' 2 N := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  simp [hmem]

section Meaning

variable (J : (uvoc k).Interp (Fin n))

/-- **Meaning of `upF`, first half.** -/
theorem upF_mp (f : UType k → ℕ) (M : ℕ) (L : List (UType k)) (s : ℕ → Fin n)
    (hL : L.Pairwise (fun a b => f a ≤ f b)) (h : (upF f M L).Holds J s) (a : Fin n)
    (ha : typeOf J a ∈ L) : mult J (typeOf J a) ≤ f (typeOf J a) := by
  have h1 : (exL (List.range' 2 M) (.all 1 (.or (diffF 1 0) (upT f 0 L)))).Holds J
      (Function.update s 0 a) := h a
  rw [holds_exL] at h1
  obtain ⟨g, hg, h2⟩ := h1
  have hg0 : g 0 = a := by
    rw [hg 0 (by simp)]
    exact Function.update_self _ _ _
  have key : ∀ b, typeOf J b = typeOf J a →
      b ∈ (Finset.range (f (typeOf J a))).image fun j => g (j + 2) := by
    intro b hb
    have e0 : Function.update g 1 b 0 = a := by
      rw [Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide)]
      exact hg0
    rcases h2 b with h3 | h3
    · rw [holds_diffF, e0, Function.update_self] at h3
      exact absurd hb h3
    · have h4 := (holds_upT J f (Function.update g 1 b) L 0 hL (fun _ _ => Nat.zero_le _)
        (by rw [e0]; exact ha)).mp h3
      rw [e0] at h4
      obtain ⟨w, hw1, hw2, hw3⟩ := h4
      rw [Function.update_self, Function.update_of_ne (show w ≠ 1 by omega)] at hw3
      rw [Finset.mem_image]
      exact ⟨w - 2, Finset.mem_range.mpr (by omega), by
        rw [show w - 2 + 2 = w by omega]
        exact hw3.symm⟩
  calc mult J (typeOf J a)
      ≤ ((Finset.range (f (typeOf J a))).image fun j => g (j + 2)).card :=
        Finset.card_le_card fun b hb => key b (Finset.mem_filter.mp hb).2
    _ ≤ (Finset.range (f (typeOf J a))).card := Finset.card_image_le
    _ = f (typeOf J a) := Finset.card_range _

/-- **Meaning of `upF`, second half.** -/
theorem upF_mpr (f : UType k → ℕ) (M : ℕ) (L : List (UType k)) (s : ℕ → Fin n)
    (hL : L.Pairwise (fun a b => f a ≤ f b)) (hM : ∀ π ∈ L, f π ≤ M)
    (h : ∀ a, typeOf J a ∈ L → mult J (typeOf J a) ≤ f (typeOf J a)) :
    (upF f M L).Holds J s := by
  intro a
  show (exL (List.range' 2 M) (.all 1 (.or (diffF 1 0) (upT f 0 L)))).Holds J
    (Function.update s 0 a)
  rw [holds_exL]
  by_cases ha : typeOf J a ∈ L
  · obtain ⟨x, -, hxT⟩ := exists_enum (Finset.univ.filter fun b => typeOf J b = typeOf J a) a
    obtain ⟨g, hg1, hg2⟩ := exists_fill (Function.update s 0 a) x M
    have hg0 : g 0 = a := by
      rw [hg1 0 (by simp)]
      exact Function.update_self _ _ _
    refine ⟨g, hg1, ?_⟩
    intro b
    have e0 : Function.update g 1 b 0 = a := by
      rw [Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide)]
      exact hg0
    by_cases hb : typeOf J b = typeOf J a
    · refine Or.inr ((holds_upT J f (Function.update g 1 b) L 0 hL (fun _ _ => Nat.zero_le _)
        (by rw [e0]; exact ha)).mpr ?_)
      rw [e0]
      obtain ⟨p, hp, hxp⟩ := (hxT b).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hp' : p < mult J (typeOf J a) := hp
      have h1 := h a ha
      have h2 := hM _ ha
      refine ⟨p + 2, by omega, by omega, ?_⟩
      rw [Function.update_self, Function.update_of_ne (show p + 2 ≠ 1 by omega),
        hg2 p (by omega)]
      exact hxp.symm
    · refine Or.inl ?_
      rw [holds_diffF, e0, Function.update_self]
      exact hb
  · refine ⟨Function.update s 0 a, fun _ _ => rfl, ?_⟩
    intro b
    refine Or.inr (holds_upT_of_not_mem J f (Function.update (Function.update s 0 a) 1 b) L 0 ?_)
    rw [Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide), Function.update_self]
    exact ha

/-- **Meaning of `loF`, first half.** -/
theorem loF_mp (f : UType k → ℕ) (M : ℕ) (πs : UType k) (L : List (UType k)) (s : ℕ → Fin n)
    (hL : L.Pairwise (fun a b => f a ≤ f b)) (hpos : ∀ π ∈ L, 1 ≤ f π)
    (hM : ∀ π ∈ L, f π ≤ M) (h : (loF f M πs L).Holds J s) (a : Fin n) (ha : typeOf J a ∈ L)
    (hne : typeOf J a ≠ πs) : f (typeOf J a) ≤ mult J (typeOf J a) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, -, hxT⟩ := exists_enum (Finset.univ.filter fun b => typeOf J b = typeOf J a) a
  obtain ⟨g, hg1, hg2⟩ := exists_fill (Function.update s 0 a) x (M - 1)
  have hg0 : g 0 = a := by
    rw [hg1 0 (by simp)]
    exact Function.update_self _ _ _
  have h1 : (allL (List.range' 2 (M - 1))
      (.or (tyF πs 0) (.ex 1 (.and (sameF 1 0) (loT f 1 L))))).Holds J
      (Function.update s 0 a) := h a
  rw [holds_allL] at h1
  rcases h1 g hg1 with h2 | ⟨b, h3, h4⟩
  · rw [holds_tyF, hg0] at h2
    exact hne h2
  · have e0 : Function.update g 1 b 0 = a := by
      rw [Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide)]
      exact hg0
    rw [holds_sameF, e0, Function.update_self] at h3
    have h5 := (holds_loT J f (Function.update g 1 b) L 1 hL hpos (by rw [e0]; exact ha)).mp h4
    rw [e0] at h5
    obtain ⟨p, hp, hxp⟩ := (hxT b).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
    have hp' : p < mult J (typeOf J a) := hp
    have hfM := hM _ ha
    apply h5 (p + 2) (by omega) (by omega)
    rw [Function.update_self, Function.update_of_ne (show p + 2 ≠ 1 by omega), hg2 p (by omega)]
    exact hxp.symm

/-- **Meaning of `loF`, second half.** -/
theorem loF_mpr (f : UType k → ℕ) (M : ℕ) (πs : UType k) (L : List (UType k)) (s : ℕ → Fin n)
    (hL : L.Pairwise (fun a b => f a ≤ f b)) (hpos : ∀ π ∈ L, 1 ≤ f π)
    (h : ∀ a, typeOf J a ≠ πs → typeOf J a ∈ L ∧ f (typeOf J a) ≤ mult J (typeOf J a)) :
    (loF f M πs L).Holds J s := by
  intro a
  show (allL (List.range' 2 (M - 1))
    (.or (tyF πs 0) (.ex 1 (.and (sameF 1 0) (loT f 1 L))))).Holds J (Function.update s 0 a)
  rw [holds_allL]
  intro g hg
  have hg0 : g 0 = a := by
    rw [hg 0 (by simp)]
    exact Function.update_self _ _ _
  by_cases hπ : typeOf J a = πs
  · refine Or.inl ?_
    rw [holds_tyF, hg0]
    exact hπ
  · obtain ⟨haL, hle⟩ := h a hπ
    have h1 : 1 ≤ mult J (typeOf J a) := (mult_pos_iff J _).mpr ⟨a, rfl⟩
    have hlt : ((Finset.range (f (typeOf J a) - 1)).image fun j => g (j + 2)).card <
        (Finset.univ.filter fun b => typeOf J b = typeOf J a).card := by
      calc _ ≤ (Finset.range (f (typeOf J a) - 1)).card := Finset.card_image_le
        _ = f (typeOf J a) - 1 := Finset.card_range _
        _ < mult J (typeOf J a) := by omega
    obtain ⟨b, hbT, hbn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have e0 : Function.update g 1 b 0 = a := by
      rw [Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide)]
      exact hg0
    refine Or.inr ⟨b, ?_, ?_⟩
    · rw [holds_sameF, e0, Function.update_self]
      exact (Finset.mem_filter.mp hbT).2
    · refine (holds_loT J f (Function.update g 1 b) L 1 hL hpos (by rw [e0]; exact haL)).mpr ?_
      rw [e0, Function.update_self]
      intro w hw1 hw2 hbw
      rw [Function.update_of_ne (show w ≠ 1 by omega)] at hbw
      apply hbn
      rw [Finset.mem_image]
      exact ⟨w - 2, Finset.mem_range.mpr (by omega), by
        rw [show w - 2 + 2 = w by omega]
        exact hbw.symm⟩

end Meaning

/-! ## Types sorted by multiplicity -/

/-- The list `l` sorted by multiplicity in `I`. -/
noncomputable def byMult (I : (uvoc k).Interp (Fin n)) (l : List (UType k)) : List (UType k) :=
  l.insertionSort fun a b => mult I a ≤ mult I b

theorem mem_byMult {I : (uvoc k).Interp (Fin n)} {l : List (UType k)} {π : UType k} :
    π ∈ byMult I l ↔ π ∈ l :=
  (List.perm_insertionSort _ l).mem_iff

theorem length_byMult (I : (uvoc k).Interp (Fin n)) (l : List (UType k)) :
    (byMult I l).length = l.length :=
  (List.perm_insertionSort _ l).length_eq

theorem pairwise_byMult (I : (uvoc k).Interp (Fin n)) (l : List (UType k)) :
    (byMult I l).Pairwise fun a b => mult I a ≤ mult I b := by
  have : Std.Total fun a b : UType k => mult I a ≤ mult I b := ⟨fun a b => le_total _ _⟩
  have : IsTrans (UType k) fun a b => mult I a ≤ mult I b := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_insertionSort _ l

theorem length_realized_le (I : (uvoc k).Interp (Fin n)) : (realized I).length ≤ 2 ^ k := by
  unfold realized
  rw [Finset.length_toList, ← card_utype k]
  exact Finset.card_le_univ _

theorem length_realizedNot_le (I : (uvoc k).Interp (Fin n)) (πs : UType k) :
    (realizedNot I πs).length ≤ 2 ^ k := by
  unfold realizedNot
  rw [Finset.length_toList, ← card_utype k]
  exact Finset.card_le_univ _

theorem mult_le_m₁ (I : (uvoc k).Interp (Fin n)) (π : UType k) : mult I π ≤ m₁ I :=
  Finset.le_sup (f := mult I) (Finset.mem_univ π)

/-- A type other than a most frequent one `π*` has multiplicity at most `m₂(𝔐)`. -/
theorem mult_le_m₂_of_ne (I : (uvoc k).Interp (Fin n)) {πs π : UType k}
    (hπs : ∀ ρ, mult I ρ ≤ mult I πs) (h : π ≠ πs) : mult I π ≤ m₂ I :=
  calc mult I π = min (mult I π) (mult I πs) := (min_eq_left (hπs π)).symm
    _ ≤ second (mult I) := min_le_second (mult I) h

/-! ## The two defining sentences -/

/-- The sentence for `3 m₁(𝔐)`: `Supp ∧ upF` with `M = m₁(𝔐)` and the chain over all realized
types. -/
noncomputable def phiA (I : (uvoc k).Interp (Fin n)) : Fml (uvoc k) :=
  .and (suppF k (realized I)) (upF (mult I) (m₁ I) (byMult I (realized I)))

/-- The sentence for `6 m₂(𝔐)`: `Supp ∧ upF ∧ loF` with `M = m₂(𝔐)` and the chains over the
realized types other than `π*`. -/
noncomputable def phiB (I : (uvoc k).Interp (Fin n)) (πs : UType k) : Fml (uvoc k) :=
  .and (suppF k (realized I)) (.and (upF (mult I) (m₂ I) (byMult I (realizedNot I πs)))
    (loF (mult I) (m₂ I) πs (byMult I (realizedNot I πs))))

/-- **The sentence for `3 m₁` defines `𝔐`.** -/
theorem defines_phiA (I : (uvoc k).Interp (Fin n)) : DefinesAmongCard (phiA I) n I := by
  have hL := pairwise_byMult I (realized I)
  have hLM : ∀ π ∈ byMult I (realized I), mult I π ≤ m₁ I := fun π _ => mult_le_m₁ I π
  have hmem : ∀ π, π ∈ byMult I (realized I) ↔ 1 ≤ mult I π :=
    fun π => mem_byMult.trans mem_realized
  refine ⟨?_, fun J => ⟨fun hJ => ?_, fun he => ?_⟩⟩
  · intro z hz
    rcases hz with hz | hz
    · exact isSentence_suppF _ z hz
    · exact isSentence_upF _ _ _ hLM z hz
  · rw [nonempty_iso_iff_mult J I]
    have hle : ∀ π, mult J π ≤ mult I π := by
      intro π
      rcases Nat.eq_zero_or_pos (mult J π) with h0 | h0
      · omega
      · obtain ⟨a, rfl⟩ := (mult_pos_iff J π).mp h0
        obtain ⟨hsupp, hup⟩ := hJ (fun _ => a)
        have haR := ((holds_suppF J _ _).mp hsupp).1 a
        exact upF_mp J _ _ _ _ hL hup a ((hmem _).mpr (mem_realized.mp haR))
    have hsum : ∑ π, mult J π = ∑ π, mult I π := by rw [sum_mult, sum_mult]
    intro π
    exact (Finset.sum_eq_sum_iff_of_le fun π _ => hle π).mp hsum π (Finset.mem_univ π)
  · have hm : ∀ π, mult J π = mult I π := (nonempty_iso_iff_mult J I).mp he
    intro s
    refine ⟨(holds_suppF J _ _).mpr ⟨fun a => ?_, fun π hπ => ?_⟩, ?_⟩
    · rw [mem_realized, ← hm]
      exact (mult_pos_iff J _).mpr ⟨a, rfl⟩
    · rw [mem_realized, ← hm] at hπ
      exact (mult_pos_iff J π).mp hπ
    · exact upF_mpr J _ _ _ _ hL hLM fun a _ => (hm _).le

/-- **The sentence for `6 m₂` defines `𝔐`**, for a most frequent type `π*`. -/
theorem defines_phiB (I : (uvoc k).Interp (Fin n)) (πs : UType k)
    (hπs : ∀ ρ, mult I ρ ≤ mult I πs) : DefinesAmongCard (phiB I πs) n I := by
  have hL := pairwise_byMult I (realizedNot I πs)
  have hmem : ∀ π, π ∈ byMult I (realizedNot I πs) ↔ 1 ≤ mult I π ∧ π ≠ πs :=
    fun π => mem_byMult.trans mem_realizedNot
  have hLM : ∀ π ∈ byMult I (realizedNot I πs), mult I π ≤ m₂ I :=
    fun π hπ => mult_le_m₂_of_ne I hπs ((hmem π).mp hπ).2
  have hpos : ∀ π ∈ byMult I (realizedNot I πs), 1 ≤ mult I π :=
    fun π hπ => ((hmem π).mp hπ).1
  refine ⟨?_, fun J => ⟨fun hJ => ?_, fun he => ?_⟩⟩
  · intro z hz
    rcases hz with hz | hz | hz
    · exact isSentence_suppF _ z hz
    · exact isSentence_upF _ _ _ hLM z hz
    · exact isSentence_loF _ _ _ _ hLM z hz
  · rw [nonempty_iso_iff_mult_ne J I rfl πs]
    intro π hπ
    rcases Nat.eq_zero_or_pos (mult I π) with h0 | h0
    · rw [h0]
      by_contra hne
      obtain ⟨a, rfl⟩ := (mult_pos_iff J π).mp (Nat.pos_of_ne_zero hne)
      obtain ⟨hsupp, -⟩ := hJ (fun _ => a)
      have := mem_realized.mp (((holds_suppF J _ _).mp hsupp).1 a)
      omega
    · obtain ⟨b, -⟩ := (mult_pos_iff I π).mp h0
      obtain ⟨hsupp, hup, hlo⟩ := hJ (fun _ => b)
      obtain ⟨a, rfl⟩ := ((holds_suppF J _ _).mp hsupp).2 π (mem_realized.mpr h0)
      have haL : typeOf J a ∈ byMult I (realizedNot I πs) := (hmem _).mpr ⟨h0, hπ⟩
      have h1 := upF_mp J _ _ _ _ hL hup a haL
      have h2 := loF_mp J _ _ _ _ _ hL hpos hLM hlo a haL hπ
      omega
  · have hm : ∀ π, mult J π = mult I π := (nonempty_iso_iff_mult J I).mp he
    intro s
    refine ⟨(holds_suppF J _ _).mpr ⟨fun a => ?_, fun π hπ => ?_⟩, ?_, ?_⟩
    · rw [mem_realized, ← hm]
      exact (mult_pos_iff J _).mpr ⟨a, rfl⟩
    · rw [mem_realized, ← hm] at hπ
      exact (mult_pos_iff J π).mp hπ
    · exact upF_mpr J _ _ _ _ hL hLM fun a _ => (hm _).le
    · refine loF_mpr J _ _ _ _ _ hL hpos fun a ha => ⟨(hmem _).mpr ⟨?_, ha⟩, (hm _).ge⟩
      rw [← hm]
      exact (mult_pos_iff J _).mpr ⟨a, rfl⟩

/-! ## Sizes and the theorem -/

/-- The additive constant: `cCSL k = (2^k + 3)(8k + 21)` for `k` unary predicates. -/
def cCSL (k : ℕ) : ℕ := (2 ^ k + 3) * (8 * k + 21)

theorem cCSL_eq (k : ℕ) :
    cCSL k = 2 ^ k * (4 * k + 7) + 2 * (2 ^ k * (2 * k + 7)) + 24 * k + 63 := by
  unfold cCSL
  ring

theorem size_phiA (I : (uvoc k).Interp (Fin n)) : (phiA I).size ≤ 3 * m₁ I + cCSL k := by
  have hR := length_realized_le I
  have h1 := size_suppF (k := k) (realized I)
  have h2 := size_upF (mult I) (m₁ I) (byMult I (realized I)) (pairwise_byMult I _)
    fun π _ => mult_le_m₁ I π
  rw [length_byMult] at h2
  have h3 : (realized I).length * (4 * k + 7) ≤ 2 ^ k * (4 * k + 7) := Nat.mul_le_mul_right _ hR
  have h4 : (realized I).length * (2 * k + 7) ≤ 2 ^ k * (2 * k + 7) := Nat.mul_le_mul_right _ hR
  rw [cCSL_eq]
  simp only [phiA, Fml.size]
  omega

theorem size_phiB (I : (uvoc k).Interp (Fin n)) (πs : UType k)
    (hπs : ∀ ρ, mult I ρ ≤ mult I πs) : (phiB I πs).size ≤ 6 * m₂ I + cCSL k := by
  have hR := length_realized_le I
  have hR' := length_realizedNot_le I πs
  have hmem : ∀ π, π ∈ byMult I (realizedNot I πs) ↔ 1 ≤ mult I π ∧ π ≠ πs :=
    fun π => mem_byMult.trans mem_realizedNot
  have h1 := size_suppF (k := k) (realized I)
  have h2 := size_upF (mult I) (m₂ I) (byMult I (realizedNot I πs)) (pairwise_byMult I _)
    fun π hπ => mult_le_m₂_of_ne I hπs ((hmem π).mp hπ).2
  have h3 := size_loF (mult I) (m₂ I) πs (byMult I (realizedNot I πs)) (pairwise_byMult I _)
    fun π hπ => ⟨((hmem π).mp hπ).1, mult_le_m₂_of_ne I hπs ((hmem π).mp hπ).2⟩
  rw [length_byMult] at h2 h3
  have h4 : (realized I).length * (4 * k + 7) ≤ 2 ^ k * (4 * k + 7) := Nat.mul_le_mul_right _ hR
  have h5 : (realizedNot I πs).length * (2 * k + 7) ≤ 2 ^ k * (2 * k + 7) :=
    Nat.mul_le_mul_right _ hR'
  rw [cCSL_eq]
  simp only [phiB, Fml.size]
  omega

/-- **Theorem 1 of the CSL 2025 paper, first half:** `C(𝔐) ≤ 3 m₁(𝔐) + cCSL k`. -/
theorem csl_upper_m₁ (I : (uvoc k).Interp (Fin n)) : C I ≤ 3 * m₁ I + cCSL k :=
  (C_le (defines_phiA I)).trans (size_phiA I)

/-- **Theorem 1 of the CSL 2025 paper, second half:** `C(𝔐) ≤ 6 m₂(𝔐) + cCSL k`. -/
theorem csl_upper_m₂ (I : (uvoc k).Interp (Fin n)) : C I ≤ 6 * m₂ I + cCSL k := by
  obtain ⟨πs, -, hπs⟩ := Finset.exists_max_image Finset.univ (mult I) Finset.univ_nonempty
  have hπs' : ∀ ρ, mult I ρ ≤ mult I πs := fun ρ => hπs ρ (Finset.mem_univ ρ)
  exact (C_le (defines_phiB I πs hπs')).trans (size_phiB I πs hπs')

/-- **Theorem 1 of the CSL 2025 paper** (upper bound): for every structure `𝔐` on `n` elements
over `k` unary predicates, `C(𝔐) ≤ min(3 m₁(𝔐), 6 m₂(𝔐)) + cCSL k`, where `m₁(𝔐)` and `m₂(𝔐)`
are the largest and second-largest multiplicities of a complete type (ties and zeros counted) and
`cCSL k = (2^k + 3)(8k + 21)`. -/
theorem csl_upper (I : (uvoc k).Interp (Fin n)) :
    C I ≤ min (3 * m₁ I) (6 * m₂ I) + cCSL k := by
  rw [← min_add_add_right]
  exact le_min (csl_upper_m₁ I) (csl_upper_m₂ I)

end DescUnary

end OpenProblems
