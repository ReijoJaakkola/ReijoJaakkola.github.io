import OpenProblems.AlgUpper.Sound
import OpenProblems.AlgUpper.Round

/-!
# 001, upper bound: rounded profiles, classes and their gaps

Lemma `alg:quant:pump`, paragraphs "Rounding a profile", "Classes and gaps in their
cardinalities" and "A test for each unbounded coordinate", on a fixed structure `M` (of any
cardinality).

A *state* gives every vertex `a` a threshold `u a`; the coordinates of the profile of `a` that are
at most `u a` are *fixed* (the `mask` of `a`), the others are *unbounded* and are rounded to `∞`
(`rprof`). Vertices are grouped by their *key*: unary type, profile support and mask. For a
threshold `t`, a class is small if it has at most `t` members; `Hs` is the union of the small
classes, `Xs` the marked tail vertices and `Os` the remaining tail vertices. The class counts
`cs` and the edge-class counts `EC` are computed on the original structure.

Compared with the manuscript, classes with equal keys are merged instead of being kept as distinct
subclasses; termination of the re-rounding is proved with the potential `Φ` instead of the forest
of classes (`Φ_lt`, `Φ_le`).
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

/-- The key of a vertex: unary type, profile support, mask. -/
abbrev Key (S : Sys) := UT S × Finset (Ty S) × Finset (Ty S)

/-! ## Counting lemmas -/

theorem encard_biUnion_le {α ι : Type*} (I : Finset ι) (s : ι → Set α) :
    (⋃ i ∈ I, s i).encard ≤ ∑ i ∈ I, (s i).encard := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

theorem sum_le_card_mul {ι : Type*} (I : Finset ι) (f : ι → ℕ∞) (B : ℕ∞)
    (h : ∀ i ∈ I, f i ≤ B) : ∑ i ∈ I, f i ≤ I.card * B := by
  calc ∑ i ∈ I, f i ≤ ∑ _i ∈ I, B := Finset.sum_le_sum h
    _ = I.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

theorem card_UT_le_card_Ty (S : Sys) : Fintype.card (UT S) ≤ Fintype.card (Ty S) :=
  Fintype.card_le_of_injective _ Ty.diag_injective

theorem card_Key (S : Sys) :
    Fintype.card (Key S) = Fintype.card (UT S) * 2 ^ Fintype.card (Ty S) *
      2 ^ Fintype.card (Ty S) := by
  simp [Key, Fintype.card_prod, Fintype.card_finset, mul_assoc]

theorem card_Key_le {S : Sys} {d : ℕ} (hd : Fintype.card (Ty S) ≤ d) :
    Fintype.card (Key S) ≤ d * 4 ^ d := by
  rw [card_Key]
  have h1 := (card_UT_le_card_Ty S).trans hd
  have h2 : 2 ^ Fintype.card (Ty S) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  calc Fintype.card (UT S) * 2 ^ Fintype.card (Ty S) * 2 ^ Fintype.card (Ty S)
      ≤ d * 2 ^ d * 2 ^ d := by gcongr
    _ = d * 4 ^ d := by rw [mul_assoc, ← mul_pow]; norm_num

/-! ## States -/

section State

variable (S : Sys) {A : Type} (M : ℕ → List A → Prop)

/-- The profile support of a vertex. -/
def supp (a : A) : Finset (Ty S) := Finset.univ.filter (fun τ => prof S M a τ ≠ 0)

/-- The mask of a vertex: its fixed coordinates, those at most the threshold. -/
def mask (u : A → ℕ) (a : A) : Finset (Ty S) :=
  Finset.univ.filter (fun τ => prof S M a τ ≤ u a)

/-- The key of a vertex. -/
def key (u : A → ℕ) (a : A) : Key S := (utOf S M a, supp S M a, mask S M u a)

/-- The rounded profile: fixed coordinates kept, unbounded coordinates `∞`. -/
def rprof (u : A → ℕ) (a : A) (τ : Ty S) : ℕ∞ :=
  if prof S M a τ ≤ u a then prof S M a τ else ⊤

/-- The size of a class. -/
def cs (u : A → ℕ) (κ : Key S) : ℕ∞ := {a | key S M u a = κ}.encard

/-- The number of ordered edges of type `τ` from class `κ` to class `κ'`. -/
def EC (u : A → ℕ) (κ : Key S) (τ : Ty S) (κ' : Key S) : ℕ∞ :=
  {p : A × A | key S M u p.1 = κ ∧ key S M u p.2 = κ' ∧ tpOf S M p.1 p.2 = τ}.encard

/-- `τ` is a compatible off-diagonal type from the class `κ` to the class `κ'`. -/
def compatK (κ : Key S) (τ : Ty S) (κ' : Key S) : Prop :=
  τ.dia = false ∧ τ.s = κ.1 ∧ τ.t = κ'.1 ∧ τ ∈ κ.2.1 ∧ τ.rev ∈ κ'.2.1

/-- The rounding gap at every vertex: each coordinate is at most `u a` or at least `(u a)^c`. -/
def GapAt (c : ℕ) (u : A → ℕ) : Prop :=
  ∀ a τ, prof S M a τ ≤ u a ∨ ((u a ^ c : ℕ) : ℕ∞) ≤ prof S M a τ

/-- The core: the members of the small classes. -/
def Hs (u : A → ℕ) (t : ℕ) : Set A := {a | cs S M u (key S M u a) ≤ t}

/-- The marked tail vertices: incident with an edge from the core whose type is fixed there, or
with a tail-to-tail edge of a small edge class. -/
def Xs (u : A → ℕ) (t : ℕ) : Set A :=
  {a | ¬ cs S M u (key S M u a) ≤ t ∧
    ((∃ h, cs S M u (key S M u h) ≤ t ∧ tpOf S M h a ∈ mask S M u h) ∨
      (∃ b, ¬ cs S M u (key S M u b) ≤ t ∧
        EC S M u (key S M u a) (tpOf S M a b) (key S M u b) ≤ t))}

/-- The unmarked tail vertices. -/
def Os (u : A → ℕ) (t : ℕ) : Set A := {a | ¬ cs S M u (key S M u a) ≤ t ∧ a ∉ Xs S M u t}

/-- The tests of the paragraph "A test for each unbounded coordinate" succeed. -/
def TestsOK (u : A → ℕ) (t : ℕ) : Prop :=
  (∀ h, cs S M u (key S M u h) ≤ t → ∀ τ, τ ∉ mask S M u h →
    ∃ h0 a, key S M u h0 = key S M u h ∧ a ∈ Os S M u t ∧ tpOf S M h0 a = τ) ∧
  (∀ a, ¬ cs S M u (key S M u a) ≤ t → ∀ τ, τ ∉ mask S M u a →
    ∃ b, ¬ cs S M u (key S M u b) ≤ t ∧ compatK S (key S M u a) τ (key S M u b) ∧
      (τ.rev ∉ mask S M u b ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ EC S M u (key S M u a) τ (key S M u b)))

variable {S M}

theorem mem_mask {u : A → ℕ} {a : A} {τ : Ty S} : τ ∈ mask S M u a ↔ prof S M a τ ≤ u a := by
  simp [mask]

theorem mem_supp {a : A} {τ : Ty S} : τ ∈ supp S M a ↔ prof S M a τ ≠ 0 := by
  simp [supp]

theorem key_ut {u : A → ℕ} {a b : A} (h : key S M u a = key S M u b) :
    utOf S M a = utOf S M b := congrArg Prod.fst h

theorem key_supp {u : A → ℕ} {a b : A} (h : key S M u a = key S M u b) :
    supp S M a = supp S M b := congrArg (fun κ => κ.2.1) h

theorem key_mask {u : A → ℕ} {a b : A} (h : key S M u a = key S M u b) :
    mask S M u a = mask S M u b := congrArg (fun κ => κ.2.2) h

theorem diag_mem_mask {u : A → ℕ} {a : A} (hu : 1 ≤ u a) :
    Ty.diag (utOf S M a) ∈ mask S M u a := by
  rw [mem_mask, prof_diag]
  exact_mod_cast hu

/-- An unbounded coordinate is off-diagonal, starts at the vertex and lies in its support. -/
theorem unb_props {u : A → ℕ} {a : A} {τ : Ty S} (hu : 1 ≤ u a) (h : τ ∉ mask S M u a) :
    τ.dia = false ∧ τ.s = utOf S M a ∧ τ ∈ supp S M a ∧ (u a : ℕ∞) < prof S M a τ := by
  rw [mem_mask, not_le] at h
  have hne : prof S M a τ ≠ 0 := by
    intro h0
    rw [h0] at h
    exact absurd h (not_lt.mpr zero_le)
  refine ⟨?_, s_of_prof_ne_zero M hne, mem_supp.mpr hne, h⟩
  by_contra hd
  have hd' : τ.dia = true := by simpa using hd
  have := prof_le_one_of_dia M (a := a) hd'
  have h1 : ((u a : ℕ) : ℕ∞) ≥ 1 := by exact_mod_cast hu
  exact absurd (lt_of_lt_of_le h (this.trans h1)) (lt_irrefl _)

theorem rprof_ne_zero {u : A → ℕ} {a : A} {τ : Ty S} :
    rprof S M u a τ ≠ 0 ↔ prof S M a τ ≠ 0 := by
  unfold rprof
  split_ifs with h
  · exact Iff.rfl
  · simp only [ne_eq, ENat.top_ne_zero, not_false_eq_true, true_iff]
    intro h0
    rw [h0] at h
    exact h zero_le

theorem rprof_of_mem {u : A → ℕ} {a : A} {τ : Ty S} (h : τ ∈ mask S M u a) :
    rprof S M u a τ = prof S M a τ := by
  rw [mem_mask] at h
  simp [rprof, h]

theorem rprof_of_not_mem {u : A → ℕ} {a : A} {τ : Ty S} (h : τ ∉ mask S M u a) :
    rprof S M u a τ = ⊤ := by
  rw [mem_mask] at h
  simp [rprof, h]

/-- The edge classes in the two directions have the same size. -/
theorem EC_rev (u : A → ℕ) (κ : Key S) (τ : Ty S) (κ' : Key S) :
    EC S M u κ τ κ' = EC S M u κ' τ.rev κ := by
  unfold EC
  rw [← (Prod.swap_injective (α := A) (β := A)).encard_image]
  congr 1
  ext ⟨b, a⟩
  simp only [Set.mem_image, Set.mem_setOf_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨a', b', ⟨h1, h2, h3⟩, rfl, rfl⟩
    exact ⟨h2, h1, by rw [← h3, tpOf_rev]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨a, b, ⟨h2, h1, ?_⟩, rfl, rfl⟩
    rw [← tpOf_rev, h3, Ty.rev_rev]

/-- The neighbours of type `τ` of a vertex in a class are at most the edge-class count. -/
theorem encard_nbr_le_EC (u : A → ℕ) (a : A) (τ : Ty S) (κ' : Key S) :
    {b | key S M u b = κ' ∧ tpOf S M a b = τ}.encard ≤ EC S M u (key S M u a) τ κ' := by
  have hinj : Function.Injective (fun b : A => (a, b)) := fun b b' h => (Prod.mk.inj h).2
  rw [← hinj.encard_image]
  apply Set.encard_le_encard
  rintro _ ⟨b, ⟨h1, h2⟩, rfl⟩
  exact ⟨rfl, h1, h2⟩
end State

/-! ## The core and the marked vertices -/

section Bounds

variable {S : Sys} {A : Type} {M : ℕ → List A → Prop}

theorem mem_Hs {u : A → ℕ} {t : ℕ} {a : A} : a ∈ Hs S M u t ↔ cs S M u (key S M u a) ≤ t :=
  Iff.rfl

/-- The core has at most `|Key| · t` members. -/
theorem encard_Hs_le (u : A → ℕ) (t : ℕ) :
    (Hs S M u t).encard ≤ ((Fintype.card (Key S) * t : ℕ) : ℕ∞) := by
  rw [encard_eq_sum_fibers (key S M u) (Hs S M u t)]
  calc ∑ κ, {a | a ∈ Hs S M u t ∧ key S M u a = κ}.encard ≤ ∑ _κ : Key S, (t : ℕ∞) := by
        apply Finset.sum_le_sum
        intro κ _
        by_cases hκ : cs S M u κ ≤ t
        · exact (Set.encard_le_encard (s := {a | a ∈ Hs S M u t ∧ key S M u a = κ})
            (t := {a | key S M u a = κ}) (fun a ha => ha.2)).trans hκ
        · have : {a | a ∈ Hs S M u t ∧ key S M u a = κ} = ∅ := by
            ext a
            simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro ha hk
            rw [mem_Hs, hk] at ha
            exact hκ ha
          rw [this, Set.encard_empty]
          exact zero_le
    _ = ((Fintype.card (Key S) * t : ℕ) : ℕ∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        push_cast
        ring

/-- The marked set: at most `|H| d b` vertices with a fixed edge from the core and at most
`|Key|² d t` endpoints of small edge classes. -/
theorem encard_Xs_le (u : A → ℕ) (t b d : ℕ) (hb : ∀ a, u a ≤ b)
    (hd : Fintype.card (Ty S) ≤ d) (hH : (Hs S M u t).Finite) :
    (Xs S M u t).encard ≤ (Hs S M u t).encard * ((d * b : ℕ) : ℕ∞) +
      ((Fintype.card (Key S) ^ 2 * d * t : ℕ) : ℕ∞) := by
  let Hf := hH.toFinset
  let X1 : Set A := ⋃ h ∈ Hf, ⋃ τ ∈ mask S M u h, {a | tpOf S M h a = τ}
  let I2 : Finset (Key S × Ty S × Key S) :=
    Finset.univ.filter (fun z => EC S M u z.1 z.2.1 z.2.2 ≤ t)
  let X2 : Set A := ⋃ z ∈ I2, Prod.fst '' {p : A × A | key S M u p.1 = z.1 ∧
    key S M u p.2 = z.2.2 ∧ tpOf S M p.1 p.2 = z.2.1}
  have hsub : Xs S M u t ⊆ X1 ∪ X2 := by
    rintro a ⟨-, (⟨h, hh, hτ⟩ | ⟨b', -, hE⟩)⟩
    · left
      simp only [X1, Set.mem_iUnion]
      exact ⟨h, hH.mem_toFinset.mpr hh, tpOf S M h a, hτ, rfl⟩
    · right
      simp only [X2, Set.mem_iUnion, Set.mem_image]
      refine ⟨(key S M u a, tpOf S M a b', key S M u b'), ?_, (a, b'), ⟨rfl, rfl, rfl⟩, rfl⟩
      simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hE
  have h1 : X1.encard ≤ (Hs S M u t).encard * ((d * b : ℕ) : ℕ∞) := by
    calc X1.encard ≤ ∑ h ∈ Hf, (⋃ τ ∈ mask S M u h, {a | tpOf S M h a = τ}).encard :=
          encard_biUnion_le _ _
      _ ≤ ∑ _h ∈ Hf, ((d * b : ℕ) : ℕ∞) := by
          apply Finset.sum_le_sum
          intro h _
          calc (⋃ τ ∈ mask S M u h, {a | tpOf S M h a = τ}).encard
              ≤ ∑ τ ∈ mask S M u h, {a | tpOf S M h a = τ}.encard := encard_biUnion_le _ _
            _ ≤ ∑ _τ ∈ mask S M u h, (b : ℕ∞) := by
                apply Finset.sum_le_sum
                intro τ hτ
                exact (mem_mask.mp hτ).trans (by exact_mod_cast hb h)
            _ = ((mask S M u h).card : ℕ∞) * (b : ℕ∞) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((d * b : ℕ) : ℕ∞) := by
                have : (mask S M u h).card ≤ d := (Finset.card_le_univ _).trans hd
                push_cast
                gcongr
      _ = (Hf.card : ℕ∞) * ((d * b : ℕ) : ℕ∞) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Hs S M u t).encard * ((d * b : ℕ) : ℕ∞) := by
          rw [hH.encard_eq_coe_toFinset_card]
  have h2 : X2.encard ≤ ((Fintype.card (Key S) ^ 2 * d * t : ℕ) : ℕ∞) := by
    calc X2.encard ≤ ∑ z ∈ I2, (Prod.fst '' {p : A × A | key S M u p.1 = z.1 ∧
          key S M u p.2 = z.2.2 ∧ tpOf S M p.1 p.2 = z.2.1}).encard := encard_biUnion_le _ _
      _ ≤ ∑ _z ∈ I2, (t : ℕ∞) := by
          apply Finset.sum_le_sum
          intro z hz
          exact (Set.encard_image_le _ _).trans (Finset.mem_filter.mp hz).2
      _ = (I2.card : ℕ∞) * (t : ℕ∞) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card (Key S) ^ 2 * d * t : ℕ) : ℕ∞) := by
          have : I2.card ≤ Fintype.card (Key S) ^ 2 * d := by
            calc I2.card ≤ Fintype.card (Key S × Ty S × Key S) := Finset.card_le_univ _
              _ = Fintype.card (Key S) * (Fintype.card (Ty S) * Fintype.card (Key S)) := by
                  simp only [Fintype.card_prod]
              _ ≤ Fintype.card (Key S) * (d * Fintype.card (Key S)) := by gcongr
              _ = Fintype.card (Key S) ^ 2 * d := by ring
          have : (I2.card : ℕ∞) ≤ ((Fintype.card (Key S) ^ 2 * d : ℕ) : ℕ∞) := by
            exact_mod_cast this
          calc (I2.card : ℕ∞) * (t : ℕ∞) ≤ ((Fintype.card (Key S) ^ 2 * d : ℕ) : ℕ∞) * t := by
                gcongr
            _ = _ := by push_cast; ring
  calc (Xs S M u t).encard ≤ (X1 ∪ X2).encard := Set.encard_le_encard hsub
    _ ≤ X1.encard + X2.encard := Set.encard_union_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- A large class with more members than the marked set has an unmarked member. -/
theorem exists_Os_of_large (u : A → ℕ) (t : ℕ) (κ : Key S) (hlarge : ¬ cs S M u κ ≤ t)
    (hX : (Xs S M u t).encard < cs S M u κ) : ∃ a, key S M u a = κ ∧ a ∈ Os S M u t := by
  by_contra hcon
  have hsub : {a | key S M u a = κ} ⊆ Xs S M u t := by
    intro a ha
    by_contra hx
    have ha' : key S M u a = κ := ha
    exact hcon ⟨a, ha', by rw [ha']; exact hlarge, hx⟩
  exact absurd (Set.encard_le_encard hsub) (not_le.mpr hX)

/-- A large edge class whose type is fixed at its first end has an unmarked vertex at that end. -/
theorem exists_Os_of_large_edge (u : A → ℕ) (t b : ℕ) (hb : ∀ a, u a ≤ b) (κ κ' : Key S)
    (τ : Ty S) (hτ : τ ∈ κ.2.2) (hlarge : ¬ cs S M u κ ≤ t) (hXf : (Xs S M u t).Finite)
    (hX : (Xs S M u t).encard * (b : ℕ∞) < EC S M u κ τ κ') :
    ∃ a b', key S M u a = κ ∧ key S M u b' = κ' ∧ tpOf S M a b' = τ ∧ a ∈ Os S M u t := by
  by_contra hcon
  push_neg at hcon
  let Xf := hXf.toFinset.filter (fun a => key S M u a = κ)
  have hsub : {p : A × A | key S M u p.1 = κ ∧ key S M u p.2 = κ' ∧ tpOf S M p.1 p.2 = τ} ⊆
      ⋃ a ∈ Xf, (fun b' => (a, b')) '' {b' | tpOf S M a b' = τ} := by
    rintro ⟨a, b'⟩ ⟨h1, h2, h3⟩
    have hx : a ∈ Xs S M u t := by
      by_contra hx
      exact hcon a b' h1 h2 h3 ⟨by simp only [h1]; exact hlarge, hx⟩
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨a, Finset.mem_filter.mpr ⟨hXf.mem_toFinset.mpr hx, h1⟩, b', h3, rfl⟩
  have hle : EC S M u κ τ κ' ≤ (Xs S M u t).encard * (b : ℕ∞) := by
    calc EC S M u κ τ κ' ≤ (⋃ a ∈ Xf, (fun b' => (a, b')) '' {b' | tpOf S M a b' = τ}).encard :=
          Set.encard_le_encard hsub
      _ ≤ ∑ a ∈ Xf, ((fun b' => (a, b')) '' {b' | tpOf S M a b' = τ}).encard :=
          encard_biUnion_le _ _
      _ ≤ ∑ _a ∈ Xf, (b : ℕ∞) := by
          apply Finset.sum_le_sum
          intro a ha
          have hk : key S M u a = κ := (Finset.mem_filter.mp ha).2
          have hinj : Function.Injective (fun b' : A => (a, b')) :=
            fun b1 b2 h => (Prod.mk.inj h).2
          rw [hinj.encard_image]
          have hmk : mask S M u a = κ.2.2 := congrArg (fun κ : Key S => κ.2.2) hk
          have hm : τ ∈ mask S M u a := by rw [hmk]; exact hτ
          exact (mem_mask.mp hm).trans (by exact_mod_cast hb a)
      _ = (Xf.card : ℕ∞) * (b : ℕ∞) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Xs S M u t).encard * (b : ℕ∞) := by
          rw [hXf.encard_eq_coe_toFinset_card]
          gcongr
          exact Finset.filter_subset _ _
  exact absurd hle (not_le.mpr hX)
end Bounds
/-! ## Failing tests bound the degree -/

section Fail

variable {S : Sys} {A : Type} {M : ℕ → List A → Prop}

/-- A failing test at a small class: every neighbour of that type is in the core or marked. -/
theorem fail_small_bound (u : A → ℕ) (t : ℕ) (h : A) (τ : Ty S)
    (hfail : ¬ ∃ h0 a, key S M u h0 = key S M u h ∧ a ∈ Os S M u t ∧ tpOf S M h0 a = τ) :
    prof S M h τ ≤ (Hs S M u t).encard + (Xs S M u t).encard := by
  calc prof S M h τ ≤ (Hs S M u t ∪ Xs S M u t).encard := by
        apply Set.encard_le_encard
        intro a ha
        by_contra hn
        simp only [Set.mem_union, not_or] at hn
        exact hfail ⟨h, a, rfl, ⟨hn.1, hn.2⟩, ha⟩
    _ ≤ _ := Set.encard_union_le _ _

/-- A failing test at a large class: every neighbour of that type is in the core or in a large
class whose edge class is small. -/
theorem fail_large_bound (u : A → ℕ) (t : ℕ) (a : A) (hu : 1 ≤ u a) (τ : Ty S)
    (hτ : τ ∉ mask S M u a)
    (hgapE : ∀ κ τ κ', EC S M u κ τ κ' ≤ t ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ EC S M u κ τ κ')
    (hfail : ∀ b, ¬ cs S M u (key S M u b) ≤ t → compatK S (key S M u a) τ (key S M u b) →
      τ.rev ∈ mask S M u b ∧ EC S M u (key S M u a) τ (key S M u b) < ((t ^ 8 : ℕ) : ℕ∞)) :
    prof S M a τ ≤ (Hs S M u t).encard + ((Fintype.card (Key S) * t : ℕ) : ℕ∞) := by
  obtain ⟨hdia, -, -, -⟩ := unb_props hu hτ
  let I : Finset (Key S) := Finset.univ.filter (fun κ' => EC S M u (key S M u a) τ κ' ≤ t)
  have hsub : {b | tpOf S M a b = τ} ⊆
      Hs S M u t ∪ ⋃ κ' ∈ I, {b | key S M u b = κ' ∧ tpOf S M a b = τ} := by
    intro b hb
    have hb' : tpOf S M a b = τ := hb
    by_cases hbH : b ∈ Hs S M u t
    · exact Or.inl hbH
    · right
      simp only [Set.mem_iUnion]
      refine ⟨key S M u b, ?_, rfl, hb'⟩
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcomp : compatK S (key S M u a) τ (key S M u b) := by
        refine ⟨hdia, ?_, ?_, ?_, ?_⟩
        · rw [← hb']
          rfl
        · rw [← hb']
          rfl
        · show τ ∈ supp S M a
          rw [mem_supp, prof_ne_zero_iff]
          exact ⟨b, hb'⟩
        · show τ.rev ∈ supp S M b
          rw [mem_supp, prof_ne_zero_iff]
          exact ⟨a, by rw [← hb', tpOf_rev]⟩
      obtain ⟨-, h2⟩ := hfail b hbH hcomp
      rcases hgapE (key S M u a) τ (key S M u b) with h | h
      · exact h
      · exact absurd h (not_le.mpr h2)
  calc prof S M a τ ≤ (Hs S M u t ∪ ⋃ κ' ∈ I, {b | key S M u b = κ' ∧ tpOf S M a b = τ}).encard :=
        Set.encard_le_encard hsub
    _ ≤ (Hs S M u t).encard + (⋃ κ' ∈ I, {b | key S M u b = κ' ∧ tpOf S M a b = τ}).encard :=
        Set.encard_union_le _ _
    _ ≤ (Hs S M u t).encard + ((Fintype.card (Key S) * t : ℕ) : ℕ∞) := by
        apply add_le_add le_rfl
        calc (⋃ κ' ∈ I, {b | key S M u b = κ' ∧ tpOf S M a b = τ}).encard
            ≤ ∑ κ' ∈ I, {b | key S M u b = κ' ∧ tpOf S M a b = τ}.encard :=
              encard_biUnion_le _ _
          _ ≤ ∑ _κ' ∈ I, (t : ℕ∞) := Finset.sum_le_sum (fun κ' hκ' =>
              (encard_nbr_le_EC u a τ κ').trans (Finset.mem_filter.mp hκ').2)
          _ = (I.card : ℕ∞) * t := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((Fintype.card (Key S) * t : ℕ) : ℕ∞) := by
              push_cast
              gcongr
              exact_mod_cast Finset.card_le_univ I

/-- **A failing test.** If some test fails, some class has an unbounded coordinate whose degree is
bounded at all its members. -/
theorem exists_fail (u : A → ℕ) (t : ℕ) (hu : ∀ a, 1 ≤ u a)
    (hgapE : ∀ κ τ κ', EC S M u κ τ κ' ≤ t ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ EC S M u κ τ κ')
    (hnot : ¬ TestsOK S M u t) :
    ∃ a0 τ0, τ0 ∉ mask S M u a0 ∧ ∀ a, key S M u a = key S M u a0 →
      prof S M a τ0 ≤ (Hs S M u t).encard + (Xs S M u t).encard +
        ((Fintype.card (Key S) * t : ℕ) : ℕ∞) := by
  unfold TestsOK at hnot
  rw [not_and_or] at hnot
  rcases hnot with h1 | h2
  · simp only [not_forall, exists_prop] at h1
    obtain ⟨h, -, τ, hτ, hall⟩ := h1
    refine ⟨h, τ, hτ, fun a ha => ?_⟩
    have := fail_small_bound u t a τ (by
      rintro ⟨h0, a', hk, ho, ht⟩
      exact hall ⟨h0, a', hk.trans ha, ho, ht⟩)
    exact this.trans le_self_add
  · simp only [not_forall, exists_prop] at h2
    obtain ⟨a, -, τ, hτ, hall⟩ := h2
    refine ⟨a, τ, hτ, fun a' ha' => ?_⟩
    have hτ' : τ ∉ mask S M u a' := by rw [key_mask ha']; exact hτ
    have := fail_large_bound u t a' (hu a') τ hτ' hgapE (by
      intro b hb hc
      rw [ha'] at hc ⊢
      by_contra hn
      rw [not_and_or, not_lt] at hn
      exact hall ⟨b, hb, hc, by
        rcases hn with hn | hn
        · exact Or.inl hn
        · exact Or.inr hn⟩)
    calc prof S M a' τ ≤ _ := this
      _ ≤ _ := by
          rw [add_assoc]
          exact add_le_add le_rfl le_add_self

end Fail

/-! ## Re-rounding a class and the potential -/

section Potential

variable {S : Sys} {A : Type} {M : ℕ → List A → Prop}

/-- **Re-rounding a class** with the lower bound `W`: every member gets a threshold in
`[W, W^{c^{|Ty|}}]` with the rounding gap; the other vertices keep theirs. -/
theorem exists_reround (c : ℕ) (hc : 1 ≤ c) (u : A → ℕ) (κ : Key S) (W : ℕ) (hW : 1 ≤ W) :
    ∃ u' : A → ℕ, (∀ a, key S M u a ≠ κ → u' a = u a) ∧
      ∀ a, key S M u a = κ → W ≤ u' a ∧ u' a ≤ W ^ (c ^ Fintype.card (Ty S)) ∧
        ∀ τ, prof S M a τ ≤ u' a ∨ ((u' a ^ c : ℕ) : ℕ∞) ≤ prof S M a τ := by
  have h := fun a => exists_round (prof S M a) W c hW hc
  choose g hg using h
  refine ⟨fun a => if key S M u a = κ then g a else u a, ?_, ?_⟩
  · intro a ha
    simp [ha]
  · intro a ha
    simp only [ha, if_true]
    exact hg a

/-- The weight of a key. -/
def wt (d : ℕ) (κ : Key S) : ℕ := (2 ^ d + 1) ^ (d - κ.2.2.card)

variable (S M) in
/-- The potential of a state: the total weight of the realized keys. -/
def Φ (d : ℕ) (u : A → ℕ) : ℕ :=
  ∑ κ ∈ Finset.univ.filter (fun κ : Key S => ∃ a, key S M u a = κ), wt d κ

theorem Φ_le (d : ℕ) (u : A → ℕ) :
    Φ S M d u ≤ Fintype.card (Key S) * (2 ^ d + 1) ^ d := by
  unfold Φ
  calc ∑ κ ∈ Finset.univ.filter (fun κ : Key S => ∃ a, key S M u a = κ), wt d κ
      ≤ ∑ _κ : Key S, (2 ^ d + 1) ^ d := by
        apply (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        apply Finset.sum_le_sum
        intro κ _
        exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _)
    _ = Fintype.card (Key S) * (2 ^ d + 1) ^ d := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-- **The potential decreases** when the members of one realized class move to keys with the same
unary type and support and strictly larger masks. -/
theorem Φ_lt (d : ℕ) (hd : Fintype.card (Ty S) ≤ d) (u u' : A → ℕ) (κ0 : Key S)
    (hκ0 : ∃ a, key S M u a = κ0)
    (hout : ∀ a, key S M u a ≠ κ0 → key S M u' a = key S M u a)
    (hin : ∀ a, key S M u a = κ0 → (key S M u' a).1 = κ0.1 ∧ (key S M u' a).2.1 = κ0.2.1 ∧
      κ0.2.2 ⊂ (key S M u' a).2.2) :
    Φ S M d u' < Φ S M d u := by
  set R := Finset.univ.filter (fun κ : Key S => ∃ a, key S M u a = κ)
  set R' := Finset.univ.filter (fun κ : Key S => ∃ a, key S M u' a = κ)
  set N := Finset.univ.filter (fun κ : Key S => κ.1 = κ0.1 ∧ κ.2.1 = κ0.2.1 ∧ κ0.2.2 ⊂ κ.2.2)
  have hR0 : κ0 ∈ R := by simp [R, hκ0]
  have hsub : R' ⊆ R.erase κ0 ∪ N := by
    intro κ hκ
    simp only [R', Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    obtain ⟨a, rfl⟩ := hκ
    rw [Finset.mem_union]
    by_cases ha : key S M u a = κ0
    · right
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hin a ha
    · left
      rw [hout a ha]
      exact Finset.mem_erase.mpr ⟨ha, by simp [R]⟩
  have hN : ∑ κ ∈ N, wt d κ < wt d κ0 := by
    by_cases hNe : N = ∅
    · rw [hNe, Finset.sum_empty]
      exact Nat.pow_pos (Nat.succ_pos _)
    · obtain ⟨κ1, hκ1⟩ := Finset.nonempty_iff_ne_empty.mpr hNe
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hκ1
      have hj : κ0.2.2.card < d := by
        have := Finset.card_lt_card hκ1.2.2
        have := Finset.card_le_univ κ1.2.2
        omega
      have hcardN : N.card ≤ 2 ^ d := by
        calc N.card ≤ (Finset.univ : Finset (Finset (Ty S))).card := by
              apply Finset.card_le_card_of_injOn (fun κ : Key S => κ.2.2)
              · intro κ _
                exact Finset.mem_coe.mpr (Finset.mem_univ _)
              · intro κ hκ κ' hκ' h
                simp only [N, Finset.coe_filter, Finset.mem_univ, true_and,
                  Set.mem_setOf_eq] at hκ hκ'
                exact Prod.ext (hκ.1.trans hκ'.1.symm) (Prod.ext (hκ.2.1.trans hκ'.2.1.symm) h)
          _ = 2 ^ Fintype.card (Ty S) := by rw [Finset.card_univ, Fintype.card_finset]
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      have hw : ∀ κ ∈ N, wt d κ ≤ (2 ^ d + 1) ^ (d - κ0.2.2.card - 1) := by
        intro κ hκ
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
        have := Finset.card_lt_card hκ.2.2
        exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      calc ∑ κ ∈ N, wt d κ ≤ ∑ _κ ∈ N, (2 ^ d + 1) ^ (d - κ0.2.2.card - 1) :=
            Finset.sum_le_sum hw
        _ = N.card * (2 ^ d + 1) ^ (d - κ0.2.2.card - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ d * (2 ^ d + 1) ^ (d - κ0.2.2.card - 1) := by gcongr
        _ < (2 ^ d + 1) * (2 ^ d + 1) ^ (d - κ0.2.2.card - 1) := by
            apply Nat.mul_lt_mul_of_pos_right (by omega)
            exact Nat.pow_pos (Nat.succ_pos _)
        _ = wt d κ0 := by
            unfold wt
            rw [← pow_succ']
            congr 1
            omega
  calc Φ S M d u' = ∑ κ ∈ R', wt d κ := rfl
    _ ≤ ∑ κ ∈ R.erase κ0 ∪ N, wt d κ := Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ κ ∈ R.erase κ0, wt d κ + ∑ κ ∈ N, wt d κ := by
        rw [← Finset.sum_union_inter]
        exact Nat.le_add_right _ _
    _ < ∑ κ ∈ R.erase κ0, wt d κ + wt d κ0 := by omega
    _ = Φ S M d u := by
        rw [add_comm, Finset.add_sum_erase _ _ hR0]
        rfl

end Potential

/-! ## Numerical facts -/

theorem key_pot_le (d : ℕ) : d * 4 ^ d * (2 ^ d + 1) ^ d ≤ s0 d := by
  unfold s0
  have h1 : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have h2 : 2 ^ d + 1 ≤ 2 ^ (d + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := d)
    omega
  have h3 : (4 : ℕ) ^ d = 2 ^ (2 * d) := by rw [pow_mul]; norm_num
  calc d * 4 ^ d * (2 ^ d + 1) ^ d ≤ 2 ^ d * 2 ^ (2 * d) * (2 ^ (d + 1)) ^ d := by
        rw [h3]
        gcongr
    _ = 2 ^ (d + 2 * d + (d + 1) * d) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (4 * (d + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem card_Key_le_s0 {S : Sys} {d : ℕ} (hd : Fintype.card (Ty S) ≤ d) :
    Fintype.card (Key S) ≤ s0 d := by
  have h := card_Key_le hd
  have h2 : 1 ≤ (2 ^ d + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc Fintype.card (Key S) ≤ d * 4 ^ d := h
    _ ≤ d * 4 ^ d * (2 ^ d + 1) ^ d := Nat.le_mul_of_pos_right _ h2
    _ ≤ s0 d := key_pot_le d
end AlgUpper

end OpenProblems
