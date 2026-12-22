import OpenProblems.AlgUpper.Norm
import OpenProblems.GRA.Tuples

/-!
# 001, upper bound: preprocessing arities

Paragraph "Preprocessing arities" of Section "Normalization and sections" of problem 001.
The distinct arities of the subterms of `T`, together with `0, 1, 2`, form `arSet T`; the arity `j`
is replaced by `π(j) = cpi T j`, its index in the sorted list. For a term of the fragment every
subterm of `compress T` has arity `π` of the arity of the corresponding subterm (`arity_recast`),
and `compress T` is satisfiable iff `T` is (`sat_compress_iff`): a model of `T` is restricted to
sections at a leading tuple of length `δ(j) = j - π(j)` (the same tuple for the same difference,
taken from the witness), and a model of `compress T` is extended by ignoring the leading
coordinates. The arities after preprocessing are at most `T.size + 2` (`arity_compress_le`).
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

open Dissertation GRA GRA.Term

variable {τ : Vocab}

/-! ## The index map `π` -/

section Pi

variable (T : Term τ)

theorem mem_arSet {ψ : Term τ} (h : ψ ∈ Ord.subterms T) : ψ.arity ∈ arSet T := by
  simp only [arSet, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inl ⟨ψ, h, rfl⟩

theorem zero_mem_arSet : 0 ∈ arSet T := by simp [arSet]

theorem one_mem_arSet : 1 ∈ arSet T := by simp [arSet]

theorem two_mem_arSet : 2 ∈ arSet T := by simp [arSet]

theorem cpi_le (j : ℕ) : cpi T j ≤ j := by
  unfold cpi
  calc ((arSet T).filter (· < j)).card ≤ (Finset.range j).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter] at hx
        simp [hx.2]
    _ = j := Finset.card_range j

theorem cpi_mono {a b : ℕ} (h : a ≤ b) : cpi T a ≤ cpi T b := by
  unfold cpi
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, by omega⟩

theorem cpi_lt {a b : ℕ} (ha : a ∈ arSet T) (h : a < b) : cpi T a < cpi T b := by
  unfold cpi
  apply Finset.card_lt_card
  refine ⟨?_, fun hsub => ?_⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  · have : a ∈ (arSet T).filter (· < b) := by simp [ha, h]
    have := hsub this
    simp at this

theorem cpi_inj {a b : ℕ} (ha : a ∈ arSet T) (hb : b ∈ arSet T) : cpi T a = cpi T b ↔ a = b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd h (cpi_lt T ha h').ne
    · exact h'
    · exact absurd h (cpi_lt T hb h').ne'
  · rintro rfl
    rfl

theorem cpi_zero : cpi T 0 = 0 := by simp [cpi]

theorem cpi_one : cpi T 1 = 1 := by
  have h1 := cpi_lt T (zero_mem_arSet T) (show 0 < 1 by omega)
  have h2 := cpi_le T 1
  rw [cpi_zero] at h1
  omega

theorem cpi_two : cpi T 2 = 2 := by
  have h1 := cpi_lt T (one_mem_arSet T) (show 1 < 2 by omega)
  have h2 := cpi_le T 2
  rw [cpi_one] at h1
  omega

theorem one_le_cpi_iff {a : ℕ} (_ha : a ∈ arSet T) : 1 ≤ cpi T a ↔ 1 ≤ a := by
  constructor
  · intro h
    by_contra h'
    have : a = 0 := by omega
    rw [this, cpi_zero] at h
    omega
  · intro h
    have := cpi_lt T (zero_mem_arSet T) (show 0 < a by omega)
    rw [cpi_zero] at this
    omega

theorem two_le_cpi_iff {a : ℕ} (_ha : a ∈ arSet T) : 2 ≤ cpi T a ↔ 2 ≤ a := by
  constructor
  · intro h
    by_contra h'
    have := cpi_mono T (show a ≤ 1 by omega)
    rw [cpi_one] at this
    omega
  · intro h
    have := cpi_mono T h
    rw [cpi_two] at this
    exact this

theorem cpi_eq_one_iff {a : ℕ} (ha : a ∈ arSet T) : cpi T a = 1 ↔ a = 1 := by
  have := cpi_inj T ha (one_mem_arSet T)
  rwa [cpi_one] at this

theorem cpi_pred {j : ℕ} (hj : 1 ≤ j) (h' : j - 1 ∈ arSet T) : cpi T (j - 1) + 1 = cpi T j := by
  unfold cpi
  have : (arSet T).filter (· < j) = insert (j - 1) ((arSet T).filter (· < j - 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxj⟩
      by_cases hx' : x = j - 1
      · exact Or.inl hx'
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (rfl | ⟨hx, hxj⟩)
      · exact ⟨h', by omega⟩
      · exact ⟨hx, by omega⟩
  rw [this, Finset.card_insert_of_notMem (by simp)]

/-- `δ(j) = j - π(j)`, the length of the removed leading part. -/
def dl (j : ℕ) : ℕ := j - cpi T j

theorem dl_add (j : ℕ) : dl T j + cpi T j = j := by
  have := cpi_le T j
  unfold dl
  omega

theorem dl_pred {j : ℕ} (hj : 1 ≤ j) (h' : j - 1 ∈ arSet T) : dl T (j - 1) = dl T j := by
  have := cpi_pred T hj h'
  have h1 := cpi_le T j
  have h2 := cpi_le T (j - 1)
  unfold dl
  omega

theorem dl_one : dl T 1 = 0 := by simp [dl, cpi_one]

theorem cpi_lt_card {a : ℕ} (ha : a ∈ arSet T) : cpi T a < (arSet T).card := by
  unfold cpi
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
  have := hsub ha
  simp at this

theorem card_arSet_le : (arSet T).card ≤ T.size + 3 := by
  unfold arSet
  calc (((Ord.subterms T).map arity).toFinset ∪ {0, 1, 2}).card
      ≤ ((Ord.subterms T).map arity).toFinset.card + ({0, 1, 2} : Finset ℕ).card :=
        Finset.card_union_le _ _
    _ ≤ ((Ord.subterms T).map arity).length + 3 := by
        gcongr
        · exact List.toFinset_card_le _
        · exact Finset.card_le_three
    _ = T.size + 3 := by simp [Ord.length_subterms]

end Pi

/-! ## Arities after preprocessing -/

/-- All subterm arities of `ψ` lie in `arSet T`. -/
def ArIn (T ψ : Term τ) : Prop := ∀ φ ∈ Ord.subterms ψ, φ.arity ∈ arSet T

theorem arIn_self {T : Term τ} : ArIn T T := fun _ h => mem_arSet T h

theorem ArIn.self {T ψ : Term τ} (h : ArIn T ψ) : ψ.arity ∈ arSet T :=
  h ψ (Ord.mem_subterms_self ψ)

theorem ArIn.of_sub {T ψ χ : Term τ} (h : ArIn T ψ)
    (hsub : ∀ φ, φ ∈ Ord.subterms χ → φ ∈ Ord.subterms ψ) : ArIn T χ :=
  fun φ hφ => h φ (hsub φ hφ)

theorem arity_recast (T : Term τ) : ∀ ψ : Term τ, ArIn T ψ → ψ.Uses Alg.algOps →
    (recast T ψ).arity = cpi T ψ.arity := by
  intro ψ
  induction ψ with
  | atom R => intro _ _; rfl
  | diag => intro _ hU; simp [Term.Uses, Alg.algOps] at hU
  | swap ψ ih =>
    intro hA hU
    exact ih (hA.of_sub fun φ h => by simp [Ord.subterms, h]) hU.2
  | eq ψ ih =>
    intro hA hU
    exact ih (hA.of_sub fun φ h => by simp [Ord.subterms, h]) hU.2
  | subst ψ ih => intro _ hU; simp [Term.Uses, Alg.algOps] at hU
  | neg ψ ih =>
    intro hA hU
    exact ih (hA.of_sub fun φ h => by simp [Ord.subterms, h]) hU.2
  | join S U ihS ihU => intro _ hU; simp [Term.Uses, Alg.algOps] at hU
  | proj ψ ih =>
    intro hA hU
    have hψ : ArIn T ψ := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    show (recast T ψ).arity - 1 = cpi T (ψ.arity - 1)
    rw [ih hψ hU.2]
    rcases Nat.eq_zero_or_pos ψ.arity with h0 | h0
    · rw [h0, cpi_zero]
    · have := cpi_pred T h0 hA.self
      omega
  | cyl S U ihS ihU =>
    intro hA hU
    have hS : ArIn T S := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    have hU' : ArIn T U := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    show (if 1 ≤ (recast T S).arity ∧ (recast T U).arity = 1 then (recast T S).arity
      else if (recast T S).arity = 1 ∧ 1 ≤ (recast T U).arity then (recast T U).arity else 0) =
      cpi T (if 1 ≤ S.arity ∧ U.arity = 1 then S.arity
      else if S.arity = 1 ∧ 1 ≤ U.arity then U.arity else 0)
    rw [ihS hS hU.2.1, ihU hU' hU.2.2]
    simp only [one_le_cpi_iff T hS.self, cpi_eq_one_iff T hU'.self, cpi_eq_one_iff T hS.self,
      one_le_cpi_iff T hU'.self]
    split_ifs <;> simp [cpi_zero]
  | inter S U ihS ihU =>
    intro hA hU
    have hS : ArIn T S := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    have hU' : ArIn T U := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    show (if (recast T S).arity = (recast T U).arity then (recast T S).arity else 0) =
      cpi T (if S.arity = U.arity then S.arity else 0)
    rw [ihS hS hU.2.1, ihU hU' hU.2.2]
    simp only [cpi_inj T hS.self hU'.self]
    split_ifs <;> simp [cpi_zero]
  | test S U ihS ihU => intro _ hU; simp [Term.Uses, Alg.algOps] at hU

theorem subterms_recast (T : Term τ) : ∀ ψ : Term τ,
    Ord.subterms (recast T ψ) = (Ord.subterms ψ).map (recast T) := by
  intro ψ
  induction ψ with
  | atom R => rfl
  | diag => rfl
  | swap ψ ih => simp [recast, Ord.subterms, ih]
  | eq ψ ih => simp [recast, Ord.subterms, ih]
  | subst ψ ih => simp [recast, Ord.subterms, ih]
  | neg ψ ih => simp [recast, Ord.subterms, ih]
  | join S U ihS ihU => simp [recast, Ord.subterms, ihS, ihU]
  | proj ψ ih => simp [recast, Ord.subterms, ih]
  | cyl S U ihS ihU => simp [recast, Ord.subterms, ihS, ihU]
  | inter S U ihS ihU => simp [recast, Ord.subterms, ihS, ihU]
  | test S U ihS ihU => simp [recast, Ord.subterms, ihS, ihU]

theorem size_recast (T : Term τ) : ∀ ψ : Term τ, (recast T ψ).size = ψ.size := by
  intro ψ
  induction ψ <;> simp [recast, Term.size, *]

theorem uses_recast (T : Term τ) {ops : Op → Prop} : ∀ ψ : Term τ, ψ.Uses ops →
    (recast T ψ).Uses ops := by
  intro ψ
  induction ψ with
  | atom R => intro h; trivial
  | diag => intro h; exact h
  | swap ψ ih => intro h; exact ⟨h.1, ih h.2⟩
  | eq ψ ih => intro h; exact ⟨h.1, ih h.2⟩
  | subst ψ ih => intro h; exact ⟨h.1, ih h.2⟩
  | neg ψ ih => intro h; exact ⟨h.1, ih h.2⟩
  | join S U ihS ihU => intro h; exact ⟨h.1, ihS h.2.1, ihU h.2.2⟩
  | proj ψ ih => intro h; exact ⟨h.1, ih h.2⟩
  | cyl S U ihS ihU => intro h; exact ⟨h.1, ihS h.2.1, ihU h.2.2⟩
  | inter S U ihS ihU => intro h; exact ⟨h.1, ihS h.2.1, ihU h.2.2⟩
  | test S U ihS ihU => intro h; exact ⟨h.1, ihS h.2.1, ihU h.2.2⟩

theorem uses_compress {T : Term τ} (hT : T.Uses Alg.algOps) : (compress T).Uses Alg.algOps :=
  uses_recast T T hT

theorem size_compress (T : Term τ) : (compress T).size = T.size := size_recast T T

theorem subterms_trans {T ψ χ : Term τ} (h1 : ψ ∈ Ord.subterms T) (h2 : χ ∈ Ord.subterms ψ) :
    χ ∈ Ord.subterms T := by
  induction T with
  | atom R => simp [Ord.subterms] at h1; subst h1; exact h2
  | diag => simp [Ord.subterms] at h1; subst h1; exact h2
  | swap T ih =>
    simp only [Ord.subterms, List.mem_cons] at h1 ⊢
    rcases h1 with rfl | h1
    · simpa [Ord.subterms] using h2
    · exact Or.inr (ih h1)
  | eq T ih =>
    simp only [Ord.subterms, List.mem_cons] at h1 ⊢
    rcases h1 with rfl | h1
    · simpa [Ord.subterms] using h2
    · exact Or.inr (ih h1)
  | subst T ih =>
    simp only [Ord.subterms, List.mem_cons] at h1 ⊢
    rcases h1 with rfl | h1
    · simpa [Ord.subterms] using h2
    · exact Or.inr (ih h1)
  | neg T ih =>
    simp only [Ord.subterms, List.mem_cons] at h1 ⊢
    rcases h1 with rfl | h1
    · simpa [Ord.subterms] using h2
    · exact Or.inr (ih h1)
  | join S U ihS ihU =>
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at h1 ⊢
    rcases h1 with rfl | h1 | h1
    · simpa [Ord.subterms] using h2
    · exact Or.inr (Or.inl (ihS h1))
    · exact Or.inr (Or.inr (ihU h1))
  | proj T ih =>
    simp only [Ord.subterms, List.mem_cons] at h1 ⊢
    rcases h1 with rfl | h1
    · simpa [Ord.subterms] using h2
    · exact Or.inr (ih h1)
  | cyl S U ihS ihU =>
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at h1 ⊢
    rcases h1 with rfl | h1 | h1
    · simpa [Ord.subterms] using h2
    · exact Or.inr (Or.inl (ihS h1))
    · exact Or.inr (Or.inr (ihU h1))
  | inter S U ihS ihU =>
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at h1 ⊢
    rcases h1 with rfl | h1 | h1
    · simpa [Ord.subterms] using h2
    · exact Or.inr (Or.inl (ihS h1))
    · exact Or.inr (Or.inr (ihU h1))
  | test S U ihS ihU =>
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at h1 ⊢
    rcases h1 with rfl | h1 | h1
    · simpa [Ord.subterms] using h2
    · exact Or.inr (Or.inl (ihS h1))
    · exact Or.inr (Or.inr (ihU h1))

theorem uses_of_mem_subterms {ops : Op → Prop} {T ψ : Term τ} (hT : T.Uses ops)
    (h : ψ ∈ Ord.subterms T) : ψ.Uses ops := by
  induction T with
  | atom R => simp [Ord.subterms] at h; subst h; exact hT
  | diag => simp [Ord.subterms] at h; subst h; exact hT
  | swap T ih =>
    simp only [Ord.subterms, List.mem_cons] at h
    rcases h with rfl | h
    · exact hT
    · exact ih hT.2 h
  | eq T ih =>
    simp only [Ord.subterms, List.mem_cons] at h
    rcases h with rfl | h
    · exact hT
    · exact ih hT.2 h
  | subst T ih =>
    simp only [Ord.subterms, List.mem_cons] at h
    rcases h with rfl | h
    · exact hT
    · exact ih hT.2 h
  | neg T ih =>
    simp only [Ord.subterms, List.mem_cons] at h
    rcases h with rfl | h
    · exact hT
    · exact ih hT.2 h
  | join S U ihS ihU =>
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact hT
    · exact ihS hT.2.1 h
    · exact ihU hT.2.2 h
  | proj T ih =>
    simp only [Ord.subterms, List.mem_cons] at h
    rcases h with rfl | h
    · exact hT
    · exact ih hT.2 h
  | cyl S U ihS ihU =>
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact hT
    · exact ihS hT.2.1 h
    · exact ihU hT.2.2 h
  | inter S U ihS ihU =>
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact hT
    · exact ihS hT.2.1 h
    · exact ihU hT.2.2 h
  | test S U ihS ihU =>
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact hT
    · exact ihS hT.2.1 h
    · exact ihU hT.2.2 h

/-- **The arities after preprocessing are linear in the input length.** -/
theorem arity_compress_le {T : Term τ} (hT : T.Uses Alg.algOps) {φ : Term (cvoc T)}
    (h : φ ∈ Ord.subterms (compress T)) : φ.arity ≤ T.size + 2 := by
  rw [compress, subterms_recast, List.mem_map] at h
  obtain ⟨ψ, hψ, rfl⟩ := h
  have hA : ArIn T ψ := fun χ hχ => mem_arSet T (subterms_trans hψ hχ)
  rw [arity_recast T ψ hA (uses_of_mem_subterms hT hψ)]
  have := cpi_lt_card T hA.self
  have := card_arSet_le T
  omega

/-! ## Sections at leading tuples -/

section Sections

variable {A : Type}

theorem sw_append_left (W : List A) {l : List A} (h : 2 ≤ l.length) :
    sw (W ++ l) = W ++ sw l := by
  obtain ⟨l0, a, b, rfl⟩ := exists_append_pair h
  rw [← List.append_assoc, sw_append_pair, sw_append_pair, List.append_assoc]

theorem getLast?_append_left (W : List A) {l : List A} (h : l ≠ []) :
    (W ++ l).getLast? = l.getLast? := by
  rcases eq_nil_or_snoc l with rfl | ⟨l0, x, rfl⟩
  · exact absurd rfl h
  · rw [← List.append_assoc, getLast?_snoc, getLast?_snoc]

/-- **Sections.** If the atoms of the preprocessed vocabulary are interpreted by the sections of an
original structure at leading tuples `w (δ j)` (one tuple for each difference `δ = j - π(j)`), then
every subterm of the fragment denotes the corresponding section. -/
theorem holds_recast (T : Term τ) {I : τ.Interp A} {I' : (cvoc T).Interp A} (w : ℕ → List A)
    (hw : ∀ e, (w e).length = e)
    (hat : ∀ (R : τ.Sym) (l' : List A), Holds I' (atom R : Term (cvoc T)) l' ↔
      Holds I (atom R) (w (dl T (τ.arity R)) ++ l')) :
    ∀ ψ : Term τ, ArIn T ψ → ψ.Uses Alg.algOps →
      ∀ l' : List A, Holds I' (recast T ψ) l' ↔ Holds I ψ (w (dl T ψ.arity) ++ l') := by
  intro ψ
  induction ψ with
  | atom R => intro _ _ l'; exact hat R l'
  | diag => intro _ hU; simp [Term.Uses, Alg.algOps] at hU
  | swap ψ ih =>
    intro hA hU l'
    have hψ : ArIn T ψ := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    have har := arity_recast T ψ hψ hU.2
    have ih' := ih hψ hU.2
    show Holds I' (swap (recast T ψ)) l' ↔ Holds I (swap ψ) (w (dl T ψ.arity) ++ l')
    rw [holds_swap_iff, holds_swap_iff, har]
    have hd := dl_add T ψ.arity
    by_cases h2 : 2 ≤ ψ.arity
    · have h2' : 2 ≤ cpi T ψ.arity := (two_le_cpi_iff T hψ.self).mpr h2
      rw [if_pos h2', if_pos h2]
      constructor
      · rintro ⟨hl, h⟩
        refine ⟨by simp only [List.length_append, hw]; omega, ?_⟩
        rw [sw_append_left _ hl]
        exact (ih' _).mp h
      · rintro ⟨-, h⟩
        have hlen := holds_length ψ h
        rw [length_sw, List.length_append, hw] at hlen
        have hl : 2 ≤ l'.length := by omega
        rw [sw_append_left _ hl] at h
        exact ⟨hl, (ih' _).mpr h⟩
    · have h2' : ¬ 2 ≤ cpi T ψ.arity := fun h => h2 ((two_le_cpi_iff T hψ.self).mp h)
      rw [if_neg h2', if_neg h2]
      exact ih' l'
  | eq ψ ih =>
    intro hA hU l'
    have hψ : ArIn T ψ := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    have har := arity_recast T ψ hψ hU.2
    have ih' := ih hψ hU.2
    show Holds I' (eq (recast T ψ)) l' ↔ Holds I (eq ψ) (w (dl T ψ.arity) ++ l')
    rw [holds_eq_iff, holds_eq_iff, har, ih']
    apply and_congr_right
    intro h
    have hlen := holds_length ψ h
    rw [List.length_append, hw] at hlen
    have hd := dl_add T ψ.arity
    have e2 := two_le_cpi_iff T hψ.self
    constructor
    · intro H h2
      have hl : 2 ≤ l'.length := by have := e2.mpr h2; omega
      refine ⟨by simp only [List.length_append, hw]; omega, ?_⟩
      rw [sw_append_left _ hl, (H (e2.mpr h2)).2]
    · intro H h2
      have h2' := e2.mp h2
      have hl : 2 ≤ l'.length := by omega
      refine ⟨hl, ?_⟩
      have := (H h2').2
      rw [sw_append_left _ hl] at this
      exact List.append_cancel_left this
  | subst ψ ih => intro _ hU; simp [Term.Uses, Alg.algOps] at hU
  | neg ψ ih =>
    intro hA hU l'
    have hψ : ArIn T ψ := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    have har := arity_recast T ψ hψ hU.2
    have ih' := ih hψ hU.2
    show (l'.length = (recast T ψ).arity ∧ ¬ Holds I' (recast T ψ) l') ↔
      ((w (dl T ψ.arity) ++ l').length = ψ.arity ∧ ¬ Holds I ψ (w (dl T ψ.arity) ++ l'))
    rw [har, ih', List.length_append, hw]
    have := dl_add T ψ.arity
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  | join S U ihS ihU => intro _ hU; simp [Term.Uses, Alg.algOps] at hU
  | proj ψ ih =>
    intro hA hU l'
    have hψ : ArIn T ψ := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    have har := arity_recast T ψ hψ hU.2
    have ih' := ih hψ hU.2
    show Holds I' (proj (recast T ψ)) l' ↔ Holds I (proj ψ) (w (dl T (ψ.arity - 1)) ++ l')
    rw [holds_proj_iff, holds_proj_iff, har]
    by_cases h1 : 1 ≤ ψ.arity
    · rw [if_pos ((one_le_cpi_iff T hψ.self).mpr h1), if_pos h1, dl_pred T h1 hA.self]
      simp only [ih', List.append_assoc]
    · rw [if_neg (fun h => h1 ((one_le_cpi_iff T hψ.self).mp h)), if_neg h1,
        show ψ.arity - 1 = ψ.arity by omega]
      exact ih' l'
  | cyl S U ihS ihU =>
    intro hA hU l'
    have hS : ArIn T S := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    have hU' : ArIn T U := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    have harS := arity_recast T S hS hU.2.1
    have harU := arity_recast T U hU' hU.2.2
    have ihS' := ihS hS hU.2.1
    have ihU' := ihU hU' hU.2.2
    have hw0 : w (dl T 1) = [] := List.eq_nil_of_length_eq_zero (by rw [hw, dl_one])
    have c1 := one_le_cpi_iff T hS.self
    have c2 := cpi_eq_one_iff T hU'.self
    have c3 := cpi_eq_one_iff T hS.self
    have c4 := one_le_cpi_iff T hU'.self
    show Holds I' (cyl (recast T S) (recast T U)) l' ↔
      Holds I (cyl S U) (w (dl T (cyl S U).arity) ++ l')
    rw [holds_cyl_iff, holds_cyl_iff, harS, harU]
    by_cases hA1 : 1 ≤ S.arity ∧ U.arity = 1
    · have hcyl : (cyl S U).arity = S.arity := by
        simp only [Term.arity]
        rw [if_pos hA1]
      rw [if_pos (show 1 ≤ cpi T S.arity ∧ cpi T U.arity = 1 by rw [c1, c2]; exact hA1),
        if_pos hA1, hcyl, ihS']
      apply and_congr_right
      intro h
      have hlen := holds_length S h
      rw [List.length_append, hw] at hlen
      have := dl_add T S.arity
      have := c1.mpr hA1.1
      have hne : l' ≠ [] := by
        intro h0
        rw [h0] at hlen
        simp only [List.length_nil] at hlen
        omega
      rw [getLast?_append_left _ hne]
      simp only [ihU', hA1.2, hw0, List.nil_append]
    · rw [if_neg (show ¬(1 ≤ cpi T S.arity ∧ cpi T U.arity = 1) by rw [c1, c2]; exact hA1),
        if_neg hA1]
      by_cases hB : S.arity = 1 ∧ 1 ≤ U.arity
      · have hcyl : (cyl S U).arity = U.arity := by
          simp only [Term.arity]
          rw [if_neg hA1, if_pos hB]
        rw [if_pos (show cpi T S.arity = 1 ∧ 1 ≤ cpi T U.arity by rw [c3, c4]; exact hB),
          if_pos hB, hcyl, ihU']
        apply and_congr_right
        intro h
        have hlen := holds_length U h
        rw [List.length_append, hw] at hlen
        have := dl_add T U.arity
        have := c4.mpr hB.2
        have hne : l' ≠ [] := by
          intro h0
          rw [h0] at hlen
          simp only [List.length_nil] at hlen
          omega
        rw [getLast?_append_left _ hne]
        simp only [ihS', hB.1, hw0, List.nil_append]
      · rw [if_neg (show ¬(cpi T S.arity = 1 ∧ 1 ≤ cpi T U.arity) by rw [c3, c4]; exact hB),
          if_neg hB]
  | inter S U ihS ihU =>
    intro hA hU l'
    have hS : ArIn T S := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    have hU' : ArIn T U := hA.of_sub fun φ h => by simp [Ord.subterms, h]
    have harS := arity_recast T S hS hU.2.1
    have harU := arity_recast T U hU' hU.2.2
    have ihS' := ihS hS hU.2.1
    have ihU' := ihU hU' hU.2.2
    show ((recast T S).arity = (recast T U).arity ∧ Holds I' (recast T S) l' ∧
        Holds I' (recast T U) l') ↔
      (S.arity = U.arity ∧ Holds I S (w (dl T (inter S U).arity) ++ l') ∧
        Holds I U (w (dl T (inter S U).arity) ++ l'))
    rw [harS, harU, cpi_inj T hS.self hU'.self]
    by_cases he : S.arity = U.arity
    · have hi : (inter S U).arity = S.arity := by
        simp only [Term.arity]
        rw [if_pos he]
      rw [hi, ihS', ihU', he]
    · simp [he]
  | test S U ihS ihU => intro _ hU; simp [Term.Uses, Alg.algOps] at hU

/-- A model of a term of the fragment restricts to a model of its preprocessed form. -/
theorem sat_compress_of_sat {T : Term τ} (hT : T.Uses Alg.algOps) (h : Sat T) :
    Sat (compress T) := by
  obtain ⟨A, ⟨a0⟩, I, l, hl⟩ := h
  have hlen := holds_length T hl
  have hd := dl_add T T.arity
  let w : ℕ → List A := fun e => if e = dl T T.arity then l.take (dl T T.arity)
    else List.replicate e a0
  have hw : ∀ e, (w e).length = e := by
    intro e
    simp only [w]
    split_ifs with he
    · rw [List.length_take, hlen, he]
      omega
    · simp
  let I' : (cvoc T).Interp A := fun R f =>
    Holds I (atom R) (w (dl T (τ.arity R)) ++ List.ofFn f)
  have hat : ∀ (R : τ.Sym) (l' : List A), Holds I' (atom R : Term (cvoc T)) l' ↔
      Holds I (atom R) (w (dl T (τ.arity R)) ++ l') := by
    intro R l'
    constructor
    · rintro ⟨h, hI⟩
      simp only [I'] at hI
      rwa [ofFn_get_cast] at hI
    · intro h
      have hlen' := holds_length (atom R : Term τ) h
      rw [List.length_append, hw] at hlen'
      have := dl_add T (τ.arity R)
      have hl' : l'.length = (cvoc T).arity R := by
        show l'.length = cpi T (τ.arity R)
        simp only [Term.arity] at hlen'
        omega
      refine ⟨hl', ?_⟩
      simp only [I']
      rw [ofFn_get_cast hl']
      exact h
  refine ⟨A, ⟨a0⟩, I', l.drop (dl T T.arity), ?_⟩
  refine (holds_recast T w hw hat T arIn_self hT _).mpr ?_
  have : w (dl T T.arity) = l.take (dl T T.arity) := by simp [w]
  rw [this, List.take_append_drop]
  exact hl

/-- A model of the preprocessed form extends to a model of the original term, by ignoring the
removed leading coordinates. -/
theorem sat_of_sat_compress {T : Term τ} (hT : T.Uses Alg.algOps) (h : Sat (compress T)) :
    Sat T := by
  obtain ⟨A, ⟨a0⟩, I', l', hl'⟩ := h
  let w : ℕ → List A := fun e => List.replicate e a0
  have hw : ∀ e, (w e).length = e := fun e => List.length_replicate
  let I : τ.Interp A := fun R f =>
    Holds I' (atom R : Term (cvoc T)) ((List.ofFn f).drop (dl T (τ.arity R)))
  have hat : ∀ (R : τ.Sym) (l' : List A), Holds I' (atom R : Term (cvoc T)) l' ↔
      Holds I (atom R) (w (dl T (τ.arity R)) ++ l') := by
    intro R l'
    constructor
    · intro h
      have hlen := holds_length (atom R : Term (cvoc T)) h
      have := dl_add T (τ.arity R)
      have hl : (w (dl T (τ.arity R)) ++ l').length = τ.arity R := by
        rw [List.length_append, hw, hlen]
        exact this
      refine ⟨hl, ?_⟩
      simp only [I]
      rw [ofFn_get_cast hl, List.drop_left' (hw _)]
      exact h
    · rintro ⟨h, hI⟩
      simp only [I] at hI
      rwa [ofFn_get_cast, List.drop_left' (hw _)] at hI
  refine ⟨A, ⟨a0⟩, I, w (dl T T.arity) ++ l', ?_⟩
  exact (holds_recast T w hw hat T arIn_self hT l').mp hl'

/-- **Preprocessing arities preserves satisfiability.** -/
theorem sat_compress_iff {T : Term τ} (hT : T.Uses Alg.algOps) : Sat (compress T) ↔ Sat T :=
  ⟨sat_of_sat_compress hT, sat_compress_of_sat hT⟩

end Sections
end AlgUpper

end OpenProblems
