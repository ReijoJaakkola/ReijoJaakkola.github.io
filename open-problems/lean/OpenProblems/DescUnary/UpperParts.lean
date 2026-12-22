import OpenProblems.DescUnary.Checks

/-!
# 015: syntax bookkeeping and the rows of the table

Free variables, positivity of `R` and sizes of the formulas of `Checks`, and the meaning of the
checks in terms of the rows of the table (`holds_typeChecks_iff`). These are the ingredients of the
upper bound of Theorem `una:thm:det` in `Upper`.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

/-! ## Positivity of `R` -/

section Pos

variable {τ : Vocab}

theorem posR_top : PosR (top : Fml (withR τ)) := trivial

theorem posR_andC (l : List (Fml (withR τ))) (hl : ∀ ψ ∈ l, PosR ψ) :
    ∀ φ, PosR φ → PosR (andC φ l) := by
  induction l with
  | nil => intro φ h; exact h
  | cons ψ l ih =>
    intro φ h
    exact ⟨h, ih (fun θ hθ => hl θ (List.mem_cons_of_mem _ hθ)) ψ (hl ψ List.mem_cons_self)⟩

theorem posR_orC (l : List (Fml (withR τ))) (hl : ∀ ψ ∈ l, PosR ψ) :
    ∀ φ, PosR φ → PosR (orC φ l) := by
  induction l with
  | nil => intro φ h; exact h
  | cons ψ l ih =>
    intro φ h
    exact ⟨h, ih (fun θ hθ => hl θ (List.mem_cons_of_mem _ hθ)) ψ (hl ψ List.mem_cons_self)⟩

theorem posR_bigAnd (l : List (Fml (withR τ))) (hl : ∀ ψ ∈ l, PosR ψ) : PosR (bigAnd l) := by
  cases l with
  | nil => exact posR_top
  | cons φ l =>
    exact posR_andC l (fun θ hθ => hl θ (List.mem_cons_of_mem _ hθ)) φ (hl φ List.mem_cons_self)

theorem posR_bigOr (l : List (Fml (withR τ))) (hl : ∀ ψ ∈ l, PosR ψ) : PosR (bigOr l) := by
  cases l with
  | nil => exact (trivial : True)
  | cons φ l =>
    exact posR_orC l (fun θ hθ => hl θ (List.mem_cons_of_mem _ hθ)) φ (hl φ List.mem_cons_self)

theorem posR_allL (us : List ℕ) (φ : Fml (withR τ)) (h : PosR φ) : PosR (allL us φ) := by
  induction us with
  | nil => exact h
  | cons u us ih => exact ih

theorem posR_neqAll (y : ℕ) (us : List ℕ) (φ : Fml (withR τ)) (h : PosR φ) :
    PosR (neqAll y us φ) := by
  induction us with
  | nil => exact h
  | cons u us ih => exact ⟨ih, trivial⟩

theorem posR_atLeastN (y U d : ℕ) (ψ : Fml (withR τ)) (h : PosR ψ) : PosR (atLeastN y U d ψ) := by
  unfold atLeastN
  split_ifs
  · exact posR_top
  · exact posR_allL _ _ (posR_neqAll _ _ _ h)

theorem posR_isA (z : ℕ) (as : List ℕ) : PosR (isA z as : Fml (withR τ)) :=
  posR_bigOr _ fun ψ hψ => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hψ; trivial

theorem posR_notA (z : ℕ) (as : List ℕ) : PosR (notA z as : Fml (withR τ)) :=
  posR_bigAnd _ fun ψ hψ => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hψ; trivial

end Pos

section Syntax

variable (k : ℕ)

theorem posR_PhiF (caps : List ℕ) (b : ℕ) (R' : List (UType k)) (hOf : UType k → ℕ) :
    PosR (PhiF k caps b R' hOf) := by
  apply posR_bigAnd
  intro ψ hψ
  obtain ⟨π, _, rfl⟩ := List.mem_map.mp hψ
  refine ⟨posR_lift _, ⟨posR_lift _, posR_isA _ _, trivial⟩, ?_⟩
  apply posR_bigAnd
  intro θ hθ
  obtain ⟨w, _, hθ⟩ := List.mem_flatMap.mp hθ
  obtain ⟨w', _, rfl⟩ := List.mem_map.mp hθ
  exact ⟨trivial, posR_notA _ _, posR_notA _ _,
    posR_atLeastN _ _ _ _ ⟨posR_lift _, trivial, trivial⟩⟩

theorem free_tableRows (X0 : ℕ) (cs : List ℕ) : ∀ i p z, (∃ ψ ∈ tableRows k X0 cs i p, ψ.Free z) →
    z = 2 ∨ z = 4 ∨ (6 + i ≤ z ∧ z ≤ 5 + i + cs.length) ∨ (X0 + p ≤ z ∧ z < X0 + p + cs.sum) := by
  induction cs with
  | nil => intro i p z h; simp [tableRows] at h
  | cons c cs ih =>
    intro i p z h
    simp only [tableRows, List.mem_cons, exists_eq_or_imp] at h
    rcases h with h | h
    · rcases h with (h | h) | h
      · left; exact h.symm
      · right; right; left; simp only [List.length_cons]; omega
      · obtain ⟨ψ, hψ, hz⟩ := free_bigOr h
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hψ
        rw [List.mem_range'_1] at hq
        rcases hz with hz | hz
        · right; left; exact hz.symm
        · right; right; right; simp only [List.sum_cons]; omega
    · rcases ih (i + 1) (p + c) z h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; left; simp only [List.length_cons]; omega
      · right; right; right; simp only [List.sum_cons]; omega

theorem free_tableD (caps : List ℕ) (z : ℕ) (h : (tableD k caps).Free z) :
    z = 2 ∨ z = 4 ∨ (6 ≤ z ∧ z ≤ 5 + caps.length) ∨
      (caps.length + 6 ≤ z ∧ z < caps.length + 6 + caps.sum) := by
  have := free_tableRows k (caps.length + 6) caps 0 0 z (free_bigOr h)
  simpa using this

theorem sum_size_atoms {σ : Vocab} {α : Type*} (l : List α) (f : α → Fml σ)
    (hf : ∀ a, (f a).size = 1) : ((l.map f).map Fml.size).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, hf, List.length_cons]; omega

theorem size_tableRows (X0 : ℕ) (cs : List ℕ) : ∀ i p,
    ((tableRows k X0 cs i p).map Fml.size).sum ≤ 2 * cs.sum + 4 * cs.length ∧
      (tableRows k X0 cs i p).length = cs.length := by
  induction cs with
  | nil => intro i p; simp [tableRows]
  | cons c cs ih =>
    intro i p
    obtain ⟨h1, h2⟩ := ih (i + 1) (p + c)
    have hrow := size_bigOr_le ((List.range' p c).map fun q => (Fml.eq 4 (X0 + q) : Fml (uvoc k)))
    rw [sum_size_atoms _ _ (fun _ => rfl), List.length_map, List.length_range'] at hrow
    simp only [tableRows, List.map_cons, List.sum_cons, List.length_cons, Fml.size, h2]
    constructor
    · omega
    · trivial

theorem size_tableD (caps : List ℕ) :
    (tableD k caps).size ≤ 2 * caps.sum + 5 * caps.length + 2 := by
  have h := size_bigOr_le (tableRows k (caps.length + 6) caps 0 0)
  obtain ⟨h1, h2⟩ := size_tableRows k (caps.length + 6) caps 0 0
  unfold tableD
  omega

theorem mem_labW {caps : List ℕ} {h w a : ℕ} (ha : a ∈ labW caps h w) :
    ∃ ρ, ρ ≤ h ∧ a = 5 + ρ ∧ capR caps ρ = w := by
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_filter, List.mem_range] at hρ
  exact ⟨ρ, by omega, rfl, by simpa using hρ.2⟩

theorem length_labW (caps : List ℕ) (h w : ℕ) : (labW caps h w).length ≤ h + 1 := by
  unfold labW
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem free_covF (π : UType k) (h z : ℕ) (hz : (covF k π h).Free z) : 6 ≤ z ∧ z ≤ 5 + h := by
  obtain ⟨hz4, hz⟩ := hz
  rcases hz with hz | ⟨hz2, hz⟩
  · rw [free_lift] at hz; exact absurd (free_ntyF hz) hz4
  · rcases hz with hz | hz
    · rcases free_isA hz with hz | hz
      · exact absurd hz hz2
      · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hz
        rw [List.mem_range'_1] at hρ
        omega
    · rcases free_rAtom 2 4 z hz with hz | hz
      · exact absurd hz hz2
      · exact absurd hz hz4

theorem free_chkF (caps : List ℕ) (π : UType k) (h w w' z : ℕ)
    (hz : (chkF k caps π h w w').Free z) : 5 ≤ z ∧ z ≤ 5 + h := by
  obtain ⟨hz2, hz3, hz⟩ := hz
  rcases hz with hz | hz | hz | hz
  · rcases hz with hz | hz
    · exact absurd hz.symm hz2
    · exact absurd hz.symm hz3
  · rcases free_notA hz with hz | hz
    · exact absurd hz hz2
    · obtain ⟨ρ, hρ, rfl, _⟩ := mem_labW hz; omega
  · rcases free_notA hz with hz | hz
    · exact absurd hz hz3
    · obtain ⟨ρ, hρ, rfl, _⟩ := mem_labW hz; omega
  · obtain ⟨hψ, hz4⟩ := free_atLeastN hz
    rcases hψ with hψ | hψ | hψ
    · rw [free_lift] at hψ; exact absurd (free_tyF hψ) hz4
    · rcases free_rAtom 2 4 z hψ with h' | h'
      · exact absurd h' hz2
      · exact absurd h' hz4
    · rcases free_rAtom 3 4 z hψ with h' | h'
      · exact absurd h' hz3
      · exact absurd h' hz4

theorem free_typeChecks (caps : List ℕ) (b : ℕ) (π : UType k) (h z : ℕ)
    (hz : (typeChecks k caps b π h).Free z) : z = 1 ∨ (5 ≤ z ∧ z ≤ 5 + h) := by
  rcases hz with hz | hz | hz
  · rw [free_lift] at hz; exact Or.inl (free_ntyF hz)
  · have := free_covF k π h z hz; right; omega
  · obtain ⟨ψ, hψ, hz⟩ := free_bigAnd hz
    obtain ⟨w, _, hψ⟩ := List.mem_flatMap.mp hψ
    obtain ⟨w', _, rfl⟩ := List.mem_map.mp hψ
    exact Or.inr (free_chkF k caps π h w w' z hz)

theorem free_PhiF (caps : List ℕ) (b : ℕ) (R' : List (UType k)) (hOf : UType k → ℕ) (z : ℕ)
    (hz : (PhiF k caps b R' hOf).Free z) : z = 1 ∨ ∃ π ∈ R', 5 ≤ z ∧ z ≤ 5 + hOf π := by
  obtain ⟨ψ, hψ, hz⟩ := free_bigAnd hz
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hψ
  rcases free_typeChecks k caps b π (hOf π) z hz with h | h
  · exact Or.inl h
  · exact Or.inr ⟨π, hπ, h⟩

theorem sum_map_size_le {σ : Vocab} (B : ℕ) (l : List (Fml σ)) :
    (∀ ψ ∈ l, ψ.size ≤ B) → (l.map Fml.size).sum ≤ l.length * B := by
  induction l with
  | nil => intro _; simp
  | cons ψ l ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h ψ List.mem_cons_self
    have h2 := ih (fun θ hθ => h θ (List.mem_cons_of_mem _ hθ))
    omega

theorem size_bigAnd_le_of {σ : Vocab} (l : List (Fml σ)) (B : ℕ) (h : ∀ ψ ∈ l, ψ.size ≤ B) :
    (bigAnd l).size ≤ l.length * B + l.length + 2 := by
  have h1 := size_bigAnd_le l
  have h2 := sum_map_size_le B l h
  omega

theorem sum_map_const_eq {α : Type*} (l : List α) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem size_covF (π : UType k) (h : ℕ) : (covF k π h).size ≤ 2 * k + 2 * h + 9 := by
  have h1 := size_ntyF_le π 4
  have h2 := size_isA_le (σ := withR (uvoc k)) 2 ((List.range' 1 h).map (5 + ·))
  rw [List.length_map, List.length_range'] at h2
  simp only [covF, Fml.size, size_lift]
  have : (rAtom 2 4 : Fml (withR (uvoc k))).size = 1 := rfl
  omega

theorem size_chkF (caps : List ℕ) (π : UType k) (h w w' : ℕ) :
    (chkF k caps π h w w').size ≤ 4 * h + 2 * k + 3 * (w + w') + 22 := by
  have h1 := size_notA_le (σ := withR (uvoc k)) 2 (labW caps h w)
  have h2 := size_notA_le (σ := withR (uvoc k)) 3 (labW caps h w')
  have h3 := length_labW caps h w
  have h4 := length_labW caps h w'
  have h5 := size_atLeastN_le 4 5 (w + w') (Fml.and (lift (tyF π 4))
    (Fml.or (rAtom 2 4) (rAtom 3 4)) : Fml (withR (uvoc k)))
  have h6 := size_tyF_le π 4
  have : (rAtom 2 4 : Fml (withR (uvoc k))).size = 1 := rfl
  have : (rAtom 3 4 : Fml (withR (uvoc k))).size = 1 := rfl
  simp only [Fml.size, size_lift] at h5
  simp only [chkF, Fml.size]
  omega

theorem length_pairsF (caps : List ℕ) (b : ℕ) (π : UType k) (h : ℕ) :
    (pairsF k caps b π h).length = (capVals b caps).length * (capVals b caps).length := by
  unfold pairsF
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [sum_map_const_eq]

theorem capVals_le {b : ℕ} {caps : List ℕ} (hcaps : ∀ c ∈ caps, c ≤ b) :
    ∀ w ∈ capVals b caps, w ≤ b := by
  intro w hw
  simp only [capVals, List.mem_cons, List.mem_filter] at hw
  rcases hw with rfl | rfl | hw
  · exact Nat.zero_le _
  · exact le_rfl
  · exact hcaps w hw.1

theorem size_typeChecks (caps : List ℕ) (b : ℕ) (hcaps : ∀ c ∈ caps, c ≤ b) (π : UType k)
    (h : ℕ) : (typeChecks k caps b π h).size ≤ 4 * k + 2 * h + 15 +
      (capVals b caps).length * (capVals b caps).length * (4 * h + 2 * k + 6 * b + 23) := by
  have h1 := size_ntyF_le π 1
  have h2 := size_covF k π h
  have h3 := size_bigAnd_le_of (pairsF k caps b π h) (4 * h + 2 * k + 6 * b + 22) (by
    intro ψ hψ
    obtain ⟨w, hw, hψ⟩ := List.mem_flatMap.mp hψ
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hψ
    have := size_chkF k caps π h w w'
    have := capVals_le hcaps w hw
    have := capVals_le hcaps w' hw'
    omega)
  rw [length_pairsF] at h3
  simp only [typeChecks, Fml.size, size_lift]
  have : (capVals b caps).length * (capVals b caps).length * (4 * h + 2 * k + 6 * b + 23) =
      (capVals b caps).length * (capVals b caps).length * (4 * h + 2 * k + 6 * b + 22) +
        (capVals b caps).length * (capVals b caps).length := by
    rw [show 4 * h + 2 * k + 6 * b + 23 = (4 * h + 2 * k + 6 * b + 22) + 1 by omega, Nat.mul_add,
      Nat.mul_one]
  omega

theorem size_PhiF (caps : List ℕ) (b : ℕ) (R' : List (UType k)) (hOf : UType k → ℕ) (B : ℕ)
    (hB : ∀ π ∈ R', (typeChecks k caps b π (hOf π)).size ≤ B) :
    (PhiF k caps b R' hOf).size ≤ R'.length * B + R'.length + 2 := by
  have := size_bigAnd_le_of (R'.map fun π => typeChecks k caps b π (hOf π)) B (by
    intro ψ hψ
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hψ
    exact hB π hπ)
  rw [List.length_map] at this
  exact this

end Syntax

/-! ## The rows of the table -/

section Rows

variable {k n : ℕ} (J : (uvoc k).Interp (Fin n))

/-- The relation stored in the table. -/
theorem tableRel_iff (caps : List ℕ) (g : ℕ → Fin n) (c y : Fin n) :
    (tableD k caps).Holds J (Function.update (Function.update g 2 c) 4 y) ↔
      ∃ i < caps.length, c = g (5 + (i + 1)) ∧ ∃ q, pre caps i ≤ q ∧
        q < pre caps i + caps.getD i 0 ∧ y = g (caps.length + 6 + q) := by
  rw [holds_tableD]
  have h2 : Function.update (Function.update g 2 c) 4 y 2 = c := by
    rw [Function.update_of_ne (by omega), Function.update_self]
  have h4 : Function.update (Function.update g 2 c) 4 y 4 = y := Function.update_self _ _ _
  have hother : ∀ w, 5 ≤ w → Function.update (Function.update g 2 c) 4 y w = g w := by
    intro w hw
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  simp only [h2, h4]
  constructor
  · rintro ⟨i, hi, h1, q, hq1, hq2, h3⟩
    rw [hother _ (by omega)] at h1 h3
    exact ⟨i, hi, h1, q, hq1, hq2, h3⟩
  · rintro ⟨i, hi, h1, q, hq1, hq2, h3⟩
    refine ⟨i, hi, ?_, q, hq1, hq2, ?_⟩
    · rw [hother _ (by omega)]; exact h1
    · rw [hother _ (by omega)]; exact h3

/-- With distinct labels, the row of label `ρ` is `rowF ρ`. -/
theorem tableRel_row (caps : List ℕ) (g : ℕ → Fin n)
    (hinj : ∀ ρ ρ', ρ ≤ caps.length → ρ' ≤ caps.length → g (5 + ρ) = g (5 + ρ') → ρ = ρ')
    (ρ : ℕ) (hρ : ρ ≤ caps.length) (y : Fin n) :
    (tableD k caps).Holds J (Function.update (Function.update g 2 (g (5 + ρ))) 4 y) ↔
      y ∈ rowF caps (fun p => g (caps.length + 6 + p)) ρ := by
  rw [tableRel_iff, mem_rowF]
  constructor
  · rintro ⟨i, hi, h1, q, hq1, hq2, h3⟩
    have hρi := hinj ρ (i + 1) hρ (by omega) h1
    subst hρi
    refine ⟨by omega, q, by simpa using hq1, ?_, h3.symm⟩
    rw [pre_succ caps i hi]
    exact hq2
  · rintro ⟨h1, q, hq1, hq2, h3⟩
    refine ⟨ρ - 1, by omega, by rw [show ρ - 1 + 1 = ρ by omega], q, hq1, ?_, h3.symm⟩
    rw [← pre_succ caps (ρ - 1) (by omega), show ρ - 1 + 1 = ρ by omega]
    exact hq2

theorem capR_mem_capVals (b : ℕ) (caps : List ℕ) (ρ : ℕ) (hρ : ρ ≤ caps.length) :
    capR caps ρ ∈ capVals b caps := by
  unfold capR capVals
  by_cases h0 : ρ = 0
  · rw [ite_eq_left h0]; exact List.mem_cons_self
  · rw [ite_eq_right h0, List.getD_eq_getElem _ _ (by omega)]
    by_cases hb : caps[ρ - 1] = b
    · rw [hb]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_filter.mpr ⟨List.getElem_mem _, by simpa using hb⟩))

open Classical in
/-- **Meaning of the checks for one type.** With distinct labels, the checks of type `π` say:
if the selector has type `π`, then every element of type `π` lies in one of the rows
`1, …, h`, and any two distinct rows among `0, …, h` contain together at least the sum of their
capacities of elements of type `π`. -/
theorem holds_typeChecks_iff (caps : List ℕ) (b : ℕ) (π : UType k) (h : ℕ)
    (hh : h ≤ caps.length) (g : ℕ → Fin n)
    (hinj : ∀ ρ ρ', ρ ≤ caps.length → ρ' ≤ caps.length → g (5 + ρ) = g (5 + ρ') → ρ = ρ') :
    (typeChecks k caps b π h).Holds
      (expand J fun c y => (tableD k caps).Holds J (Function.update (Function.update g 2 c) 4 y))
        g ↔
      typeOf J (g 1) ≠ π ∨
        ((∀ y, typeOf J y = π → ∃ ρ, 1 ≤ ρ ∧ ρ ≤ h ∧
            y ∈ rowF caps (fun p => g (caps.length + 6 + p)) ρ) ∧
          ∀ ρ ρ', ρ ≤ h → ρ' ≤ h → ρ ≠ ρ' → capR caps ρ + capR caps ρ' ≤
            ((Finset.univ.filter fun y => typeOf J y = π).filter fun y =>
              y ∈ rowF caps (fun p => g (caps.length + 6 + p)) ρ ∨
                y ∈ rowF caps (fun p => g (caps.length + 6 + p)) ρ').card) := by
  set Rel := fun c y => (tableD k caps).Holds J (Function.update (Function.update g 2 c) 4 y)
    with hRel
  set x := fun p => g (caps.length + 6 + p) with hx
  have hrow : ∀ ρ, ρ ≤ h → ∀ y, Rel (g (5 + ρ)) y ↔ y ∈ rowF caps x ρ :=
    fun ρ hρ y => tableRel_row J caps g hinj ρ (by omega) y
  have hcount : ∀ ρ ρ', ρ ≤ h → ρ' ≤ h →
      (Finset.univ.filter fun y => typeOf J y = π ∧ (Rel (g (5 + ρ)) y ∨ Rel (g (5 + ρ')) y)) =
        (Finset.univ.filter fun y => typeOf J y = π).filter fun y =>
          y ∈ rowF caps x ρ ∨ y ∈ rowF caps x ρ' := by
    intro ρ ρ' hρ hρ'
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro y _
    rw [hrow ρ hρ y, hrow ρ' hρ' y]
  simp only [typeChecks, Fml.Holds, holds_lift, holds_ntyF]
  refine or_congr Iff.rfl (and_congr ?_ ?_)
  · rw [holds_covF]
    refine forall_congr' fun y => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨ρ, h1, h2, h3⟩; exact ⟨ρ, h1, h2, (hrow ρ h2 y).mp h3⟩
    · rintro ⟨ρ, h1, h2, h3⟩; exact ⟨ρ, h1, h2, (hrow ρ h2 y).mpr h3⟩
  · rw [holds_bigAnd]
    constructor
    · intro H ρ ρ' hρ hρ' hne
      have hmem : chkF k caps π h (capR caps ρ) (capR caps ρ') ∈ pairsF k caps b π h :=
        List.mem_flatMap.mpr ⟨_, capR_mem_capVals b caps ρ (by omega),
          List.mem_map.mpr ⟨_, capR_mem_capVals b caps ρ' (by omega), rfl⟩⟩
      have hc := (holds_chkF J Rel caps π h _ _ g).mp (H _ hmem) (g (5 + ρ)) (g (5 + ρ'))
      rcases hc with hc | hc | hc | hc
      · exact absurd (hinj ρ ρ' (by omega) (by omega) hc) hne
      · exact absurd rfl (hc ρ hρ rfl)
      · exact absurd rfl (hc ρ' hρ' rfl)
      · rw [hcount ρ ρ' hρ hρ'] at hc
        exact hc
    · intro H ψ hψ
      obtain ⟨w, _, hψ⟩ := List.mem_flatMap.mp hψ
      obtain ⟨w', _, rfl⟩ := List.mem_map.mp hψ
      rw [holds_chkF]
      intro c c'
      by_cases hcc : c = c'
      · exact Or.inl hcc
      · right
        by_cases h1 : ∃ ρ, ρ ≤ h ∧ capR caps ρ = w ∧ c = g (5 + ρ)
        · right
          by_cases h2 : ∃ ρ', ρ' ≤ h ∧ capR caps ρ' = w' ∧ c' = g (5 + ρ')
          · right
            obtain ⟨ρ, hρ, rfl, rfl⟩ := h1
            obtain ⟨ρ', hρ', rfl, rfl⟩ := h2
            have hne : ρ ≠ ρ' := fun h' => hcc (by rw [h'])
            rw [hcount ρ ρ' hρ hρ']
            exact H ρ ρ' hρ hρ' hne
          · left
            intro ρ' hρ' hw' hc'
            exact h2 ⟨ρ', hρ', hw', hc'⟩
        · left
          intro ρ hρ hw hc
          exact h1 ⟨ρ, hρ, hw, hc⟩

end Rows

end DescUnary

end OpenProblems
