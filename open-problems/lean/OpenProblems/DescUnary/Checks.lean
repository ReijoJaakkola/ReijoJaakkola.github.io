import OpenProblems.DescUnary.Share
import OpenProblems.DescUnary.Blocks

/-!
# 015: the formulas of the upper bound

The formulas of the proof of Theorem `una:thm:det` (upper bound) and their meaning.

Variables. `x₁` is the selector `s`; `x₂`, `x₃`, `x₄` play the roles of `z`, `z'`, `y`; the
quantifier blocks of `at least` use `x₅, x₆, …`; the label of row `ρ` (`0 ≤ ρ ≤ H`) is `x_{5+ρ}`;
the witness at position `p` is `x_{H+6+p}`.

* `suppF`: exactly the types of a given list are realized.
* `tableD`: the table `D(z, y)` of equation `una:eq:table`, `z = x₂`, `y = x₄`.
* `covF`: every element of type `π` lies in one of the rows `1, …, h`.
* `chkF`: for rows of capacities `w`, `w'` with distinct labels, at least `w + w'` elements of
  type `π` lie in their union.
* `typeChecks`, `PhiF`: the checks, guarded by the type of the selector; `PhiF` is the formula
  `Φ(R)` of the manuscript, with only positive occurrences of `R`.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

/-! ## Label disjunctions and counting quantifiers -/

section Helpers

variable {σ : Vocab}

/-- `⋁ₐ z = a`. -/
def isA (z : ℕ) (as : List ℕ) : Fml σ := bigOr (as.map fun a => .eq z a)

/-- `⋀ₐ z ≠ a`. -/
def notA (z : ℕ) (as : List ℕ) : Fml σ := bigAnd (as.map fun a => .neq z a)

theorem holds_isA {A : Type*} (I : σ.Interp A) (z : ℕ) (as : List ℕ) (s : ℕ → A) :
    (isA z as : Fml σ).Holds I s ↔ ∃ a ∈ as, s z = s a := by
  unfold isA
  rw [holds_bigOr]
  constructor
  · rintro ⟨ψ, hψ, h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hψ
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, h⟩

theorem holds_notA {A : Type*} (I : σ.Interp A) (z : ℕ) (as : List ℕ) (s : ℕ → A) :
    (notA z as : Fml σ).Holds I s ↔ ∀ a ∈ as, s z ≠ s a := by
  unfold notA
  rw [holds_bigAnd]
  constructor
  · intro h a ha
    exact h _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro h ψ hψ
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hψ
    exact h a ha

theorem free_isA {z w : ℕ} {as : List ℕ} (h : (isA z as : Fml σ).Free w) : w = z ∨ w ∈ as := by
  obtain ⟨ψ, hψ, h⟩ := free_bigOr h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hψ
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (h ▸ ha)

theorem free_notA {z w : ℕ} {as : List ℕ} (h : (notA z as : Fml σ).Free w) : w = z ∨ w ∈ as := by
  obtain ⟨ψ, hψ, h⟩ := free_bigAnd h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hψ
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (h ▸ ha)

theorem sum_size_eqs (z : ℕ) (as : List ℕ) :
    ((as.map fun a => (Fml.eq z a : Fml σ)).map Fml.size).sum = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Fml.size]; omega

theorem sum_size_neqs (z : ℕ) (as : List ℕ) :
    ((as.map fun a => (Fml.neq z a : Fml σ)).map Fml.size).sum = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Fml.size]; omega

theorem size_isA_le (z : ℕ) (as : List ℕ) : (isA z as : Fml σ).size ≤ 2 * as.length + 2 := by
  have := size_bigOr_le (as.map fun a => (Fml.eq z a : Fml σ))
  rw [sum_size_eqs, List.length_map] at this
  unfold isA
  omega

theorem size_notA_le (z : ℕ) (as : List ℕ) : (notA z as : Fml σ).size ≤ 2 * as.length + 2 := by
  have := size_bigAnd_le (as.map fun a => (Fml.neq z a : Fml σ))
  rw [sum_size_neqs, List.length_map] at this
  unfold notA
  omega

/-- At least `d` elements `y` satisfy `ψ`; the quantifier block uses the variables from `U` on. -/
def atLeastN (y U d : ℕ) (ψ : Fml σ) : Fml σ :=
  if d = 0 then top else atLeast y (List.range' U (d - 1)) ψ

open Classical in
theorem holds_atLeastN {A : Type*} [Fintype A] (I : σ.Interp A) {y U d : ℕ} {ψ : Fml σ}
    (hyU : y < U) (hψ : ∀ z, ψ.Free z → z < U) (s : ℕ → A) :
    (atLeastN y U d ψ).Holds I s ↔
      d ≤ (Finset.univ.filter fun a => ψ.Holds I (Function.update s y a)).card := by
  unfold atLeastN
  split_ifs with hd
  · subst hd
    simp
  · rw [holds_atLeast I List.nodup_range' (by rw [List.mem_range'_1]; omega)
      (fun u hu h => by have := hψ u h; rw [List.mem_range'_1] at hu; omega) s,
      List.length_range']
    omega

theorem size_atLeastN_le (y U d : ℕ) (ψ : Fml σ) : (atLeastN y U d ψ).size ≤ ψ.size + 3 * d + 2 := by
  unfold atLeastN
  split_ifs with hd
  · simp
  · rw [size_atLeast, List.length_range']
    omega

theorem free_atLeastN {y U d z : ℕ} {ψ : Fml σ} (h : (atLeastN y U d ψ).Free z) :
    ψ.Free z ∧ z ≠ y := by
  unfold atLeastN at h
  split_ifs at h with hd
  · exact absurd h (not_free_top z)
  · have := free_atLeast h
    exact ⟨this.1, this.2.1⟩

end Helpers

/-! ## The formulas -/

section Formulas

variable (k : ℕ)

/-- Exactly the types of `Tl` are realized. -/
def suppF (Tl : List (UType k)) : Fml (uvoc k) :=
  .and (.all 0 (bigOr (Tl.map fun π => tyF π 0))) (bigAnd (Tl.map fun π => .ex 0 (tyF π 0)))

/-- The disjuncts of the table: row `i + 1` (label `x_{6+i}`) contains the witnesses at the
positions `p, …, p + c − 1` of its block. -/
def tableRows (X0 : ℕ) : List ℕ → ℕ → ℕ → List (Fml (uvoc k))
  | [], _, _ => []
  | c :: cs, i, p => .and (.eq 2 (5 + (i + 1))) (bigOr ((List.range' p c).map fun q => .eq 4 (X0 + q)))
      :: tableRows X0 cs (i + 1) (p + c)

/-- The table `D(z, y)` of equation `una:eq:table`. -/
def tableD (caps : List ℕ) : Fml (uvoc k) := bigOr (tableRows k (caps.length + 6) caps 0 0)

/-- The labels of the rows `ρ ≤ h` of capacity `w`. -/
def labW (caps : List ℕ) (h w : ℕ) : List ℕ :=
  ((List.range (h + 1)).filter fun ρ => capR caps ρ = w).map (5 + ·)

/-- Coverage: every element of type `π` lies in one of the rows `1, …, h`. -/
def covF (π : UType k) (h : ℕ) : Fml (withR (uvoc k)) :=
  .all 4 (.or (lift (ntyF π 4))
    (.ex 2 (.and (isA 2 ((List.range' 1 h).map (5 + ·))) (rAtom 2 4))))

/-- The check for capacities `w`, `w'`. -/
def chkF (caps : List ℕ) (π : UType k) (h w w' : ℕ) : Fml (withR (uvoc k)) :=
  .all 2 (.all 3 (.or (.eq 2 3) (.or (notA 2 (labW caps h w)) (.or (notA 3 (labW caps h w'))
    (atLeastN 4 5 (w + w') (.and (lift (tyF π 4)) (.or (rAtom 2 4) (rAtom 3 4))))))))

/-- The capacities that occur: `0`, `b`, and the capacities different from `b`. -/
def capVals (b : ℕ) (caps : List ℕ) : List ℕ := 0 :: b :: caps.filter fun c => c ≠ b

/-- The checks for all pairs of capacities. -/
def pairsF (caps : List ℕ) (b : ℕ) (π : UType k) (h : ℕ) : List (Fml (withR (uvoc k))) :=
  (capVals b caps).flatMap fun w => (capVals b caps).map fun w' => chkF k caps π h w w'

/-- The checks for type `π`, guarded by the type of the selector `x₁`. -/
def typeChecks (caps : List ℕ) (b : ℕ) (π : UType k) (h : ℕ) : Fml (withR (uvoc k)) :=
  .or (lift (ntyF π 1)) (.and (covF k π h) (bigAnd (pairsF k caps b π h)))

/-- The formula `Φ(R)`: the checks for all types of `R'`. -/
def PhiF (caps : List ℕ) (b : ℕ) (R' : List (UType k)) (hOf : UType k → ℕ) :
    Fml (withR (uvoc k)) :=
  bigAnd (R'.map fun π => typeChecks k caps b π (hOf π))

end Formulas

/-! ## Meaning of the formulas -/

section Meaning

variable {k : ℕ} {A : Type*} (J : (uvoc k).Interp A)

theorem holds_suppF (Tl : List (UType k)) (s : ℕ → A) :
    (suppF k Tl).Holds J s ↔ (∀ a, typeOf J a ∈ Tl) ∧ ∀ π ∈ Tl, ∃ a, typeOf J a = π := by
  unfold suppF
  simp only [Fml.Holds, holds_bigOr, holds_bigAnd, List.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, fun π hπ => ?_⟩
    · obtain ⟨ψ, ⟨π, hπ, rfl⟩, h⟩ := h1 a
      rw [holds_tyF, Function.update_self] at h
      exact h ▸ hπ
    · obtain ⟨a, ha⟩ := h2 _ ⟨π, hπ, rfl⟩
      rw [holds_tyF, Function.update_self] at ha
      exact ⟨a, ha⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ⟨_, ⟨typeOf J a, h1 a, rfl⟩, ?_⟩, ?_⟩
    · rw [holds_tyF, Function.update_self]
    · rintro ψ ⟨π, hπ, rfl⟩
      obtain ⟨a, ha⟩ := h2 π hπ
      exact ⟨a, by rw [holds_tyF, Function.update_self]; exact ha⟩

theorem isSentence_suppF (Tl : List (UType k)) : (suppF k Tl).IsSentence := by
  intro z hz
  rcases hz with ⟨hz0, hz⟩ | hz
  · obtain ⟨ψ, hψ, h⟩ := free_bigOr hz
    obtain ⟨π, _, rfl⟩ := List.mem_map.mp hψ
    exact hz0 (free_tyF h)
  · obtain ⟨ψ, hψ, h⟩ := free_bigAnd hz
    obtain ⟨π, _, rfl⟩ := List.mem_map.mp hψ
    exact h.1 (free_tyF h.2)

theorem holds_tableRows (X0 : ℕ) (s : ℕ → A) (cs : List ℕ) :
    ∀ i p, (∃ ψ ∈ tableRows k X0 cs i p, ψ.Holds J s) ↔
      ∃ j < cs.length, s 2 = s (5 + (i + j + 1)) ∧
        ∃ q, p + (cs.take j).sum ≤ q ∧ q < p + (cs.take j).sum + cs.getD j 0 ∧ s 4 = s (X0 + q) := by
  induction cs with
  | nil => intro i p; simp [tableRows]
  | cons c cs ih =>
    intro i p
    simp only [tableRows, List.mem_cons, exists_eq_or_imp, ih (i + 1) (p + c)]
    have hrow : (Fml.and (.eq 2 (5 + (i + 1)))
        (bigOr ((List.range' p c).map fun q => .eq 4 (X0 + q))) : Fml (uvoc k)).Holds J s ↔
        s 2 = s (5 + (i + 1)) ∧ ∃ q, p ≤ q ∧ q < p + c ∧ s 4 = s (X0 + q) := by
      show s 2 = s (5 + (i + 1)) ∧ _ ↔ _
      rw [holds_bigOr]
      constructor
      · rintro ⟨h1, ψ, hψ, h⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hψ
        rw [List.mem_range'_1] at hq
        exact ⟨h1, q, hq.1, hq.2, h⟩
      · rintro ⟨h1, q, hq1, hq2, h⟩
        exact ⟨h1, _, List.mem_map.mpr ⟨q, List.mem_range'_1.mpr ⟨hq1, hq2⟩, rfl⟩, h⟩
    rw [hrow]
    constructor
    · rintro (⟨h1, q, hq1, hq2, h⟩ | ⟨j, hj, h1, q, hq1, hq2, h⟩)
      · exact ⟨0, by simp, by simpa using h1, q, by simpa using hq1, by simpa using hq2, h⟩
      · refine ⟨j + 1, by simp only [List.length_cons]; omega, ?_, q, ?_, ?_, h⟩
        · rw [show i + (j + 1) + 1 = i + 1 + j + 1 by omega]; exact h1
        · simp only [List.take_succ_cons, List.sum_cons]; omega
        · simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]; omega
    · rintro ⟨j, hj, h1, q, hq1, hq2, h⟩
      cases j with
      | zero =>
        left
        simp only [List.take_zero, List.sum_nil, Nat.add_zero, List.getD_cons_zero] at h1 hq1 hq2
        exact ⟨h1, q, hq1, hq2, h⟩
      | succ j =>
        right
        refine ⟨j, by simp only [List.length_cons] at hj; omega, ?_, q, ?_, ?_, h⟩
        · rw [show i + 1 + j + 1 = i + (j + 1) + 1 by omega]; exact h1
        · simp only [List.take_succ_cons, List.sum_cons] at hq1; omega
        · simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ] at hq2; omega

theorem holds_tableD (caps : List ℕ) (s : ℕ → A) :
    (tableD k caps).Holds J s ↔ ∃ i < caps.length, s 2 = s (5 + (i + 1)) ∧
      ∃ q, pre caps i ≤ q ∧ q < pre caps i + caps.getD i 0 ∧ s 4 = s (caps.length + 6 + q) := by
  unfold tableD
  rw [holds_bigOr, holds_tableRows]
  simp only [Nat.zero_add, pre]

variable (Rel : A → A → Prop)

theorem holds_covF (π : UType k) (h : ℕ) (r : ℕ → A) :
    (covF k π h).Holds (expand J Rel) r ↔
      ∀ y, typeOf J y = π → ∃ ρ, 1 ≤ ρ ∧ ρ ≤ h ∧ Rel (r (5 + ρ)) y := by
  unfold covF
  simp only [Fml.Holds, holds_lift, holds_ntyF, Function.update_self]
  refine forall_congr' fun y => ?_
  have hval : ∀ (c : A) (ρ : ℕ), Function.update (Function.update r 4 y) 2 c (5 + ρ) = r (5 + ρ) := by
    intro c ρ
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  constructor
  · rintro (h1 | ⟨c, h2, h3⟩) hy
    · exact absurd hy h1
    · rw [holds_isA] at h2
      obtain ⟨a, ha, hca⟩ := h2
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range'_1] at hρ
      rw [holds_rAtom, Function.update_self, Function.update_of_ne (by omega),
        Function.update_self] at h3
      rw [Function.update_self, hval] at hca
      exact ⟨ρ, by omega, by omega, hca ▸ h3⟩
  · intro hy
    by_cases hyπ : typeOf J y = π
    · right
      obtain ⟨ρ, h1, h2, h3⟩ := hy hyπ
      refine ⟨r (5 + ρ), ?_, ?_⟩
      · rw [holds_isA]
        refine ⟨5 + ρ, List.mem_map.mpr ⟨ρ, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩, ?_⟩
        rw [Function.update_self, hval]
      · rw [holds_rAtom, Function.update_self, Function.update_of_ne (by omega),
          Function.update_self]
        exact h3
    · exact Or.inl hyπ

open Classical in
theorem holds_chkF [Fintype A] (caps : List ℕ) (π : UType k) (h w w' : ℕ) (r : ℕ → A) :
    (chkF k caps π h w w').Holds (expand J Rel) r ↔
      ∀ c c' : A, c = c' ∨ (∀ ρ ≤ h, capR caps ρ = w → c ≠ r (5 + ρ)) ∨
        (∀ ρ ≤ h, capR caps ρ = w' → c' ≠ r (5 + ρ)) ∨
        w + w' ≤ (Finset.univ.filter fun y => typeOf J y = π ∧ (Rel c y ∨ Rel c' y)).card := by
  unfold chkF
  simp only [Fml.Holds]
  refine forall_congr' fun c => forall_congr' fun c' => ?_
  set s := Function.update (Function.update r 2 c) 3 c' with hs
  have hs2 : s 2 = c := by rw [hs, Function.update_of_ne (by omega), Function.update_self]
  have hs3 : s 3 = c' := by rw [hs, Function.update_self]
  have hsl : ∀ ρ, s (5 + ρ) = r (5 + ρ) := by
    intro ρ; rw [hs, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hlab : ∀ (z : ℕ) (w : ℕ), (notA z (labW caps h w) : Fml (withR (uvoc k))).Holds
      (expand J Rel) s ↔ ∀ ρ ≤ h, capR caps ρ = w → s z ≠ r (5 + ρ) := by
    intro z w
    rw [holds_notA]
    constructor
    · intro hh ρ hρ hc
      have := hh (5 + ρ) (List.mem_map.mpr ⟨ρ, List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega), by simpa using hc⟩, rfl⟩)
      rwa [hsl] at this
    · intro hh a ha
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_filter, List.mem_range] at hρ
      rw [hsl]
      exact hh ρ (by omega) (by simpa using hρ.2)
  have hcount : (atLeastN 4 5 (w + w') (Fml.and (lift (tyF π 4)) (Fml.or (rAtom 2 4) (rAtom 3 4)) :
      Fml (withR (uvoc k)))).Holds (expand J Rel) s ↔
      w + w' ≤ (Finset.univ.filter fun y => typeOf J y = π ∧ (Rel c y ∨ Rel c' y)).card := by
    rw [holds_atLeastN (expand J Rel) (by omega) ?_ s]
    · have : (Finset.univ.filter fun a => (Fml.and (lift (tyF π 4))
          (Fml.or (rAtom 2 4) (rAtom 3 4)) : Fml (withR (uvoc k))).Holds (expand J Rel)
          (Function.update s 4 a)) =
          Finset.univ.filter fun y => typeOf J y = π ∧ (Rel c y ∨ Rel c' y) := by
        apply Finset.filter_congr
        intro y _
        simp only [Fml.Holds, holds_lift, holds_tyF, holds_rAtom, Function.update_self]
        rw [Function.update_of_ne (show (2 : ℕ) ≠ 4 by omega), Function.update_of_ne
          (show (3 : ℕ) ≠ 4 by omega), hs2, hs3]
      rw [this]
    · intro z hz
      rcases hz with hz | hz | hz
      · rw [free_lift] at hz; have := free_tyF hz; omega
      · rcases free_rAtom 2 4 z hz with h | h <;> omega
      · rcases free_rAtom 3 4 z hz with h | h <;> omega
  rw [hlab, hlab, hcount, hs2, hs3]

end Meaning

end DescUnary

end OpenProblems
