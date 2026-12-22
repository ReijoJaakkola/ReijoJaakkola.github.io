import OpenProblems.DescUnary.Unary
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.GetD

/-!
# 015: the blocks of the shared table

The upper bound in Theorem `una:thm:det` stores the multiplicities `d₁, …, d_r` in one table of
`m` witnesses. The positions `1, …, m` are split at the distinct endpoints `dⱼ`, and every
resulting interval is split into blocks of size `b` and at most one shorter block (paragraph
*The table* of the manuscript). This file builds the list of block capacities and proves the
properties used there:

* the capacities lie in `[1, b]` (`mem_capsOf`) and add up to the largest endpoint
  (`sum_capsOf`, `diffs_sum`);
* there are at most `m / b + r` blocks (`length_capsOf`) and at most `r` capacities different
  from `b` (`length_filter_capsOf`);
* every prefix `1, …, dⱼ` is a union of whole blocks (`prefix_capsOf`, `diffs_prefix`).

It also proves the counting argument of paragraph *The checks*: if every element of a set `T`
lies in one of the rows `1, …, h`, and any two distinct rows `ρ ≠ ρ'` among `0, …, h` (row `0`
empty, of capacity `0`) contain together at least `cap ρ + cap ρ'` elements of `T`, then `|T|` is
the sum of the capacities (`card_eq_of_checks`); conversely, listing the elements of a set of that
size along the positions satisfies the checks (`checks_of_enum`).
-/

namespace OpenProblems

namespace DescUnary

/-! ## Block capacities -/

/-- The interval of length `ℓ` split into blocks of size `b` and at most one shorter block. -/
def chunk (b ℓ : ℕ) : List ℕ :=
  List.replicate (ℓ / b) b ++ (if ℓ % b = 0 then [] else [ℓ % b])

theorem sum_chunk (b ℓ : ℕ) : (chunk b ℓ).sum = ℓ := by
  unfold chunk
  have h := Nat.div_add_mod' ℓ b
  split_ifs with h0
  · rw [h0, Nat.add_zero] at h
    simp only [List.append_nil, List.sum_replicate_nat]
    exact h
  · simp only [List.sum_append, List.sum_replicate_nat, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact h

theorem mem_chunk {b ℓ c : ℕ} (hb : 0 < b) (hc : c ∈ chunk b ℓ) : 1 ≤ c ∧ c ≤ b := by
  unfold chunk at hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · rw [List.eq_of_mem_replicate hc]; omega
  · split_ifs at hc with h0
    · simp at hc
    · rw [List.mem_singleton] at hc
      subst hc
      have := Nat.mod_lt ℓ hb
      omega

theorem length_chunk (b ℓ : ℕ) : (chunk b ℓ).length ≤ ℓ / b + 1 := by
  unfold chunk
  split_ifs <;> simp

theorem length_filter_chunk (b ℓ : ℕ) : ((chunk b ℓ).filter (fun c => c ≠ b)).length ≤ 1 := by
  unfold chunk
  rw [List.filter_append, List.length_append]
  have h1 : ((List.replicate (ℓ / b) b).filter (fun c => c ≠ b)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro a ha
    rw [List.eq_of_mem_replicate ha]
    simp
  have h2 : ((if ℓ % b = 0 then [] else [ℓ % b]).filter (fun c => c ≠ b)).length ≤ 1 := by
    refine le_trans (List.length_filter_le _ _) ?_
    split_ifs <;> simp
  omega

/-- The blocks of consecutive intervals of the given lengths. -/
def capsOf (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | ℓ :: ls => chunk b ℓ ++ capsOf b ls

theorem sum_capsOf (b : ℕ) (ls : List ℕ) : (capsOf b ls).sum = ls.sum := by
  induction ls with
  | nil => rfl
  | cons ℓ ls ih => simp only [capsOf, List.sum_append, sum_chunk, ih, List.sum_cons]

theorem mem_capsOf {b : ℕ} (hb : 0 < b) (ls : List ℕ) : ∀ c ∈ capsOf b ls, 1 ≤ c ∧ c ≤ b := by
  induction ls with
  | nil => intro c hc; simp [capsOf] at hc
  | cons ℓ ls ih =>
    intro c hc
    rw [capsOf, List.mem_append] at hc
    rcases hc with hc | hc
    · exact mem_chunk hb hc
    · exact ih c hc

theorem length_capsOf (b : ℕ) (ls : List ℕ) : (capsOf b ls).length ≤ ls.sum / b + ls.length := by
  induction ls with
  | nil => simp [capsOf]
  | cons ℓ ls ih =>
    simp only [capsOf, List.length_append, List.sum_cons, List.length_cons]
    have h1 := length_chunk b ℓ
    have h2 : ℓ / b + ls.sum / b ≤ (ℓ + ls.sum) / b := Nat.div_add_div_le_add_div
    omega

theorem length_filter_capsOf (b : ℕ) (ls : List ℕ) :
    ((capsOf b ls).filter (fun c => c ≠ b)).length ≤ ls.length := by
  induction ls with
  | nil => simp [capsOf]
  | cons ℓ ls ih =>
    simp only [capsOf, List.filter_append, List.length_append, List.length_cons]
    have := length_filter_chunk b ℓ
    omega

/-- Every prefix of intervals is a prefix of blocks. -/
theorem prefix_capsOf (b : ℕ) (ls : List ℕ) : ∀ q, ∃ h, h ≤ (capsOf b ls).length ∧
    ((capsOf b ls).take h).sum = (ls.take q).sum := by
  induction ls with
  | nil => intro q; exact ⟨0, le_rfl, by simp⟩
  | cons ℓ ls ih =>
    intro q
    cases q with
    | zero => exact ⟨0, Nat.zero_le _, by simp⟩
    | succ q =>
      obtain ⟨h, hh, hsum⟩ := ih q
      refine ⟨(chunk b ℓ).length + h, ?_, ?_⟩
      · simp only [capsOf, List.length_append]; omega
      · rw [capsOf, List.take_append, List.take_of_length_le (by omega),
          Nat.add_sub_cancel_left, List.sum_append, sum_chunk, hsum, List.take_succ_cons,
          List.sum_cons]

/-- Consecutive differences `e₁ − p, e₂ − e₁, …`. -/
def diffs : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, e :: es => (e - p) :: diffs e es

theorem length_diffs : ∀ (p : ℕ) (es : List ℕ), (diffs p es).length = es.length
  | _, [] => rfl
  | p, e :: es => by simp only [diffs, List.length_cons, length_diffs e es]

theorem diffs_prefix : ∀ (p : ℕ) (es : List ℕ), List.Pairwise (· ≤ ·) (p :: es) →
    ∀ e ∈ es, ∃ q, ((diffs p es).take q).sum + p = e
  | p, [], _, e, he => by simp at he
  | p, e' :: es, hs, e, he => by
    have hpe' : p ≤ e' := List.rel_of_pairwise_cons hs List.mem_cons_self
    rcases List.mem_cons.mp he with h | he
    · subst h
      refine ⟨1, ?_⟩
      simp only [diffs, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]
      omega
    · obtain ⟨q, hq⟩ := diffs_prefix e' es hs.of_cons e he
      refine ⟨q + 1, ?_⟩
      simp only [diffs, List.take_succ_cons, List.sum_cons]
      omega

theorem diffs_sum : ∀ (p : ℕ) (es : List ℕ) (M : ℕ), List.Pairwise (· ≤ ·) (p :: es) → p ≤ M →
    (∀ e ∈ es, e ≤ M) → (diffs p es).sum + p ≤ M
  | p, [], M, _, hp, _ => by simp only [diffs, List.sum_nil, Nat.zero_add]; exact hp
  | p, e' :: es, M, hs, hp, he => by
    have hpe' : p ≤ e' := List.rel_of_pairwise_cons hs List.mem_cons_self
    have := diffs_sum e' es M hs.of_cons (he e' List.mem_cons_self)
      (fun e h => he e (List.mem_cons_of_mem _ h))
    simp only [diffs, List.sum_cons]
    omega

/-! ## Prefix sums and rows -/

/-- The end position of the first `i` blocks. -/
def pre (caps : List ℕ) (i : ℕ) : ℕ := (caps.take i).sum

/-- The capacity of row `ρ`: row `0` is empty, row `i + 1` is block `i`. -/
def capR (caps : List ℕ) (ρ : ℕ) : ℕ := if ρ = 0 then 0 else caps.getD (ρ - 1) 0

theorem pre_zero (caps : List ℕ) : pre caps 0 = 0 := by simp [pre]

theorem pre_succ (caps : List ℕ) (i : ℕ) (hi : i < caps.length) :
    pre caps (i + 1) = pre caps i + caps.getD i 0 := by
  unfold pre
  rw [List.sum_take_succ _ _ hi, List.getD_eq_getElem _ _ hi]

theorem pre_mono (caps : List ℕ) {i j : ℕ} (hij : i ≤ j) : pre caps i ≤ pre caps j := by
  unfold pre
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [List.take_add, List.sum_append]
  omega

theorem pre_capR (caps : List ℕ) (ρ : ℕ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ caps.length) :
    pre caps ρ = pre caps (ρ - 1) + capR caps ρ := by
  obtain ⟨i, rfl⟩ : ∃ i, ρ = i + 1 := ⟨ρ - 1, by omega⟩
  rw [pre_succ caps i (by omega), capR, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem sum_capR (caps : List ℕ) : ∀ h, h ≤ caps.length →
    ∑ ρ ∈ Finset.Icc 1 h, capR caps ρ = pre caps h := by
  intro h
  induction h with
  | zero => intro _; simp [pre]
  | succ h ih =>
    intro hh
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), pre_capR caps (h + 1) (by omega) hh,
      Nat.add_sub_cancel]

/-- Every position below `pre h` lies in a block `ρ ≤ h`. -/
theorem exists_block (caps : List ℕ) (h p : ℕ) (hp : p < pre caps h) :
    ∃ ρ, 1 ≤ ρ ∧ ρ ≤ h ∧ pre caps (ρ - 1) ≤ p ∧ p < pre caps ρ := by
  classical
  have hex : ∃ ρ, p < pre caps ρ := ⟨h, hp⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex hp, ?_, Nat.find_spec hex⟩
  · by_contra h0
    have : Nat.find hex = 0 := by omega
    have h' := Nat.find_spec hex
    rw [this, pre_zero] at h'
    omega
  · by_contra hlt
    exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by
      have := Nat.find_spec hex
      by_contra h0
      have h00 : Nat.find hex = 0 := by omega
      rw [h00, pre_zero] at this
      omega) (by omega)

/-! ## The counting argument -/

/-- **The checks force the count.** -/
theorem card_eq_of_checks {A : Type*} [DecidableEq A] (T : Finset A) (Row : ℕ → Finset A)
    (cap : ℕ → ℕ) (h : ℕ) (hRow : ∀ ρ, 1 ≤ ρ → ρ ≤ h → (Row ρ).card ≤ cap ρ)
    (h0 : Row 0 = ∅) (hc0 : cap 0 = 0) (hcov : ∀ y ∈ T, ∃ ρ, 1 ≤ ρ ∧ ρ ≤ h ∧ y ∈ Row ρ)
    (hchk : ∀ ρ ρ', ρ ≤ h → ρ' ≤ h → ρ ≠ ρ' →
      cap ρ + cap ρ' ≤ (T.filter fun y => y ∈ Row ρ ∨ y ∈ Row ρ').card) :
    T.card = ∑ ρ ∈ Finset.Icc 1 h, cap ρ := by
  have hfull : ∀ ρ, 1 ≤ ρ → ρ ≤ h → Row ρ ⊆ T ∧ (Row ρ).card = cap ρ := by
    intro ρ h1 h2
    have hc := hchk ρ 0 h2 (Nat.zero_le _) (by omega)
    rw [hc0, Nat.add_zero] at hc
    have hsub : (T.filter fun y => y ∈ Row ρ ∨ y ∈ Row 0) ⊆ Row ρ := by
      intro y hy
      rw [Finset.mem_filter, h0] at hy
      rcases hy.2 with hy | hy
      · exact hy
      · simp at hy
    have hc' := Finset.card_le_card hsub
    have hR := hRow ρ h1 h2
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨fun y hy => ?_, by omega⟩
    rw [← heq] at hy
    exact (Finset.mem_filter.mp hy).1
  have hdisj : ∀ ρ ρ', 1 ≤ ρ → ρ ≤ h → 1 ≤ ρ' → ρ' ≤ h → ρ ≠ ρ' →
      Disjoint (Row ρ) (Row ρ') := by
    intro ρ ρ' h1 h2 h1' h2' hne
    have hc := hchk ρ ρ' h2 h2' hne
    have hsub : (T.filter fun y => y ∈ Row ρ ∨ y ∈ Row ρ') ⊆ Row ρ ∪ Row ρ' := by
      intro y hy
      rw [Finset.mem_union]
      exact (Finset.mem_filter.mp hy).2
    have hc' := Finset.card_le_card hsub
    have hu := Finset.card_union_add_card_inter (Row ρ) (Row ρ')
    rw [(hfull ρ h1 h2).2, (hfull ρ' h1' h2').2] at hu
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    omega
  have hT : T = (Finset.Icc 1 h).biUnion Row := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · intro hy
      obtain ⟨ρ, h1, h2, hρ⟩ := hcov y hy
      exact ⟨ρ, ⟨h1, h2⟩, hρ⟩
    · rintro ⟨ρ, ⟨h1, h2⟩, hρ⟩
      exact (hfull ρ h1 h2).1 hρ
  rw [hT, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_Icc] at hρ
    exact (hfull ρ hρ.1 hρ.2).2
  · intro ρ hρ ρ' hρ' hne
    simp only [Finset.coe_Icc, Set.mem_Icc] at hρ hρ'
    exact hdisj ρ ρ' hρ.1 hρ.2 hρ'.1 hρ'.2 hne

/-- The rows of the table for the witnesses `x`: row `0` is empty and row `ρ ≥ 1` consists of
the witnesses at the positions of block `ρ − 1`. -/
def rowF {A : Type*} [DecidableEq A] (caps : List ℕ) (x : ℕ → A) (ρ : ℕ) : Finset A :=
  if ρ = 0 then ∅ else (Finset.Ico (pre caps (ρ - 1)) (pre caps ρ)).image x

theorem mem_rowF {A : Type*} [DecidableEq A] (caps : List ℕ) (x : ℕ → A) (ρ : ℕ) (y : A) :
    y ∈ rowF caps x ρ ↔ 1 ≤ ρ ∧ ∃ p, pre caps (ρ - 1) ≤ p ∧ p < pre caps ρ ∧ x p = y := by
  unfold rowF
  by_cases h : ρ = 0
  · subst h; simp
  · rw [ite_eq_right h]
    simp only [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, h3⟩; exact ⟨by omega, p, h1, h2, h3⟩
    · rintro ⟨_, p, h1, h2, h3⟩; exact ⟨p, ⟨h1, h2⟩, h3⟩

theorem card_rowF_le {A : Type*} [DecidableEq A] (caps : List ℕ) (x : ℕ → A) (ρ : ℕ)
    (h1 : 1 ≤ ρ) (h2 : ρ ≤ caps.length) : (rowF caps x ρ).card ≤ capR caps ρ := by
  unfold rowF
  rw [ite_eq_right (by omega)]
  refine le_trans Finset.card_image_le ?_
  rw [Nat.card_Ico, pre_capR caps ρ h1 h2]
  omega

/-- **Listing a set of the right size along the positions satisfies the checks.** -/
theorem checks_of_enum {A : Type*} [DecidableEq A] (caps : List ℕ) (h : ℕ)
    (hh : h ≤ caps.length) (T : Finset A) (x : ℕ → A)
    (hinj : ∀ p p', p < pre caps h → p' < pre caps h → x p = x p' → p = p')
    (hT : ∀ y, y ∈ T ↔ ∃ p, p < pre caps h ∧ x p = y) :
    (∀ y ∈ T, ∃ ρ, 1 ≤ ρ ∧ ρ ≤ h ∧ y ∈ rowF caps x ρ) ∧
    (∀ ρ ρ', ρ ≤ h → ρ' ≤ h → ρ ≠ ρ' → capR caps ρ + capR caps ρ' ≤
      (T.filter fun y => y ∈ rowF caps x ρ ∨ y ∈ rowF caps x ρ').card) := by
  -- the positions of the active rows lie below `pre h`
  have hpos : ∀ ρ, ρ ≤ h → ∀ y ∈ rowF caps x ρ, ∃ p, pre caps (ρ - 1) ≤ p ∧ p < pre caps ρ ∧
      p < pre caps h ∧ x p = y := by
    intro ρ hρ y hy
    obtain ⟨_, p, h1, h2, h3⟩ := (mem_rowF caps x ρ y).mp hy
    exact ⟨p, h1, h2, lt_of_lt_of_le h2 (pre_mono caps hρ), h3⟩
  have hsubT : ∀ ρ, ρ ≤ h → rowF caps x ρ ⊆ T := by
    intro ρ hρ y hy
    obtain ⟨p, _, _, hp, rfl⟩ := hpos ρ hρ y hy
    exact (hT _).mpr ⟨p, hp, rfl⟩
  have hcard : ∀ ρ, ρ ≤ h → (rowF caps x ρ).card = capR caps ρ := by
    intro ρ hρ
    by_cases h0 : ρ = 0
    · subst h0; simp [rowF, capR]
    · unfold rowF
      rw [ite_eq_right h0, Finset.card_image_of_injOn, Nat.card_Ico,
        pre_capR caps ρ (by omega) (by omega)]
      · omega
      · intro p hp p' hp' hpp'
        simp only [Finset.coe_Ico, Set.mem_Ico] at hp hp'
        have := pre_mono caps hρ
        exact hinj p p' (by omega) (by omega) hpp'
  have hdisj : ∀ ρ ρ', ρ ≤ h → ρ' ≤ h → ρ ≠ ρ' → Disjoint (rowF caps x ρ) (rowF caps x ρ') := by
    intro ρ ρ' hρ hρ' hne
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨p, h1, h2, hp, rfl⟩ := hpos ρ hρ y hy
    obtain ⟨p', h1', h2', hp', hpp'⟩ := hpos ρ' hρ' _ hy'
    have heq := hinj p' p hp' hp hpp'
    subst heq
    have hr1 : 1 ≤ ρ := ((mem_rowF caps x ρ _).mp hy).1
    have hr1' : 1 ≤ ρ' := ((mem_rowF caps x ρ' _).mp hy').1
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := pre_mono caps (show ρ ≤ ρ' - 1 by omega)
      omega
    · have := pre_mono caps (show ρ' ≤ ρ - 1 by omega)
      omega
  constructor
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := (hT y).mp hy
    obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_block caps h p hp
    exact ⟨ρ, h1, h2, (mem_rowF caps x ρ _).mpr ⟨h1, p, h3, h4, rfl⟩⟩
  · intro ρ ρ' hρ hρ' hne
    have hfilter : (T.filter fun y => y ∈ rowF caps x ρ ∨ y ∈ rowF caps x ρ') =
        rowF caps x ρ ∪ rowF caps x ρ' := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · exact fun hy => hy.2
      · intro hy
        refine ⟨?_, hy⟩
        rcases hy with hy | hy
        · exact hsubT ρ hρ hy
        · exact hsubT ρ' hρ' hy
    rw [hfilter, Finset.card_union_of_disjoint (hdisj ρ ρ' hρ hρ' hne), hcard ρ hρ, hcard ρ' hρ']

end DescUnary

end OpenProblems
