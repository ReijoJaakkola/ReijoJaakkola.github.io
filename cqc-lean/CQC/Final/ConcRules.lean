import CQC.Final.ConcMachine

/-!
# The coded symbols, words and rules of a machine
-/

set_option linter.unusedSectionVars false

open Finset

namespace CQC

namespace Conc

open Machine

variable (c : MCode)

/-- Codes of symbols of the machine `c.decode`. -/
def cSymOK (n : ℕ) : Prop := sL n < c.2.1 + 1 ∧ sH n < c.1 + 2 ∧ sLf n < 2 ∧ sRf n < 2 ∧ sP n < 16

instance : DecidablePred (cSymOK c) := fun n => by unfold cSymOK; infer_instance

/-- A bound on the symbol codes. -/
def cBound : ℕ := mkS (c.2.1 + 1) (c.1 + 2) 2 2 16

/-- All symbol codes. -/
def cSyms : List ℕ := (List.range (cBound c)).filter fun n => decide (cSymOK c n)

/-- Decoding of symbol codes. -/
def symDec (n : ℕ) : SymC c :=
  ⟨⟨sL n % (c.2.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    if sH n = 0 then none else some ⟨(sH n - 1) % (c.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    decide (sLf n = 1), decide (sRf n = 1), ⟨sP n % 16, Nat.mod_lt _ (by norm_num)⟩⟩

theorem toNat_decide_eq_one {x : ℕ} (h : x < 2) : (decide (x = 1)).toNat = x := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl

theorem symCode_symDec {n : ℕ} (h : cSymOK c n) : symCode (symDec c n) = n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [symCode_eq]
  conv_rhs => rw [← mkS_acc n]
  simp only [symDec]
  have hh : headCode (if sH n = 0 then none else
      some (⟨(sH n - 1) % (c.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (c.1 + 1))) = sH n := by
    split_ifs with h0
    · simp [headCode, h0]
    · simp only [headCode]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hh, toNat_decide_eq_one h3, toNat_decide_eq_one h4, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h5]

theorem symCode_ok (s : SymC c) : cSymOK c (symCode s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sL_symCode]; exact s.letter.2
  · rw [sH_symCode]; exact headCode_lt _
  · rw [sLf_symCode]; cases s.lf <;> simp
  · rw [sRf_symCode]; cases s.rf <;> simp
  · rw [sP_symCode]; exact s.phase.2

theorem symDec_symCode (s : SymC c) : symDec c (symCode s) = s :=
  symCode_injective (symCode_symDec c (symCode_ok c s))

theorem lt_cBound_of_ok {n : ℕ} (h : cSymOK c n) : n < cBound c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [← mkS_acc n]
  exact mkS_lt h1 h2 h3 h4 h5

theorem mem_cSyms {n : ℕ} : n ∈ cSyms c ↔ cSymOK c n := by
  simp only [cSyms, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨lt_cBound_of_ok c h, h⟩⟩

theorem mem_cSyms' {n : ℕ} : n ∈ cSyms c ↔ ∃ s : SymC c, symCode s = n := by
  rw [mem_cSyms]
  constructor
  · intro h
    exact ⟨_, symCode_symDec c h⟩
  · rintro ⟨s, rfl⟩
    exact symCode_ok c s

theorem nodup_cSyms : (cSyms c).Nodup := List.nodup_range.filter _

/-! ### Words -/

/-- All words of length `1, 2, 3` of symbol codes. -/
def cWords : List (List ℕ) :=
  (cSyms c).map (fun x => [x]) ++ ((cSyms c).flatMap fun x => (cSyms c).map fun y => [x, y]) ++
    ((cSyms c).flatMap fun x => (cSyms c).flatMap fun y => (cSyms c).map fun z => [x, y, z])

theorem mem_cWords {u : List ℕ} :
    u ∈ cWords c ↔ 1 ≤ u.length ∧ u.length ≤ 3 ∧ ∀ x ∈ u, x ∈ cSyms c := by
  simp only [cWords, List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, rfl⟩) | ⟨x, hx, y, hy, z, hz, rfl⟩)
    · simp [hx]
    · simp [hx, hy]
    · simp [hx, hy, hz]
  · rintro ⟨h1, h3, hu⟩
    match u, h1, h3, hu with
    | [x], _, _, hu => exact Or.inl (Or.inl ⟨x, hu x (by simp), rfl⟩)
    | [x, y], _, _, hu => exact Or.inl (Or.inr ⟨x, hu x (by simp), y, hu y (by simp), rfl⟩)
    | [x, y, z], _, _, hu =>
      exact Or.inr ⟨x, hu x (by simp), y, hu y (by simp), z, hu z (by simp), rfl⟩
    | [], h1, _, _ => simp at h1
    | _ :: _ :: _ :: _ :: _, _, h3, _ => simp only [List.length_cons] at h3; omega

theorem nodup_cWords : (cWords c).Nodup := by
  have hs := nodup_cSyms c
  unfold cWords
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hs.map fun x y h => by simpa using h
  · rw [List.nodup_flatMap]
    refine ⟨fun x _ => hs.map fun y y' h => by simpa using h, ?_⟩
    refine hs.pairwise_of_forall_ne fun x _ x' _ hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨y, _, rfl⟩ ⟨y', _, h⟩
    simp only [List.cons.injEq] at h
    exact hne h.1.symm
  · simp only [List.mem_map, List.mem_flatMap]
    rintro _ ⟨x, _, rfl⟩ _ ⟨x', _, y, _, rfl⟩ h
    simp at h
  · rw [List.nodup_flatMap]
    refine ⟨fun x _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun y _ => hs.map fun z z' h => by simpa using h, ?_⟩
      refine hs.pairwise_of_forall_ne fun y _ y' _ hne => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro _ ⟨z, _, rfl⟩ ⟨z', _, h⟩
      simp only [List.cons.injEq] at h
      exact hne h.2.1.symm
    · refine hs.pairwise_of_forall_ne fun x _ x' _ hne => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_flatMap]
      rintro _ ⟨y, _, z, _, rfl⟩ ⟨y', _, z', _, h⟩
      simp only [List.cons.injEq] at h
      exact hne h.1.symm
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap]
    rintro _ (⟨x, _, rfl⟩ | ⟨x, _, y, _, rfl⟩) _ ⟨x', _, y', _, z', _, rfl⟩ h <;> simp at h

theorem mem_words_iff {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ]
    {w : List (Sym Q Γ)} : w ∈ (words : Finset (List (Sym Q Γ))) ↔ 1 ≤ w.length ∧ w.length ≤ 3 := by
  constructor
  · intro h
    unfold words at h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
        exact ⟨by simp, by simp⟩
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h
        exact ⟨by simp, by simp⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨by simp, by simp⟩
  · rintro ⟨h1, h3⟩
    exact mem_words h1 h3

theorem mem_cWords' {u : List ℕ} :
    u ∈ cWords c ↔ ∃ w ∈ (words : Finset (List (SymC c))), w.map symCode = u := by
  rw [mem_cWords]
  constructor
  · rintro ⟨h1, h3, hu⟩
    refine ⟨u.map (symDec c), ?_, ?_⟩
    · rw [mem_words_iff, List.length_map]; exact ⟨h1, h3⟩
    · rw [List.map_map]
      conv_rhs => rw [← List.map_id u]
      apply List.map_congr_left
      intro x hx
      rw [Function.comp_apply, id_eq]
      exact symCode_symDec c ((mem_cSyms c).mp (hu x hx))
  · rintro ⟨w, hw, rfl⟩
    rw [mem_words_iff] at hw
    refine ⟨by simpa using hw.1, by simpa using hw.2, ?_⟩
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact (mem_cSyms' c).mpr ⟨s, rfl⟩

/-! ### Rules -/

/-- Codes of rules. -/
def rcode {a b : ℕ} (ρ : Rule (Sym (Fin a) (Fin b))) : List ℕ × ℕ × ℕ :=
  (ρ.1.map symCode, ρ.2.1, symCode ρ.2.2)

theorem rcode_injective {a b : ℕ} : Function.Injective (rcode (a := a) (b := b)) := by
  rintro ⟨u, k, s⟩ ⟨u', k', s'⟩ h
  simp only [rcode, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [(List.map_injective_iff.mpr symCode_injective) h1, h2, symCode_injective h3]

/-- The coded phase rules. -/
def phaseC : List (List ℕ × ℕ × ℕ) :=
  ((cSyms c).filter fun n => decide (sP n < 15)).map fun n => ([n], 0, incP n)

/-- The coded step rules. -/
def stepC : List (List ℕ × ℕ × ℕ) :=
  (cWords c).flatMap fun u =>
    ((List.range 3).filter fun b => cValidB c u b).map fun b => (u, b, cOut c u b)

/-- The coded rules. -/
def crules : List (List ℕ × ℕ × ℕ) := phaseC c ++ stepC c

theorem mem_phaseC {x : List ℕ × ℕ × ℕ} :
    x ∈ phaseC c ↔ ∃ ρ ∈ (phaseRules : Finset (Rule (SymC c))), rcode ρ = x := by
  simp only [phaseC, List.mem_map, List.mem_filter, decide_eq_true_eq, phaseRules,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨n, ⟨hn, h15⟩, rfl⟩
    obtain ⟨s, rfl⟩ := (mem_cSyms' c).mp hn
    refine ⟨_, ⟨s, by simpa using h15, rfl⟩, ?_⟩
    simp [rcode, incP_eq]
  · rintro ⟨_, ⟨s, h15, rfl⟩, rfl⟩
    refine ⟨symCode s, ⟨(mem_cSyms' c).mpr ⟨s, rfl⟩, by simpa using h15⟩, ?_⟩
    simp [rcode, incP_eq]

theorem mem_stepC {x : List ℕ × ℕ × ℕ} :
    x ∈ stepC c ↔ ∃ ρ ∈ c.decode.stepRules, rcode ρ = x := by
  simp only [stepC, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, stepRules,
    Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨u, hu, b, ⟨hb, hv⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (mem_cWords' c).mp hu
    refine ⟨(w, b, c.decode.stepOut w b), ⟨(w, b), ⟨⟨hw, hb⟩, (cValidB_eq c w b).mp hv⟩, rfl⟩, ?_⟩
    simp [rcode, cOut_eq]
  · rintro ⟨_, ⟨⟨w, b⟩, ⟨⟨hw, hb⟩, hv⟩, rfl⟩, rfl⟩
    refine ⟨w.map symCode, (mem_cWords' c).mpr ⟨w, hw, rfl⟩, b, ⟨hb, (cValidB_eq c w b).mpr hv⟩, ?_⟩
    simp [rcode, cOut_eq]

theorem mem_crules {x : List ℕ × ℕ × ℕ} : x ∈ crules c ↔ ∃ ρ ∈ c.decode.rules, rcode ρ = x := by
  rw [crules, List.mem_append, mem_phaseC, mem_stepC]
  simp only [rules, Finset.mem_union]
  constructor
  · rintro (⟨ρ, h, rfl⟩ | ⟨ρ, h, rfl⟩)
    · exact ⟨ρ, Or.inl h, rfl⟩
    · exact ⟨ρ, Or.inr h, rfl⟩
  · rintro ⟨ρ, h | h, rfl⟩
    · exact Or.inl ⟨ρ, h, rfl⟩
    · exact Or.inr ⟨ρ, h, rfl⟩

theorem nodup_crules : (crules c).Nodup := by
  unfold crules
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · unfold phaseC
    exact ((nodup_cSyms c).filter _).map fun n n' h => by
      simp only [Prod.mk.injEq, List.cons.injEq, and_true] at h
      exact h.1
  · unfold stepC
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => (List.nodup_range.filter _).map fun b b' h => by
      simp only [Prod.mk.injEq, true_and] at h
      exact h.1, ?_⟩
    refine (nodup_cWords c).pairwise_of_forall_ne fun u _ u' _ hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨b, _, rfl⟩ ⟨b', _, h⟩
    simp only [Prod.mk.injEq] at h
    exact hne h.1.symm
  · intro x hx y hy hxy
    subst hxy
    simp only [phaseC, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨n, ⟨_, h15⟩, rfl⟩ := hx
    simp only [stepC, List.mem_flatMap, List.mem_map, List.mem_filter] at hy
    obtain ⟨u, _, b, ⟨_, hv⟩, h⟩ := hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rw [cValidB_iff] at hv
    have := hv.2.2.2.1 n (by simp)
    omega

end Conc

end CQC
