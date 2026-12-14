import CQC.Final.ConcForm

/-!
# The reduction with natural-number data, and its correctness

`cred c` is the pair of concrete queries `(Q₁, Q₂)` built from the coded form (4) of the machine
`c.decode`: the coordinates are the sorted distinct observation codes (`cco`), the lists `S_ℓ`,
`T_j` are given by their coordinates (`posSet`, `negSet`).

`cred_spec`: assuming Lemma 3, `bagCont (cred c) ↔ ¬ haltsCode c`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CQC

namespace Conc

open LForm Reduction Prop5

/-! ### Sorting -/

/-- The distinct elements of a list, in increasing order. -/
def sortDedup (l : List ℕ) : List ℕ :=
  (List.range (l.foldr max 0 + 1)).filter fun k => decide (k ∈ l)

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem pairwise_range_filter (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter p

theorem pairwise_toL {n : ℕ} (A : Finset (Fin n)) : (toL A).Pairwise (· < ·) := by
  unfold toL
  exact List.Pairwise.map _ (fun a b h => h) (Finset.sortedLT_sort A).pairwise

theorem sortDedup_eq (l : List ℕ) : sortDedup l = l.toFinset.sort (· ≤ ·) := by
  apply List.Pairwise.eq_of_mem_iff (pairwise_range_filter _ _)
    (Finset.sortedLT_sort _).pairwise
  intro x
  simp only [sortDedup, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_sort,
    List.mem_toFinset]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_of_le (le_foldr_max h), h⟩

/-! ### Coordinates of sets -/

/-- The coordinates of the set `S_ℓ ∪ {⋆}` for the observation codes `A`. -/
def posSet (cs A : List ℕ) : List ℕ :=
  (List.range (cs.length + 1)).filter fun k =>
    decide (k = cs.length ∨ (k < cs.length ∧ cs.getD k 0 ∈ A))

/-- The coordinates of the set `T_j` for the observation codes `A`. -/
def negSet (cs A : List ℕ) : List ℕ :=
  (List.range (cs.length + 1)).filter fun k => decide (k < cs.length ∧ cs.getD k 0 ∈ A)

section Generic

variable {α : Type} [DecidableEq α] [Inhabited α] (code : α → ℕ) (L : LForm α)

/-- `S_ℓ ∪ {⋆}` from the set of codes. -/
def FS (A : Finset ℕ) : Finset (Fin (nC code L)) :=
  univ.filter fun k => k = Fin.last _ ∨
    ∃ h : k.1 < (coords code L).length, (coords code L).get ⟨k.1, h⟩ ∈ A

/-- `T_j` from the set of codes. -/
def FT (A : Finset ℕ) : Finset (Fin (nC code L)) :=
  univ.filter fun k => ∃ h : k.1 < (coords code L).length, (coords code L).get ⟨k.1, h⟩ ∈ A

theorem FS_image (B : Finset α) : FS code L (B.image code) = insert (Fin.last _) (toPos code L B) := by
  ext k
  simp only [FS, toPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]

theorem FT_image (B : Finset α) : FT code L (B.image code) = toPos code L B := rfl

theorem toL_FS (l : List ℕ) : toL (FS code L l.toFinset) = posSet (coords code L) l := by
  apply List.Pairwise.eq_of_mem_iff (pairwise_toL _) (pairwise_range_filter _ _)
  intro x
  simp only [toL, List.mem_map, Finset.mem_sort, FS, Finset.mem_filter, Finset.mem_univ,
    true_and, List.mem_toFinset, posSet, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k.2, ?_⟩
    rcases hk with hk | ⟨h, hm⟩
    · left; rw [hk]; rfl
    · right
      refine ⟨h, ?_⟩
      rw [List.getD_eq_getElem _ _ h]
      exact hm
  · rintro ⟨hx, hx' | ⟨h, hm⟩⟩
    · refine ⟨Fin.last _, Or.inl rfl, ?_⟩
      rw [hx']; rfl
    · refine ⟨⟨x, hx⟩, Or.inr ⟨h, ?_⟩, rfl⟩
      rw [List.getD_eq_getElem _ _ h] at hm
      exact hm

theorem toL_FT (l : List ℕ) : toL (FT code L l.toFinset) = negSet (coords code L) l := by
  apply List.Pairwise.eq_of_mem_iff (pairwise_toL _) (pairwise_range_filter _ _)
  intro x
  simp only [toL, List.mem_map, Finset.mem_sort, FT, Finset.mem_filter, Finset.mem_univ,
    true_and, List.mem_toFinset, negSet, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨h, hm⟩, rfl⟩
    refine ⟨k.2, h, ?_⟩
    rw [List.getD_eq_getElem _ _ h]
    exact hm
  · rintro ⟨hx, h, hm⟩
    refine ⟨⟨x, hx⟩, ⟨h, ?_⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ h] at hm
    exact hm

theorem perm_S (P : List (List ℕ)) (hP : msets P = (pos L).map (Finset.image code)) :
    (P.map fun l => FS code L l.toFinset).Perm (Slist code L) := by
  rw [← Multiset.coe_eq_coe, Slist, sortSets_coe]
  have : ((P.map fun l => FS code L l.toFinset : List _) : Multiset _) = (msets P).map (FS code L) := by
    rw [msets, Multiset.map_coe, List.map_map]
    rfl
  rw [this, hP, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro B _
  exact FS_image code L B

theorem perm_T (N : List (List ℕ)) (hN : msets N = (neg L).map (Finset.image code)) :
    (N.map fun l => FT code L l.toFinset).Perm (Tlist code L) := by
  rw [← Multiset.coe_eq_coe, Tlist, sortSets_coe]
  have : ((N.map fun l => FT code L l.toFinset : List _) : Multiset _) = (msets N).map (FT code L) := by
    rw [msets, Multiset.map_coe, List.map_map]
    rfl
  rw [this, hN, Multiset.map_map]
  rfl

theorem sup_image (f : α → ℕ) (m : Multiset (Finset α)) :
    (m.sup).image f = (m.map (Finset.image f)).sup := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons A m ih => simp [Finset.image_union, ih]

theorem msets_sup (P : List (List ℕ)) : (msets P).sup = P.flatten.toFinset := by
  induction P with
  | nil => rfl
  | cons A P ih =>
    have : msets (A :: P) = A.toFinset ::ₘ msets P := rfl
    rw [this, Multiset.sup_cons, ih, List.flatten_cons, List.toFinset_append]

theorem coords_eq (hNZ : NZ L) (P N : List (List ℕ))
    (hP : msets P = (pos L).map (Finset.image code)) (hN : msets N = (neg L).map (Finset.image code)) :
    coords code L = sortDedup (P ++ N).flatten := by
  rw [sortDedup_eq, coords, support_eq_of_NZ hNZ, sup_image, Multiset.map_add, ← hP, ← hN,
    ← msets_append, msets_sup]

end Generic

/-! ### Nonzero coefficients of (4) -/

section NZ

variable {Sym : Type} [DecidableEq Sym]

theorem NZ_code_form (c : Code) : NZ (Code.form Sym c) := by
  cases c <;> simp only [Code.form] <;> (try apply NZ_ite) <;> first | apply NZ_fH | apply NZ_fMI

theorem NZ_code2_form (a : Sym) (c : Code2) : NZ (Code2.form Sym a c) := by
  cases c <;> simp only [Code2.form] <;> (try apply NZ_ite) <;> apply NZ_fH

theorem NZ_form4 [Fintype Sym] (S : RuleSystem Sym) : NZ (form4 S) := by
  unfold form4
  apply NZ_add
  · apply NZ_scale (by norm_num)
    unfold deltaForm
    refine NZ_add (NZ_add (NZ_add ?_ ?_) ?_) ?_
    · exact NZ_sum _ _ fun c _ => NZ_code_form c
    · exact NZ_sum _ _ fun a _ => NZ_sum _ _ fun c _ => NZ_code2_form a c
    · exact NZ_sum _ _ fun i _ => NZ_sum _ _ fun ρ _ => NZ_fH _ _
    · exact NZ_sum _ _ fun i _ => NZ_sum _ _ fun a _ => NZ_fH _ _
  · apply NZ_negate
    exact NZ_sum _ _ fun i _ => NZ_fH _ _

end NZ

/-! ### The reduction -/

/-- The sorted observation codes of (4) for the machine `c`. -/
noncomputable def cco (c : MCode) : List ℕ := sortDedup (cP c ++ cN c).flatten

/-- **The reduction with natural-number data.** -/
noncomputable def cred (c : MCode) : NCQ × NCQ :=
  (cQ1 ((cco c).length + 1) ((cP c).map (posSet (cco c))) ((cN c).map (negSet (cco c))),
    cQ2 ((cco c).length + 1) ((cP c).map (posSet (cco c))) ((cN c).map (negSet (cco c))))

theorem cco_eq (c : MCode) : cco c = coords (obsCode symCode) (form4 c.decode.ruleSystem) :=
  (coords_eq _ _ (NZ_form4 _) _ _ (cP_spec c) (cN_spec c)).symm

theorem cred_eq_aux {α : Type} [DecidableEq α] [Inhabited α] (code : α → ℕ) (L : LForm α)
    (P N : List (List ℕ)) (cs : List ℕ) (hcs : cs = coords code L) :
    (cQ1 (cs.length + 1) (P.map (posSet cs)) (N.map (negSet cs)),
      cQ2 (cs.length + 1) (P.map (posSet cs)) (N.map (negSet cs))) =
    ((Q1 (P.map fun l => FS code L l.toFinset) (N.map fun l => FT code L l.toFinset)).rename enc1,
      (Q2 (P.map fun l => FS code L l.toFinset) (N.map fun l => FT code L l.toFinset)).rename
        (enc2 _ _)) := by
  subst hcs
  rw [← cQ1_eq, ← cQ2_eq, List.map_map, List.map_map]
  have e1 : (toL ∘ fun l : List ℕ => FS code L l.toFinset) = posSet (coords code L) := by
    funext l; exact toL_FS code L l
  have e2 : (toL ∘ fun l : List ℕ => FT code L l.toFinset) = negSet (coords code L) := by
    funext l; exact toL_FT code L l
  rw [e1, e2]

/-- **Correctness of the reduction** (assuming Lemma 3). -/
theorem cred_spec (hL3 : Lemma3All) (c : MCode) : bagCont (cred c) ↔ ¬ haltsCode c := by
  have h := cred_eq_aux (obsCode symCode) (form4 c.decode.ruleSystem) (cP c) (cN c) (cco c)
    (cco_eq c)
  unfold bagCont
  rw [show cred c = _ from h]
  simp only
  rw [bagContained_rename_iff enc1_injective (enc2_injective _ _)]
  unfold haltsCode
  rw [machine_spec_perm c.decode (obsCode_injective symCode_injective) (hL3 _) _ _
    (perm_S _ _ (cP c) (cP_spec c)) (perm_T _ _ (cN c) (cN_spec c)), not_not]

end Conc

end CQC
