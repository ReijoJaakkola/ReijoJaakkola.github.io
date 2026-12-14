import CQC.Final.ConcRules

/-!
# The form (4) of a coded machine, with natural-number data

`cP c`, `cN c` are lists of lists of observation codes whose multisets of underlying sets are the
images under `obsCode symCode` of the multisets `pos`, `neg` of the form `form4` of the machine
`c.decode` (`cP_spec`, `cN_spec`). The terms of lists I and III do not depend on the machine and
are a constant (`kP`, `kN`).
-/

set_option linter.unusedSectionVars false

open Finset

namespace CQC

namespace LForm

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem pos_add (L L' : LForm α) : pos (L + L') = pos L + pos L' := Multiset.add_bind _ _ _
theorem neg_add (L L' : LForm α) : neg (L + L') = neg L + neg L' := Multiset.add_bind _ _ _
theorem pos_zero : pos (0 : LForm α) = 0 := Multiset.zero_bind _
theorem neg_zero : neg (0 : LForm α) = 0 := Multiset.zero_bind _

theorem pos_sum {ι : Type*} (s : Finset ι) (f : ι → LForm α) :
    pos (∑ i ∈ s, f i) = ∑ i ∈ s, pos (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pos_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pos_add, ih]

theorem neg_sum {ι : Type*} (s : Finset ι) (f : ι → LForm α) :
    neg (∑ i ∈ s, f i) = ∑ i ∈ s, neg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [neg_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, neg_add, ih]

theorem toNat_mul_of_nonneg {c : ℤ} (hc : 0 ≤ c) (x : ℤ) : (c * x).toNat = c.toNat * x.toNat := by
  rcases le_or_gt 0 x with hx | hx
  · exact Int.toNat_mul hc hx
  · have : c * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hx.le
    rw [Int.toNat_of_nonpos this, Int.toNat_of_nonpos hx.le, mul_zero]

theorem bind_nsmul {γ : Type*} (L : Multiset γ) (k : ℕ) (f : γ → Multiset (Finset α)) :
    L.bind (fun t => k • f t) = k • L.bind f := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih => rw [Multiset.cons_bind, Multiset.cons_bind, ih, nsmul_add]

theorem pos_scale {c : ℤ} (hc : 0 ≤ c) (L : LForm α) :
    pos (L.map fun t => (c * t.1, t.2)) = c.toNat • pos L := by
  unfold pos
  rw [Multiset.bind_map]
  simp only [toNat_mul_of_nonneg hc, ← Multiset.nsmul_replicate]
  exact bind_nsmul L c.toNat _

theorem neg_scale {c : ℤ} (hc : 0 ≤ c) (L : LForm α) :
    neg (L.map fun t => (c * t.1, t.2)) = c.toNat • neg L := by
  unfold neg
  rw [Multiset.bind_map]
  simp only [← mul_neg, toNat_mul_of_nonneg hc, ← Multiset.nsmul_replicate]
  exact bind_nsmul L c.toNat _

theorem pos_negate (L : LForm α) : pos (L.map fun t => (-t.1, t.2)) = neg L := by
  unfold pos neg
  rw [Multiset.bind_map]

theorem neg_negate (L : LForm α) : neg (L.map fun t => (-t.1, t.2)) = pos L := by
  unfold pos neg
  rw [Multiset.bind_map]
  simp

theorem pos_fH (A B : Finset α) : pos (fH A B) = (A ∪ B) ::ₘ 0 := by
  simp [pos, fH]

theorem neg_fH (A B : Finset α) : neg (fH A B) = B ::ₘ 0 := by
  simp [neg, fH]

theorem pos_fMI (A B C : Finset α) : pos (fMI A B C) = (A ∪ C) ::ₘ (B ∪ C) ::ₘ 0 := by
  simp [pos, fMI]

theorem neg_fMI (A B C : Finset α) : neg (fMI A B C) = (A ∪ B ∪ C) ::ₘ C ::ₘ 0 := by
  simp [neg, fMI]

/-- Changing the labels of a form. -/
def mapT (g : α → β) (t : ℤ × Finset α) : ℤ × Finset β := (t.1, t.2.image g)

theorem pos_mapT (g : α → β) (L : LForm α) : pos (L.map (mapT g)) = (pos L).map (Finset.image g) := by
  unfold pos
  rw [Multiset.bind_map, Multiset.map_bind]
  simp [mapT, Multiset.map_replicate]

theorem neg_mapT (g : α → β) (L : LForm α) : neg (L.map (mapT g)) = (neg L).map (Finset.image g) := by
  unfold neg
  rw [Multiset.bind_map, Multiset.map_bind]
  simp [mapT, Multiset.map_replicate]

theorem map_fH (g : α → β) (A B : Finset α) :
    (fH A B).map (mapT g) = fH (A.image g) (B.image g) := by
  simp [fH, mapT, Finset.image_union]

theorem map_fMI (g : α → β) (A B C : Finset α) :
    (fMI A B C).map (mapT g) = fMI (A.image g) (B.image g) (C.image g) := by
  simp [fMI, mapT, Finset.image_union]

/-- All coefficients are nonzero. -/
def NZ (L : LForm α) : Prop := ∀ t ∈ L, t.1 ≠ 0

theorem NZ_add {L L' : LForm α} (h : NZ L) (h' : NZ L') : NZ (L + L') := by
  intro t ht
  rcases Multiset.mem_add.mp ht with ht | ht
  · exact h t ht
  · exact h' t ht

theorem NZ_zero : NZ (0 : LForm α) := by intro t ht; simp at ht

theorem NZ_sum {ι : Type*} (s : Finset ι) (f : ι → LForm α) (h : ∀ i ∈ s, NZ (f i)) :
    NZ (∑ i ∈ s, f i) := by
  intro t ht
  obtain ⟨i, hi, ht⟩ := Multiset.mem_sum.mp ht
  exact h i hi t ht

theorem NZ_fH (A B : Finset α) : NZ (fH A B) := by
  intro t ht
  simp only [fH, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ht
  rcases ht with rfl | rfl <;> simp

theorem NZ_fMI (A B C : Finset α) : NZ (fMI A B C) := by
  intro t ht
  simp only [fMI, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp

theorem NZ_ite {p : Prop} [Decidable p] {L : LForm α} (h : NZ L) : NZ (if p then L else 0) := by
  split_ifs
  · exact h
  · exact NZ_zero

theorem NZ_scale {c : ℤ} (hc : c ≠ 0) {L : LForm α} (h : NZ L) :
    NZ (L.map fun t => (c * t.1, t.2)) := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := Multiset.mem_map.mp ht
  exact mul_ne_zero hc (h t' ht')

theorem NZ_negate {L : LForm α} (h : NZ L) : NZ (L.map fun t => (-t.1, t.2)) := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := Multiset.mem_map.mp ht
  exact neg_ne_zero.mpr (h t' ht')

/-- For a form with nonzero coefficients the support is the union of the sets in `pos` and
`neg`. -/
theorem support_eq_of_NZ {L : LForm α} (h : NZ L) : support L = (pos L + neg L).sup := by
  apply le_antisymm
  · apply Multiset.sup_le.mpr
    intro A hA
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hA
    apply Multiset.le_sup
    rcases lt_or_gt_of_ne (h t ht) with hneg | hpos
    · apply Multiset.mem_add.mpr (Or.inr _)
      apply Multiset.mem_bind.mpr ⟨t, ht, ?_⟩
      apply Multiset.mem_replicate.mpr ⟨?_, rfl⟩
      omega
    · apply Multiset.mem_add.mpr (Or.inl _)
      apply Multiset.mem_bind.mpr ⟨t, ht, ?_⟩
      apply Multiset.mem_replicate.mpr ⟨?_, rfl⟩
      omega
  · apply Multiset.sup_le.mpr
    intro A hA
    rcases Multiset.mem_add.mp hA with hA | hA
    · exact subset_support_pos hA
    · exact subset_support_neg hA

end LForm

namespace Conc

open LForm Obs Idx

/-! ### Changing the symbols of observations -/

/-- Change the symbol of observations. -/
def omap {S S' : Type} (f : S → S') : Obs S → Obs S'
  | .X i => .X i
  | .W i => .W i
  | .E i j => .E i j
  | .Z i j => .Z i j
  | .D i a r => .D i (f a) r

variable {S S' : Type} [DecidableEq S] [DecidableEq S']

theorem image_Gset (f : S → S') (i : Idx) : (Gset i : Finset (Obs S)).image (omap f) = Gset i := by
  simp [Gset, Yset, Finset.image_union, omap]

theorem image_Yset (f : S → S') (i : Idx) : (Yset i : Finset (Obs S)).image (omap f) = Yset i := by
  simp [Yset, Finset.image_union, omap]

theorem image_Lset (f : S → S') (i : Idx) : (Lset i : Finset (Obs S)).image (omap f) = Lset i := by
  simp [Lset, Finset.image_union, omap]

/-- The terms of lists I and III do not depend on the symbols. -/
theorem code_form_natural (f : S → S') (c : Code) :
    Code.form S' c = (Code.form S c).map (mapT (omap f)) := by
  cases c <;> simp only [Code.form] <;> (try split_ifs) <;>
    simp [map_fH, map_fMI, Finset.image_union, omap, image_Gset, image_Yset, image_Lset]

theorem obsCode_omap_empty {S : Type} (sc : S → ℕ) (o : Obs Empty) :
    obsCode sc (omap (fun e : Empty => e.elim) o) = obsCode (fun e : Empty => e.elim) o := by
  cases o with
  | D i a r => exact a.elim
  | _ => rfl

/-- The positive sets of lists I and III (coded). -/
noncomputable def kPm : Multiset (Finset ℕ) :=
  (pos (∑ c : Code, Code.form Empty c)).map (Finset.image (obsCode fun e : Empty => e.elim))

/-- The negative sets of lists I and III (coded). -/
noncomputable def kNm : Multiset (Finset ℕ) :=
  (neg (∑ c : Code, Code.form Empty c)).map (Finset.image (obsCode fun e : Empty => e.elim))

noncomputable def kP : List (List ℕ) := (kPm.map Finset.toList).toList
noncomputable def kN : List (List ℕ) := (kNm.map Finset.toList).toList

theorem coe_toList_toFinset (m : Multiset (Finset ℕ)) :
    ((((m.map Finset.toList).toList).map List.toFinset : List (Finset ℕ)) : Multiset (Finset ℕ)) =
      m := by
  rw [← Multiset.map_coe, Multiset.coe_toList, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id m]
  apply Multiset.map_congr rfl
  intro A _
  simp

theorem kP_spec : ((kP.map List.toFinset : List (Finset ℕ)) : Multiset (Finset ℕ)) = kPm :=
  coe_toList_toFinset _

theorem kN_spec : ((kN.map List.toFinset : List (Finset ℕ)) : Multiset (Finset ℕ)) = kNm :=
  coe_toList_toFinset _

theorem map_finset_sum {ι γ δ : Type*} (s : Finset ι) (f : ι → Multiset γ) (g : γ → δ) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g :=
  map_sum (Multiset.mapAddMonoidHom g) f s

theorem image_obsCode_omap {S : Type} [DecidableEq S] (sc : S → ℕ) (A : Finset (Obs Empty)) :
    ((A.image (omap fun e : Empty => e.elim)).image (obsCode sc)) =
      A.image (obsCode fun e : Empty => e.elim) := by
  rw [Finset.image_image]
  congr 1
  funext o
  exact obsCode_omap_empty sc o

theorem code_part_pos {S : Type} [DecidableEq S] (sc : S → ℕ) :
    (pos (∑ c : Code, Code.form S c)).map (Finset.image (obsCode sc)) = kPm := by
  simp only [fun c => code_form_natural (fun e : Empty => e.elim) (S' := S) c, pos_sum, pos_mapT,
    map_finset_sum, Multiset.map_map, Function.comp_def, image_obsCode_omap, kPm]

theorem code_part_neg {S : Type} [DecidableEq S] (sc : S → ℕ) :
    (neg (∑ c : Code, Code.form S c)).map (Finset.image (obsCode sc)) = kNm := by
  simp only [fun c => code_form_natural (fun e : Empty => e.elim) (S' := S) c, neg_sum, neg_mapT,
    map_finset_sum, Multiset.map_map, Function.comp_def, image_obsCode_omap, kNm]

/-! ### Multisets of coded sets -/

/-- The multiset of the sets of a list of lists. -/
def msets (L : List (List ℕ)) : Multiset (Finset ℕ) := ((L.map List.toFinset : List (Finset ℕ)) :
  Multiset (Finset ℕ))

theorem msets_nil : msets [] = 0 := rfl

theorem msets_append (L L' : List (List ℕ)) : msets (L ++ L') = msets L + msets L' := by
  simp [msets]

theorem msets_flatMap {γ : Type*} (l : List γ) (G : γ → List (List ℕ)) :
    msets (l.flatMap G) = (l.map fun x => msets (G x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, msets_append, ih, List.map_cons, List.sum_cons]

theorem msets_replicate (k : ℕ) (L : List (List ℕ)) :
    msets (L.flatMap fun A => List.replicate k A) = k • msets L := by
  induction L with
  | nil => simp [msets]
  | cons A L ih =>
    rw [List.flatMap_cons, msets_append, ih]
    have e : msets (A :: L) = msets [A] + msets L := by
      rw [← msets_append]; rfl
    rw [e, nsmul_add]
    congr 1
    simp [msets, List.map_replicate, Multiset.nsmul_singleton, Multiset.coe_replicate]

theorem msets_single (A : List ℕ) : msets [A] = A.toFinset ::ₘ 0 := rfl

/-- Sums over a finite type as flat maps over its (constant) list of elements. -/
theorem sum_univ_eq {ι : Type} [Fintype ι] (G : ι → List (List ℕ)) :
    ∑ i : ι, msets (G i) = msets ((Finset.univ : Finset ι).toList.flatMap G) := by
  rw [msets_flatMap, Finset.sum_map_toList]

/-! ### Observation codes -/

def oX (i : Idx) : ℕ := Nat.pair 0 (idxCode i)
def oW (i : Idx) : ℕ := Nat.pair 1 (idxCode i)
def oE (i j : Idx) : ℕ := Nat.pair 2 (Nat.pair (idxCode i) (idxCode j))
def oZ (i j : Idx) : ℕ := Nat.pair 3 (Nat.pair (idxCode i) (idxCode j))
def oD (i : Idx) (s r : ℕ) : ℕ := Nat.pair 4 (Nat.pair (idxCode i) (Nat.pair s r))

section Obs

variable {S : Type} [DecidableEq S] (sc : S → ℕ)

theorem obsCode_X (i : Idx) : obsCode sc (.X i) = oX i := rfl
theorem obsCode_W (i : Idx) : obsCode sc (.W i) = oW i := rfl
theorem obsCode_E (i j : Idx) : obsCode sc (.E i j) = oE i j := rfl
theorem obsCode_Z (i j : Idx) : obsCode sc (.Z i j) = oZ i j := rfl
theorem obsCode_D (i : Idx) (a : S) (r : ℕ) : obsCode sc (.D i a r) = oD i (sc a) r := rfl

/-- List II for one symbol, positive sets. -/
def c2pos (s : ℕ) : Code2 → List (List ℕ)
  | .D1 r i => [[oD i s r, oX i]]
  | .D2 r i j => if i ≠ j then [[oD j s r, oE i j, oD i s r]] else []
  | .D3 r i j => if i ≠ j then [[oD i s (r + 1), oZ i j, oD j s r]] else []
  | .D4 r i j => if i ≠ j then [[oD j s r, oZ i j, oD i s (r + 1)]] else []

/-- List II for one symbol, negative sets. -/
def c2neg (s : ℕ) : Code2 → List (List ℕ)
  | .D1 _ i => [[oX i]]
  | .D2 r i j => if i ≠ j then [[oE i j, oD i s r]] else []
  | .D3 r i j => if i ≠ j then [[oZ i j, oD j s r]] else []
  | .D4 r i j => if i ≠ j then [[oZ i j, oD i s (r + 1)]] else []

theorem c2pos_spec (a : S) (k : Code2) :
    (pos (Code2.form S a k)).map (Finset.image (obsCode sc)) = msets (c2pos (sc a) k) := by
  cases k <;> simp only [Code2.form, c2pos] <;> (try split_ifs) <;>
    simp only [pos_fH, pos_zero, Multiset.map_cons, Multiset.map_zero, msets_single, msets_nil] <;>
    (try (congr 1 <;> ext x <;> simp [oX, oW, oE, oZ, oD, obsCode] <;> tauto))

theorem c2neg_spec (a : S) (k : Code2) :
    (neg (Code2.form S a k)).map (Finset.image (obsCode sc)) = msets (c2neg (sc a) k) := by
  cases k <;> simp only [Code2.form, c2neg] <;> (try split_ifs) <;>
    simp only [neg_fH, LForm.neg_zero, Multiset.map_cons, Multiset.map_zero, msets_single,
      msets_nil] <;>
    (try (congr 1 <;> ext x <;> simp [oX, oW, oE, oZ, oD, obsCode] <;> tauto))

/-- `B_i(u; k)` on codes. -/
def cBu (i : Idx) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | s :: u, k => oD (pl i) s k :: oD (mi i) s k :: cBu i u (k + 1)

theorem cBu_spec (i : Idx) (w : List S) (k : ℕ) :
    (cBu i (w.map sc) k).toFinset = (Bu i w k).image (obsCode sc) := by
  induction w generalizing k with
  | nil => simp [cBu, Bu]
  | cons a w ih =>
    rw [List.map_cons, cBu, Bu, Finset.image_union, ← ih]
    ext x
    simp [Bset, oX, oW, oE, oZ, oD, obsCode]
    try tauto

def rulePos (i : Idx) (x : List ℕ × ℕ × ℕ) : List (List ℕ) := [oD i x.2.2 x.2.1 :: oW i :: cBu i x.1 0]
def ruleNeg (i : Idx) (x : List ℕ × ℕ × ℕ) : List (List ℕ) := [oW i :: cBu i x.1 0]

theorem rulePos_spec (i : Idx) (ρ : Rule S) :
    (pos (ruleForm i ρ)).map (Finset.image (obsCode sc)) =
      msets (rulePos i (ρ.1.map sc, ρ.2.1, sc ρ.2.2)) := by
  obtain ⟨u, k, o⟩ := ρ
  simp only [ruleForm, pos_fH, Multiset.map_cons, Multiset.map_zero, rulePos, msets_single]
  congr 1
  rw [List.toFinset_cons, List.toFinset_cons, cBu_spec, Finset.image_union, Finset.image_union]
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  simp [oX, oW, oE, oZ, oD, obsCode]
  tauto

theorem ruleNeg_spec (i : Idx) (ρ : Rule S) :
    (neg (ruleForm i ρ)).map (Finset.image (obsCode sc)) =
      msets (ruleNeg i (ρ.1.map sc, ρ.2.1, sc ρ.2.2)) := by
  obtain ⟨u, k, o⟩ := ρ
  simp only [ruleForm, neg_fH, Multiset.map_cons, Multiset.map_zero, ruleNeg, msets_single]
  congr 1
  rw [List.toFinset_cons, cBu_spec, Finset.image_union]
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  simp [oX, oW, oE, oZ, oD, obsCode]
  try tauto

def livePos (i : Idx) (s : ℕ) : List (List ℕ) :=
  [[oX (pl i), oX (mi i), oW i, oX i, oD (pl i) s 0, oD (mi i) s 0]]
def liveNeg (i : Idx) (s : ℕ) : List (List ℕ) := [[oW i, oX i, oD (pl i) s 0, oD (mi i) s 0]]

theorem livePos_spec (i : Idx) (a : S) :
    (pos (liveForm i a)).map (Finset.image (obsCode sc)) = msets (livePos i (sc a)) := by
  simp only [liveForm, pos_fH, Multiset.map_cons, Multiset.map_zero, livePos, msets_single]
  congr 1 <;> ext x <;> simp [Yset, Bset, oX, oW, oE, oZ, oD, obsCode] <;> tauto

theorem liveNeg_spec (i : Idx) (a : S) :
    (neg (liveForm i a)).map (Finset.image (obsCode sc)) = msets (liveNeg i (sc a)) := by
  simp only [liveForm, neg_fH, Multiset.map_cons, Multiset.map_zero, liveNeg, msets_single]
  congr 1 <;> ext x <;> simp [Bset, oX, oW, oE, oZ, oD, obsCode] <;> tauto

def lhsPos (s : ℕ) (i : Idx) : List (List ℕ) := [[oX i, oD i s 0]]
def lhsNeg (s : ℕ) (i : Idx) : List (List ℕ) := [[oD i s 0]]

theorem lhsPos_spec (i : Idx) (a : S) :
    (pos (fH {Obs.X i} {Obs.D i a 0})).map (Finset.image (obsCode sc)) = msets (lhsPos (sc a) i) := by
  simp only [pos_fH, Multiset.map_cons, Multiset.map_zero, lhsPos, msets_single]
  congr 1 <;> ext x <;> simp [oX, oW, oE, oZ, oD, obsCode] <;> tauto

theorem lhsNeg_spec (i : Idx) (a : S) :
    (neg (fH {Obs.X i} {Obs.D i a 0})).map (Finset.image (obsCode sc)) = msets (lhsNeg (sc a) i) := by
  simp only [neg_fH, Multiset.map_cons, Multiset.map_zero, lhsNeg, msets_single]
  congr 1 <;> ext x <;> simp [oX, oW, oE, oZ, oD, obsCode] <;> tauto

end Obs

/-! ### The form of a coded machine -/

section Machine

variable (c : MCode)

/-- The list of the codes of list II. -/
noncomputable def K2 : List Code2 := (Finset.univ : Finset Code2).toList

/-- The list of the six indices. -/
noncomputable def KI : List Idx := (Finset.univ : Finset Idx).toList

/-- The live symbol codes. -/
def liveSyms : List ℕ := (cSyms c).filter (cLiveB c)

noncomputable def dP : List (List ℕ) :=
  kP ++ (cSyms c).flatMap (fun s => K2.flatMap (c2pos s)) ++
    KI.flatMap (fun i => (crules c).flatMap (rulePos i)) ++
    KI.flatMap (fun i => (liveSyms c).flatMap (livePos i))

noncomputable def dN : List (List ℕ) :=
  kN ++ (cSyms c).flatMap (fun s => K2.flatMap (c2neg s)) ++
    KI.flatMap (fun i => (crules c).flatMap (ruleNeg i)) ++
    KI.flatMap (fun i => (liveSyms c).flatMap (liveNeg i))

noncomputable def lP : List (List ℕ) := KI.flatMap (lhsPos (cInit c))
noncomputable def lN : List (List ℕ) := KI.flatMap (lhsNeg (cInit c))

/-- The positive sets of (4) for the machine `c`, coded. -/
noncomputable def cP : List (List ℕ) := (dP c).flatMap (fun A => List.replicate 12000000 A) ++ lN c

/-- The negative sets of (4) for the machine `c`, coded. -/
noncomputable def cN : List (List ℕ) := (dN c).flatMap (fun A => List.replicate 12000000 A) ++ lP c

theorem sum_syms (F : ℕ → Multiset (Finset ℕ)) :
    ∑ a : SymC c, F (symCode a) = ((cSyms c).map F).sum := by
  rw [← List.sum_toFinset F (nodup_cSyms c)]
  rw [← Finset.sum_image (f := F) (fun x _ y _ h => symCode_injective h)]
  congr 1
  ext n
  simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, mem_cSyms']

theorem sum_rules (F : List ℕ × ℕ × ℕ → Multiset (Finset ℕ)) :
    ∑ ρ ∈ c.decode.rules, F (rcode ρ) = ((crules c).map F).sum := by
  rw [← List.sum_toFinset F (nodup_crules c)]
  rw [← Finset.sum_image (f := F) (fun x _ y _ h => rcode_injective h)]
  congr 1
  ext x
  simp only [Finset.mem_image, List.mem_toFinset, mem_crules]

theorem sum_live (F : ℕ → Multiset (Finset ℕ)) :
    ∑ a ∈ Finset.univ.filter (fun a : SymC c => c.decode.live a = true), F (symCode a) =
      ((liveSyms c).map F).sum := by
  unfold liveSyms
  rw [← List.sum_toFinset F ((nodup_cSyms c).filter _)]
  rw [← Finset.sum_image (f := F) (fun x _ y _ h => symCode_injective h)]
  congr 1
  ext n
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    liveSyms, List.mem_filter, mem_cSyms']
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, rfl⟩, by rw [cLiveB_eq]; exact hs⟩
  · rintro ⟨⟨s, rfl⟩, hs⟩
    exact ⟨s, by rw [cLiveB_eq] at hs; exact hs, rfl⟩

theorem delta_pos :
    (pos (deltaForm c.decode.ruleSystem)).map (Finset.image (obsCode symCode)) = msets (dP c) := by
  have h1 : (pos (∑ k : Code, Code.form (SymC c) k)).map (Finset.image (obsCode symCode)) =
      msets kP := by rw [code_part_pos, msets, kP_spec]
  have h2 : (pos (∑ a : SymC c, ∑ k : Code2, Code2.form (SymC c) a k)).map
      (Finset.image (obsCode symCode)) = msets ((cSyms c).flatMap (fun s => K2.flatMap (c2pos s))) := by
    rw [pos_sum, map_finset_sum, msets_flatMap]
    simp only [pos_sum, map_finset_sum, c2pos_spec]
    have e : ∀ a : SymC c, ∑ k : Code2, msets (c2pos (symCode a) k) =
        msets (K2.flatMap (c2pos (symCode a))) := fun a => sum_univ_eq _
    simp only [e]
    exact sum_syms c (fun s => msets (K2.flatMap (c2pos s)))
  have h3 : (pos (∑ i : Idx, ∑ ρ ∈ c.decode.ruleSystem.rules, ruleForm i ρ)).map
      (Finset.image (obsCode symCode)) = msets (KI.flatMap (fun i => (crules c).flatMap (rulePos i))) := by
    rw [KI, pos_sum, map_finset_sum, ← sum_univ_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [pos_sum, map_finset_sum, msets_flatMap]
    simp only [rulePos_spec]
    exact sum_rules c (fun x => msets (rulePos i x))
  have h4 : (pos (∑ i : Idx, ∑ a ∈ Finset.univ.filter (fun a => c.decode.ruleSystem.live a = true),
      liveForm i a)).map (Finset.image (obsCode symCode)) =
      msets (KI.flatMap (fun i => (liveSyms c).flatMap (livePos i))) := by
    rw [KI, pos_sum, map_finset_sum, ← sum_univ_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [pos_sum, map_finset_sum, msets_flatMap]
    simp only [livePos_spec]
    exact sum_live c (fun s => msets (livePos i s))
  unfold deltaForm dP
  rw [pos_add, pos_add, pos_add, Multiset.map_add, Multiset.map_add, Multiset.map_add,
    msets_append, msets_append, msets_append, h1, h2, h3, h4]

theorem delta_neg :
    (neg (deltaForm c.decode.ruleSystem)).map (Finset.image (obsCode symCode)) = msets (dN c) := by
  have h1 : (neg (∑ k : Code, Code.form (SymC c) k)).map (Finset.image (obsCode symCode)) =
      msets kN := by rw [code_part_neg, msets, kN_spec]
  have h2 : (neg (∑ a : SymC c, ∑ k : Code2, Code2.form (SymC c) a k)).map
      (Finset.image (obsCode symCode)) = msets ((cSyms c).flatMap (fun s => K2.flatMap (c2neg s))) := by
    rw [neg_sum, map_finset_sum, msets_flatMap]
    simp only [neg_sum, map_finset_sum, c2neg_spec]
    have e : ∀ a : SymC c, ∑ k : Code2, msets (c2neg (symCode a) k) =
        msets (K2.flatMap (c2neg (symCode a))) := fun a => sum_univ_eq _
    simp only [e]
    exact sum_syms c (fun s => msets (K2.flatMap (c2neg s)))
  have h3 : (neg (∑ i : Idx, ∑ ρ ∈ c.decode.ruleSystem.rules, ruleForm i ρ)).map
      (Finset.image (obsCode symCode)) = msets (KI.flatMap (fun i => (crules c).flatMap (ruleNeg i))) := by
    rw [KI, neg_sum, map_finset_sum, ← sum_univ_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_sum, map_finset_sum, msets_flatMap]
    simp only [ruleNeg_spec]
    exact sum_rules c (fun x => msets (ruleNeg i x))
  have h4 : (neg (∑ i : Idx, ∑ a ∈ Finset.univ.filter (fun a => c.decode.ruleSystem.live a = true),
      liveForm i a)).map (Finset.image (obsCode symCode)) =
      msets (KI.flatMap (fun i => (liveSyms c).flatMap (liveNeg i))) := by
    rw [KI, neg_sum, map_finset_sum, ← sum_univ_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_sum, map_finset_sum, msets_flatMap]
    simp only [liveNeg_spec]
    exact sum_live c (fun s => msets (liveNeg i s))
  unfold deltaForm dN
  rw [LForm.neg_add, LForm.neg_add, LForm.neg_add, Multiset.map_add, Multiset.map_add,
    Multiset.map_add, msets_append, msets_append, msets_append, h1, h2, h3, h4]

theorem lhs_pos :
    (pos (lhsForm c.decode.ruleSystem)).map (Finset.image (obsCode symCode)) = msets (lP c) := by
  unfold lhsForm lP
  rw [KI, pos_sum, map_finset_sum, ← sum_univ_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [lhsPos_spec]
  show msets (lhsPos (symCode c.decode.initSym) i) = _
  rw [← cInit_eq]

theorem lhs_neg :
    (neg (lhsForm c.decode.ruleSystem)).map (Finset.image (obsCode symCode)) = msets (lN c) := by
  unfold lhsForm lN
  rw [KI, neg_sum, map_finset_sum, ← sum_univ_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [lhsNeg_spec]
  show msets (lhsNeg (symCode c.decode.initSym) i) = _
  rw [← cInit_eq]

/-- **The positive sets of (4), coded.** -/
theorem cP_spec :
    msets (cP c) = (pos (form4 c.decode.ruleSystem)).map (Finset.image (obsCode symCode)) := by
  rw [form4, pos_add, pos_scale (by norm_num), pos_negate, Multiset.map_add, Multiset.map_nsmul,
    delta_pos, lhs_neg, cP, msets_append, msets_replicate]
  rfl

/-- **The negative sets of (4), coded.** -/
theorem cN_spec :
    msets (cN c) = (neg (form4 c.decode.ruleSystem)).map (Finset.image (obsCode symCode)) := by
  rw [form4, LForm.neg_add, neg_scale (by norm_num), neg_negate, Multiset.map_add, Multiset.map_nsmul,
    delta_neg, lhs_pos, cN, msets_append, msets_replicate]
  rfl

end Machine

end Conc

end CQC
