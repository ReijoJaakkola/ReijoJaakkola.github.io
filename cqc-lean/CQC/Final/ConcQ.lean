import CQC.Theorem1
import CQC.Final.PrimHelp
import Mathlib.Data.List.GetD

/-!
# The queries `Q₁`, `Q₂` with natural-number data

`cQ1 n S T`, `cQ2 n S T` build the queries of Proposition 5 from the number of coordinates `n`
and the lists `S_ℓ`, `T_j` given as lists of coordinates (natural numbers), with the variables
coded as by `enc1`, `enc2`. `cQ1_eq`, `cQ2_eq`: for coordinate sets listed in increasing order
these are exactly the renamed queries of `Prop5`.
-/

open Finset

namespace CQC

namespace Conc

open Prop5

/-- The coordinates of a set, in increasing order. -/
def toL {n : ℕ} (A : Finset (Fin n)) : List ℕ := (A.sort (· ≤ ·)).map Fin.val

theorem toL_empty {n : ℕ} : toL (∅ : Finset (Fin n)) = [] := by simp [toL]

theorem mem_toL {n : ℕ} (A : Finset (Fin n)) (k : Fin n) : k.val ∈ toL A ↔ k ∈ A := by
  simp only [toL, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨a, ha, he⟩
    rwa [← Fin.ext he]
  · intro h
    exact ⟨k, h, rfl⟩

theorem length_toL {n : ℕ} (A : Finset (Fin n)) : (toL A).length = A.card := by
  simp [toL]

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- A copy of the block `A` on the variables `x`. -/
def cblock (n : ℕ) (S : List (List ℕ)) (x : ℕ → ℕ) : NCQ :=
  (0, (List.range n).map x) :: (List.range S.length).map fun ℓ => (ℓ + 1, (S.getD ℓ []).map x)

/-- `Q₁` with natural-number data. -/
def cQ1 (n : ℕ) (S T : List (List ℕ)) : NCQ :=
  (List.range (T.length + 1)).flatMap fun c => cblock n S fun k => Nat.pair c k

/-- `pv` with natural-number data. -/
def cpv (T : List (List ℕ)) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if k ∈ T.getD j [] then cpv T k j else j + 1

/-- `Q₂` with natural-number data. -/
def cQ2 (n : ℕ) (S T : List (List ℕ)) : NCQ :=
  (List.range (T.length + 1)).flatMap (fun j => cblock n S fun k => 2 * Nat.pair (cpv T k j) k) ++
    (List.range S.length).map fun ℓ =>
      (ℓ + 1, (List.range (S.getD ℓ []).length).map fun i => 2 * Nat.pair ℓ i + 1)

theorem rename_block {n : ℕ} {W W' : Type} (S : List (Finset (Fin n))) (x : Fin n → W)
    (e : W → W') : (block S x).rename e = block S (e ∘ x) := by
  simp [block, CQ.rename, proj, List.map_map, Function.comp_def]

theorem cblock_eq {n : ℕ} (S : List (Finset (Fin n))) (x : ℕ → ℕ) :
    cblock n (S.map toL) x = block S (fun k => x k.val) := by
  unfold cblock block
  simp only [List.length_map, List.cons.injEq, Prod.mk.injEq, true_and]
  constructor
  · rw [← map_val_finRange, List.map_map]
    rfl
  · rw [← map_val_finRange, List.map_map]
    apply List.map_congr_left
    intro ℓ _
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    have : (S.map toL).getD ℓ.val [] = toL (S.get ℓ) := by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    rw [this, toL, proj, List.map_map]
    rfl

theorem cQ1_eq {n : ℕ} (S T : List (Finset (Fin n))) :
    cQ1 n (S.map toL) (T.map toL) = (Q1 S T).rename enc1 := by
  unfold cQ1 Q1
  rw [List.length_map, ← map_val_finRange, List.flatMap_map]
  unfold CQ.rename
  rw [List.map_flatMap]
  congr 1
  funext c
  rw [cblock_eq]
  have := rename_block S (fun k => (c, k)) enc1
  unfold CQ.rename at this
  rw [this]
  rfl

theorem cpv_eq {n : ℕ} (T : List (Finset (Fin n))) (k : Fin n) :
    ∀ j, cpv (T.map toL) k.val j = pv T j k
  | 0 => rfl
  | j + 1 => by
    have hmem : k.val ∈ (T.map toL).getD j [] ↔ k ∈ T.getD j ∅ := by
      rw [← toL_empty, List.getD_map, mem_toL]
    simp only [cpv, pv, hmem, cpv_eq T k j]

theorem cQ2_eq {n : ℕ} (S T : List (Finset (Fin n))) :
    cQ2 n (S.map toL) (T.map toL) = (Q2 S T).rename (enc2 S T) := by
  unfold cQ2 Q2
  simp only [CQ.rename, List.map_append, List.map_map]
  congr 1
  · rw [List.length_map, ← map_val_finRange, List.flatMap_map]
    unfold pathQ
    rw [List.map_flatMap]
    congr 1
    funext j
    rw [cblock_eq]
    have := rename_block S (pvar T j) (fun v => enc2 S T (Sum.inl v))
    unfold CQ.rename at this
    have e : ((fun a : ℕ × List (W2 S T) => (a.1, List.map (enc2 S T) a.2)) ∘
        fun a : ℕ × List (Fin (T.length + 1) × Fin n) => (a.1, List.map Sum.inl a.2)) =
        fun a => (a.1, a.2.map fun v => enc2 S T (Sum.inl v)) := by
      funext a
      simp [List.map_map, Function.comp_def]
    rw [e, this]
    congr 1
    funext k
    simp only [Function.comp_apply, enc2, pvar, cpv_eq]
  · rw [List.length_map, ← map_val_finRange, List.map_map]
    unfold extrasQ
    rw [List.map_map]
    apply List.map_congr_left
    intro ℓ _
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    have : (S.map toL).getD ℓ.val [] = toL (S.get ℓ) := by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    rw [this, length_toL, ← map_val_finRange, List.map_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro i _
    rfl

/-! ### Primitive recursiveness -/

section Prim

variable {α : Type} [Primcodable α]

theorem primrec_cblock {n : α → ℕ} {S : α → List (List ℕ)} {x : α → ℕ → ℕ} (hn : Primrec n)
    (hS : Primrec S) (hx : Primrec₂ x) : Primrec fun a => cblock (n a) (S a) (x a) := by
  unfold cblock
  refine Primrec.list_cons.comp (Primrec.pair (Primrec.const 0)
    (Primrec.list_map (Primrec.list_range.comp hn) hx)) ?_
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hS)) ?_
  exact Primrec.pair (Primrec.succ.comp Primrec.snd)
    (Primrec.list_map ((Primrec.list_getD []).comp (hS.comp Primrec.fst) Primrec.snd)
      (hx.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

theorem primrec_cQ1 : Primrec (fun p : ℕ × List (List ℕ) × List (List ℕ) => cQ1 p.1 p.2.1 p.2.2) := by
  unfold cQ1
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))) ?_
  exact primrec_cblock (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp
    Primrec.fst)) (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem cpv_eq_rec (T : List (List ℕ)) (k j : ℕ) :
    cpv T k j = Nat.rec (motive := fun _ => ℕ) 0
      (fun j IH => if k ∈ T.getD j [] then IH else j + 1) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [cpv, ih]

theorem primrec_cpv : Primrec (fun p : (List (List ℕ) × ℕ) × ℕ => cpv p.1.1 p.1.2 p.2) := by
  refine Primrec.of_eq (Primrec.nat_rec (f := fun _ : List (List ℕ) × ℕ => 0)
    (g := fun a (q : ℕ × ℕ) => if a.2 ∈ a.1.getD q.1 [] then q.2 else q.1 + 1)
    (Primrec.const 0) ?_) fun p => (cpv_eq_rec p.1.1 p.1.2 p.2).symm
  refine Primrec.ite ?_ (Primrec.snd.comp Primrec.snd) (Primrec.succ.comp (Primrec.fst.comp
    Primrec.snd))
  exact PrimHelp.primrecRel_mem.comp (Primrec.snd.comp Primrec.fst)
    ((Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))

theorem primrec_cQ2 : Primrec (fun p : ℕ × List (List ℕ) × List (List ℕ) => cQ2 p.1 p.2.1 p.2.2) := by
  unfold cQ2
  refine Primrec.list_append.comp ?_ ?_
  · refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))) ?_
    refine primrec_cblock (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp
      Primrec.fst)) ?_
    refine Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp ?_ Primrec.snd)
    exact primrec_cpv.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp Primrec.fst))) Primrec.snd) (Primrec.snd.comp Primrec.fst))
  · refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp
      (Primrec.fst.comp Primrec.snd))) ?_
    refine Primrec.pair (Primrec.succ.comp Primrec.snd) ?_
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp
      ((Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd))) ?_
    exact Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

end Prim

end Conc

end CQC
