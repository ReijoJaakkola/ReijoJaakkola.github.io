import CQC.Final.TCSCode
import CQC.Final.ConcPrim

/-!
# Concrete query pairs as inputs of `bagContainment`

`toBits p` is the input of TCS500's `bagContainment` for the pair of concrete queries `p`: the
relation `R` of arity `k` becomes the symbol `Nat.pair R k` of a signature `sigOf M`, the variables
of each query are renumbered in increasing order, and there are no constants and no head
variables.

`lang_toBits : Lang (toBits p) ↔ bagCont p`, and `primrec_toBits`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CQC

namespace TCS

open TCS500.Full.D hiding code
open CQ

local notation "tcode" => TCS500.Full.D.code

/-! ### Signature -/

/-- The relation symbol of an atom: its name and arity. -/
def rIdx (a : ℕ × List ℕ) : ℕ := Nat.pair a.1 a.2.length

/-- The signature with symbols `0, …, M - 1`, symbol `k` of arity `k.unpair.2`. -/
def sigOf (M : ℕ) : Sig := (List.range M).map fun k => k.unpair.2

theorem sigOf_length (M : ℕ) : (sigOf M).length = M := by simp [sigOf]

theorem sigOf_get (M : ℕ) (i : Fin (sigOf M).length) : (sigOf M).get i = i.val.unpair.2 := by
  rw [List.get_eq_getElem]
  unfold sigOf
  simp

/-- The symbol for the relation `r` with arity `n`. -/
def symN (M r n : ℕ) (h : Nat.pair r n < M) : Fin (sigOf M).length :=
  ⟨Nat.pair r n, by rw [sigOf_length]; exact h⟩

theorem arity_symN (M r n : ℕ) (h : Nat.pair r n < M) : (sigOf M).get (symN M r n h) = n := by
  rw [sigOf_get]
  simp [symN]

/-! ### Variables -/

/-- The variables of a query, in increasing order. -/
def vsOf (Q : NCQ) : List ℕ := Conc.sortDedup (Q.flatMap Prod.snd)

theorem mem_vsOf {Q : NCQ} {v : ℕ} : v ∈ vsOf Q ↔ v ∈ Q.vars := by
  rw [vsOf, Conc.sortDedup_eq, Finset.mem_sort, CQ.vars]

theorem nodup_vsOf (Q : NCQ) : (vsOf Q).Nodup := by
  rw [vsOf, Conc.sortDedup_eq]
  exact Finset.sort_nodup _ _

theorem idxOf_lt {Q : NCQ} {v : ℕ} (h : v ∈ Q.vars) : (vsOf Q).idxOf v < (vsOf Q).length :=
  List.idxOf_lt_length_iff.mpr (mem_vsOf.mpr h)

/-- The variables of `Q` and the positions in `vsOf Q`. -/
def varEquiv (Q : NCQ) : Q.vars ≃ Fin (vsOf Q).length where
  toFun v := ⟨(vsOf Q).idxOf v.1, idxOf_lt v.2⟩
  invFun i := ⟨(vsOf Q).get i, mem_vsOf.mp (List.get_mem _ _)⟩
  left_inv v := Subtype.ext (List.idxOf_get _)
  right_inv i := Fin.ext (List.get_idxOf (nodup_vsOf Q) i)

/-! ### The queries -/

theorem mem_vars_of {Q : NCQ} {a : ℕ × List ℕ} (ha : a ∈ Q) {v : ℕ} (hv : v ∈ a.2) : v ∈ Q.vars :=
  mem_vars.mpr ⟨a, ha, hv⟩

/-- The atom of `a ∈ Q`. -/
def mkAtom (M : ℕ) (Q : NCQ) (a : ℕ × List ℕ) (ha : a ∈ Q) (hM : rIdx a < M) :
    Atom (sigOf M) (Fin (vsOf Q).length ⊕ Fin 0) where
  symbol := symN M a.1 a.2.length hM
  arguments := fun j => Sum.inl ⟨(vsOf Q).idxOf (a.2.get ⟨j.val,
    lt_of_lt_of_eq j.isLt (arity_symN M a.1 a.2.length hM)⟩),
    idxOf_lt (mem_vars_of ha (List.get_mem _ _))⟩

/-- The query `Q` as a `BagCQ` (no constants, no head variables). -/
def mkBag (M : ℕ) (Q : NCQ) (hM : ∀ a ∈ Q, rIdx a < M) : BagCQ (sigOf M) 0 0 where
  vars := (vsOf Q).length
  body := Q.attach.map fun a => mkAtom M Q a.1 a.2 (hM a.1 a.2)
  head := Fin.elim0
  safe := by
    intro i
    have hw : (vsOf Q).get i ∈ Q.vars := mem_vsOf.mp (List.get_mem _ _)
    obtain ⟨a, ha, hv⟩ := mem_vars.mp hw
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hv
    refine ⟨mkAtom M Q a ha (hM a ha), List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩,
      ⟨j.val, lt_of_lt_of_eq j.isLt (arity_symN M a.1 a.2.length (hM a ha)).symm⟩, ?_⟩
    simp only [mkAtom, Sum.inl.injEq]
    apply Fin.ext
    simp only
    rw [show (⟨j.val, _⟩ : Fin a.2.length) = j from rfl, hj]
    exact List.get_idxOf (nodup_vsOf Q) i

/-! ### Bits -/

/-- The bits of an atom. -/
def atomB (Q : NCQ) (a : ℕ × List ℕ) : Bits :=
  tcode (rIdx a) ++ a.2.flatMap fun v => false :: tcode ((vsOf Q).idxOf v)

/-- The bits of a query. -/
def qBits (Q : NCQ) : Bits := tcode (vsOf Q).length ++ (tcode Q.length ++ Q.flatMap (atomB Q))

theorem ofFn_get_eq {β γ : Type} (l : List β) (m : ℕ) (hm : m = l.length) (f : β → γ) :
    (List.ofFn fun j : Fin m => f (l.get ⟨j.val, hm ▸ j.isLt⟩)) = l.map f := by
  subst hm
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem atomBits_mkAtom (M : ℕ) (Q : NCQ) (a : ℕ × List ℕ) (ha : a ∈ Q) (hM : rIdx a < M) :
    atomBits encV (mkAtom M Q a ha hM) = atomB Q a := by
  simp only [atomBits, atomB, mkAtom, symN, allFin, encV]
  congr 1
  rw [List.flatMap_def]
  congr 1
  exact ofFn_get_eq a.2 _ (arity_symN M a.1 a.2.length hM) (fun v => false :: tcode ((vsOf Q).idxOf v))

theorem bits_mkBag (M : ℕ) (Q : NCQ) (hM : ∀ a ∈ Q, rIdx a < M) :
    (mkBag M Q hM).bits = qBits Q := by
  rw [bagBits_eq]
  simp only [mkBag, allFin, List.ofFn_zero, List.flatten_nil, List.append_nil, qBits]
  congr 1
  simp only [seqCode, List.length_map, List.length_attach]
  congr 1
  rw [List.flatMap_map]
  have : (fun a : {x // x ∈ Q} => atomBits encV (mkAtom M Q a.1 a.2 (hM a.1 a.2))) =
      fun a => atomB Q a.1 := by
    funext a
    exact atomBits_mkAtom M Q a.1 a.2 _
  rw [this, List.flatMap_def, List.flatMap_def, List.attach_map_val]

/-! ### Evaluation -/

/-- The database of TCS500 as a database of concrete queries. -/
def Dof (M d : ℕ) (db : (i : Fin (sigOf M).length) → Tuple (sigOf M) i (Fin d) → ℕ) :
    DB ℕ (Fin d) := fun r l =>
  if h : Nat.pair r l.length < M then
    db (symN M r l.length h) fun j => l.get ⟨j.val, lt_of_lt_of_eq j.isLt (arity_symN M r _ h)⟩
  else 0

/-- Values of the variables from an assignment of the positions. -/
def gIdx (Q : NCQ) {Dom : Type} (asg : Fin (vsOf Q).length → Dom) (v : ℕ) : Option Dom :=
  if h : (vsOf Q).idxOf v < (vsOf Q).length then some (asg ⟨_, h⟩) else none

theorem ext_eq_gIdx (Q : NCQ) {Dom : Type} (f : Q.vars → Dom) :
    Q.ext f = gIdx Q (f ∘ (varEquiv Q).symm) := by
  funext v
  unfold CQ.ext gIdx
  by_cases hv : v ∈ Q.vars
  · rw [dif_pos hv, dif_pos (idxOf_lt hv)]
    have : (varEquiv Q).symm ⟨(vsOf Q).idxOf v, idxOf_lt hv⟩ = ⟨v, hv⟩ := by
      rw [Equiv.symm_apply_eq]
      rfl
    simp only [Function.comp_apply, this]
  · have : ¬ (vsOf Q).idxOf v < (vsOf Q).length := by
      rw [List.idxOf_lt_length_iff, mem_vsOf]; exact hv
    rw [dif_neg hv, dif_neg this]

theorem count_eq_sum (Q : NCQ) {Dom : Type} [Fintype Dom] (D : DB ℕ Dom) :
    Q.count D = ∑ asg : Fin (vsOf Q).length → Dom,
      (Q.map fun a => dbAt D a.1 (a.2.map (gIdx Q asg))).prod := by
  unfold CQ.count
  apply Fintype.sum_equiv ((varEquiv Q).arrowCongr (Equiv.refl Dom))
  intro f
  rw [ext_eq_gIdx]
  congr 3

theorem db_congr {σ : Sig} {d : ℕ} (db : (i : Fin σ.length) → Tuple σ i (Fin d) → ℕ)
    {i i' : Fin σ.length} (hi : i = i') {t : Tuple σ i (Fin d)} {t' : Tuple σ i' (Fin d)}
    (ht : ∀ j : Fin (σ.get i), t j = t' (Fin.cast (by rw [hi]) j)) : db i t = db i' t' := by
  subst hi
  congr
  funext j
  exact ht j

theorem eval_atom (M : ℕ) (Q : NCQ) (hM : ∀ a ∈ Q, rIdx a < M) {d : ℕ}
    (h : Fin 0 → Fin d) (db : (i : Fin (sigOf M).length) → Tuple (sigOf M) i (Fin d) → ℕ)
    (asg : Fin (vsOf Q).length → Fin d) (a : ℕ × List ℕ) (ha : a ∈ Q) :
    db (mkAtom M Q a ha (hM a ha)).symbol ((Sum.elim asg h) ∘ (mkAtom M Q a ha (hM a ha)).arguments) =
      dbAt (Dof M d db) a.1 (a.2.map (gIdx Q asg)) := by
  have hv : ∀ v ∈ a.2, (vsOf Q).idxOf v < (vsOf Q).length :=
    fun v hv => idxOf_lt (mem_vars_of ha hv)
  have hL : a.2.map (gIdx Q asg) = (a.2.pmap (fun v hv' => asg ⟨_, hv'⟩) hv).map some := by
    rw [List.map_pmap, List.pmap_eq_map_attach, ← List.attach_map_val (l := a.2) (f := gIdx Q asg)]
    apply List.map_congr_left
    rintro ⟨v, hv'⟩ -
    simp [gIdx, hv v hv']
  rw [hL, dbAt_map_some]
  have hlen : (a.2.pmap (fun v hv' => asg ⟨_, hv'⟩) hv).length = a.2.length := List.length_pmap
  have hM' : Nat.pair a.1 (a.2.pmap (fun v hv' => asg ⟨_, hv'⟩) hv).length < M := by
    rw [hlen]; exact hM a ha
  unfold Dof
  rw [dif_pos hM']
  refine db_congr db ?hi ?ht
  case hi =>
    apply Fin.ext
    show Nat.pair a.1 a.2.length = Nat.pair a.1 _
    rw [hlen]
  case ht =>
    intro j
    simp only [mkAtom, List.get_eq_getElem, Fin.coe_cast]
    rw [List.getElem_pmap]
    rfl

theorem eval_mkBag (M : ℕ) (Q : NCQ) (hM : ∀ a ∈ Q, rIdx a < M) {d : ℕ}
    (h z : Fin 0 → Fin d) (db : (i : Fin (sigOf M).length) → Tuple (sigOf M) i (Fin d) → ℕ) :
    (mkBag M Q hM).eval h z db = Q.count (Dof M d db) := by
  rw [count_eq_sum]
  unfold BagCQ.eval
  apply Finset.sum_congr rfl
  intro asg _
  rw [if_pos (funext fun i => i.elim0)]
  simp only [mkBag, List.map_map]
  rw [← List.attach_map_val (l := Q) (f := fun a => dbAt (Dof M d db) a.1 (a.2.map (gIdx Q asg)))]
  congr 1
  apply List.map_congr_left
  rintro ⟨a, ha⟩ -
  exact eval_atom M Q hM h db asg a ha

/-! ### Comparing counts -/

theorem allSome_map {α β : Type} (e : α → β) : ∀ l : List (Option α),
    allSome (l.map (Option.map e)) = (allSome l).map (List.map e)
  | [] => rfl
  | none :: l => rfl
  | some a :: l => by
    simp only [List.map_cons, Option.map_some, allSome, allSome_map e l, Option.map_map]
    rfl

theorem length_of_allSome {α : Type} : ∀ {l : List (Option α)} {t : List α},
    allSome l = some t → t.length = l.length
  | [], t, h => by simp [allSome] at h; subst h; rfl
  | none :: l, t, h => by simp [allSome] at h
  | some a :: l, t, h => by
    simp only [allSome, Option.map_eq_some_iff] at h
    obtain ⟨t', h', rfl⟩ := h
    simp [length_of_allSome h']

/-- The number of answers only depends on the relations and arities of the atoms. -/
theorem count_congr (Q : NCQ) {Dom : Type} [Fintype Dom] (D₁ D₂ : DB ℕ Dom)
    (h : ∀ a ∈ Q, ∀ l : List Dom, l.length = a.2.length → D₁ a.1 l = D₂ a.1 l) :
    Q.count D₁ = Q.count D₂ := by
  unfold CQ.count
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  apply List.map_congr_left
  intro a ha
  unfold dbAt
  rcases hs : allSome (a.2.map (Q.ext f)) with _ | t
  · rfl
  · have := length_of_allSome hs
    rw [List.length_map] at this
    exact h a ha t this

/-- The number of answers is invariant under renaming the domain. -/
theorem count_equiv (Q : NCQ) {Dom Dom' : Type} [Fintype Dom] [Fintype Dom'] (e : Dom ≃ Dom')
    (D : DB ℕ Dom) : Q.count D = Q.count (fun r l => D r (l.map e.symm)) := by
  unfold CQ.count
  apply Fintype.sum_equiv ((Equiv.refl _).arrowCongr e)
  intro f
  congr 1
  apply List.map_congr_left
  intro a _
  have he : Q.ext (((Equiv.refl _).arrowCongr e) f) = fun v => (Q.ext f v).map e := by
    funext v
    unfold CQ.ext
    split_ifs <;> simp [Equiv.arrowCongr_apply]
  rw [he]
  unfold dbAt
  have : a.2.map (fun v => (Q.ext f v).map e) = (a.2.map (Q.ext f)).map (Option.map e) := by
    rw [List.map_map]; rfl
  rw [this, allSome_map]
  rcases allSome (a.2.map (Q.ext f)) with _ | t
  · rfl
  · simp [List.map_map]

theorem dof_finite (M d : ℕ) (db : (i : Fin (sigOf M).length) → Tuple (sigOf M) i (Fin d) → ℕ) :
    (Dof M d db).Finite := by
  classical
  refine ⟨(Finset.range M).biUnion fun r => (Finset.range M).biUnion fun n =>
    (Finset.univ : Finset (Fin n → Fin d)).image fun t => (r, List.ofFn t), ?_⟩
  intro r l hrl
  have hM : Nat.pair r l.length < M := by
    by_contra hM
    apply hrl
    unfold Dof
    rw [dif_neg hM]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨r, lt_of_le_of_lt (Nat.left_le_pair _ _) hM, l.length,
    lt_of_le_of_lt (Nat.right_le_pair _ _) hM, l.get, ?_⟩
  simp

/-! ### The input of `bagContainment` -/

/-- An upper bound for the symbols of a pair of queries. -/
def bigM (p : NCQ × NCQ) : ℕ := (p.1 ++ p.2).foldr (fun a m => max (rIdx a) m) 0 + 1

theorem le_foldr_rIdx {l : NCQ} {a : ℕ × List ℕ} (ha : a ∈ l) :
    rIdx a ≤ l.foldr (fun a m => max (rIdx a) m) 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem rIdx_lt {p : NCQ × NCQ} {a : ℕ × List ℕ} (ha : a ∈ p.1 ++ p.2) : rIdx a < bigM p :=
  Nat.lt_succ_of_le (le_foldr_rIdx ha)

/-- **The input of `bagContainment` for a pair of concrete queries.** -/
def toBits (p : NCQ × NCQ) : Bits :=
  seqCode tcode (sigOf (bigM p)) ++ tcode 0 ++ tcode 0 ++ qBits p.1 ++ qBits p.2

theorem contained_iff (p : NCQ × NCQ) (h1 : ∀ a ∈ p.1, rIdx a < bigM p)
    (h2 : ∀ a ∈ p.2, rIdx a < bigM p) :
    Contained (mkBag (bigM p) p.1 h1) (mkBag (bigM p) p.2 h2) ↔ bagCont p := by
  constructor
  · intro h Dom _ D _
    classical
    let e := Fintype.equivFin Dom
    let db : (i : Fin (sigOf (bigM p)).length) → Tuple (sigOf (bigM p)) i (Fin (Fintype.card Dom)) → ℕ :=
      fun i t => D i.val.unpair.1 ((List.ofFn t).map e.symm)
    have key : ∀ Q : NCQ, (∀ a ∈ Q, rIdx a < bigM p) →
        Q.count D = Q.count (Dof (bigM p) _ db) := by
      intro Q hQ
      rw [count_equiv Q e D]
      apply count_congr
      intro a ha l hl
      unfold Dof
      have hR : Nat.pair a.1 l.length < bigM p := by rw [hl]; exact hQ a ha
      rw [dif_pos hR]
      simp only [db, symN, Nat.unpair_pair]
      congr 2
      exact (ofFn_get_eq l _ (arity_symN _ _ _ hR) id |>.trans (List.map_id l)).symm
    rw [key p.1 h1, key p.2 h2, ← eval_mkBag _ _ h1 Fin.elim0 Fin.elim0,
      ← eval_mkBag _ _ h2 Fin.elim0 Fin.elim0]
    exact h _ Fin.elim0 (fun i => i.elim0) Fin.elim0 db
  · intro h d hh _ z db
    rw [eval_mkBag, eval_mkBag]
    exact h (Fin d) (Dof _ d db) (dof_finite _ d db)

/-- **The input `toBits p` is in the language of `bagContainment` iff `Q₁ ⊆ Q₂`.** -/
theorem lang_toBits (p : NCQ × NCQ) : Lang (toBits p) ↔ bagCont p := by
  have h1 : ∀ a ∈ p.1, rIdx a < bigM p := fun a ha => rIdx_lt (List.mem_append_left _ ha)
  have h2 : ∀ a ∈ p.2, rIdx a < bigM p := fun a ha => rIdx_lt (List.mem_append_right _ ha)
  have hx : toBits p = seqCode tcode (sigOf (bigM p)) ++ tcode 0 ++ tcode 0 ++
      (mkBag (bigM p) p.1 h1).bits ++ (mkBag (bigM p) p.2 h2).bits := by
    rw [bits_mkBag, bits_mkBag]
    rfl
  rw [← contained_iff p h1 h2]
  constructor
  · rintro ⟨σ, c, r, a, b, hab, hc⟩
    rw [hx] at hab
    exact (contained_of_bits_eq _ _ a b hab).mpr hc
  · intro h
    exact ⟨_, 0, 0, _, _, hx, h⟩

/-! ### Primitive recursiveness -/

theorem primrec_rIdx : Primrec rIdx :=
  Primrec₂.natPair.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)

theorem primrec_vsOf : Primrec vsOf :=
  Conc.primrec_sortDedup.comp (Primrec.list_flatMap Primrec.id (Primrec.snd.comp Primrec.snd).to₂)

theorem primrec_atomB : Primrec₂ atomB := by
  show Primrec fun p : NCQ × (ℕ × List ℕ) => atomB p.1 p.2
  unfold atomB
  refine Primrec.list_append.comp (primrec_code.comp (primrec_rIdx.comp Primrec.snd)) ?_
  refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
  exact (Primrec.list_cons.comp (Primrec.const false) (primrec_code.comp
    (Primrec.list_idxOf.comp Primrec.snd (primrec_vsOf.comp (Primrec.fst.comp Primrec.fst))))).to₂

theorem primrec_qBits : Primrec qBits := by
  unfold qBits
  exact Primrec.list_append.comp (primrec_code.comp (Primrec.list_length.comp primrec_vsOf))
    (Primrec.list_append.comp (primrec_code.comp Primrec.list_length)
      (Primrec.list_flatMap Primrec.id primrec_atomB))

theorem primrec_bigM : Primrec bigM := by
  unfold bigM
  exact Primrec.succ.comp (Primrec.list_foldr (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (Primrec.const 0) (Primrec.nat_max.comp (primrec_rIdx.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂)

theorem primrec_sigOf : Primrec sigOf := by
  unfold sigOf
  exact Primrec.list_map Primrec.list_range
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to₂

/-- **The encoding is primitive recursive.** -/
theorem primrec_toBits : Primrec toBits := by
  unfold toBits
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (primrec_seqCode_code.comp (primrec_sigOf.comp primrec_bigM))
      (Primrec.const _)) (Primrec.const _)) (primrec_qBits.comp Primrec.fst))
    (primrec_qBits.comp Primrec.snd)

end TCS

end CQC
