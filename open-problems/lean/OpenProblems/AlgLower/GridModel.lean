import OpenProblems.AlgLower.GridSound

/-!
# Lemma `alg:lem:grid`: the intended model

Let `A` be a finite unary set of size `k > 0` in a structure `J` on a type `β` with at least
`gridN k` elements. Then `J` can be expanded by the grid symbols so that `gridSys` holds
(`grid_complete`); all other symbols keep their meaning.

The construction takes the elements of the auxiliary sorts from a pool `ι : Fin (gridN k) → β` of
distinct elements: every sort is an initial segment of the pool (sorts may overlap, and the pool
may meet `A`). The `i`-th pool element of `V` has rank `i`, the steps add `1` or `k` modulo
`M = k²`, and the private relations of the gadgets are chosen by `GI.priv` from the cardinal
equations, which hold by counting.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

/-! ### A pool of distinct elements -/

section Pool

variable {β : Type} {N : ℕ} (ι : Fin N → β)

/-- `x` is one of the first `n` elements of the pool. -/
def inP (n : ℕ) (x : β) : Prop := ∃ i : Fin N, (i : ℕ) < n ∧ ι i = x

open Classical in
/-- The position of `x` in the pool (`N` outside the pool). -/
noncomputable def ix (x : β) : ℕ := if h : ∃ i : Fin N, ι i = x then ((Classical.choose h : Fin N) : ℕ) else N

variable {ι}

theorem ix_pool (hι : Function.Injective ι) (i : Fin N) : ix ι (ι i) = i := by
  have h : ∃ j : Fin N, ι j = ι i := ⟨i, rfl⟩
  unfold ix
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg Fin.val (hι (Classical.choose_spec h))

theorem ix_lt (hι : Function.Injective ι) {n : ℕ} {x : β} (hx : inP ι n x) : ix ι x < n := by
  obtain ⟨i, hi, rfl⟩ := hx; rw [ix_pool hι]; exact hi

theorem inP_mono {n n' : ℕ} (h : n ≤ n') {x : β} (hx : inP ι n x) : inP ι n' x := by
  obtain ⟨i, hi, rfl⟩ := hx; exact ⟨i, by omega, rfl⟩

theorem inP_iff_lt (hι : Function.Injective ι) {n n' : ℕ} {x : β} (hx : inP ι n x) :
    inP ι n' x ↔ ix ι x < n' := by
  obtain ⟨i, -, rfl⟩ := hx
  rw [ix_pool hι]
  exact ⟨fun ⟨j, hj, he⟩ => by rw [← hι he]; exact hj, fun h => ⟨i, h, rfl⟩⟩

theorem ix_inj (hι : Function.Injective ι) {n n' : ℕ} {x y : β} (hx : inP ι n x)
    (hy : inP ι n' y) (h : ix ι x = ix ι y) : x = y := by
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨j, -, rfl⟩ := hy
  rw [ix_pool hι, ix_pool hι] at h
  rw [Fin.ext h]

theorem inP_pt {n i : ℕ} (hi : i < n) (hn : n ≤ N) : inP ι n (ι ⟨i, by omega⟩) :=
  ⟨⟨i, by omega⟩, hi, rfl⟩

/-- The first `n` pool elements, enumerated by their positions. -/
noncomputable def segEquiv (hι : Function.Injective ι) {n : ℕ} (hn : n ≤ N) :
    {x // inP ι n x} ≃ Fin n where
  toFun x := ⟨ix ι x.1, ix_lt hι x.2⟩
  invFun i := ⟨ι ⟨i, by omega⟩, inP_pt i.2 hn⟩
  left_inv x := by
    obtain ⟨x, i, hi, rfl⟩ := x
    apply Subtype.ext
    show ι _ = ι i
    congr 1
    exact Fin.ext (ix_pool hι i)
  right_inv i := Fin.ext (ix_pool hι _)

theorem card_seg (hι : Function.Injective ι) {n : ℕ} (hn : n ≤ N) :
    Finite {x // inP ι n x} ∧ Nat.card {x // inP ι n x} = n :=
  ⟨Finite.of_equiv _ (segEquiv hι hn).symm, by
    rw [Nat.card_congr (segEquiv hι hn), Nat.card_eq_fintype_card, Fintype.card_fin]⟩

/-- The first `n` pool elements with a property of their positions. -/
theorem card_seg_and (hι : Function.Injective ι) {n : ℕ} (hn : n ≤ N) (P : ℕ → Prop) :
    Finite {x // inP ι n x ∧ P (ix ι x)} ∧
      Nat.card {x // inP ι n x ∧ P (ix ι x)} = Nat.card {i : Fin n // P i} := by
  let e : {x // inP ι n x ∧ P (ix ι x)} ≃ {i : Fin n // P i} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => inP ι n x) (fun x => P (ix ι x))).symm.trans
      (Equiv.subtypeEquiv (segEquiv hι hn) (fun x => Iff.rfl))
  exact ⟨Finite.of_equiv _ e.symm, Nat.card_congr e⟩

end Pool

section FinCount

theorem card_fin_gt {M c : ℕ} (hc : c < M) : Nat.card {i : Fin M // c < (i : ℕ)} = M - 1 - c := by
  classical
  rw [natCard_eq_filter]
  exact card_val_gt (Equiv.refl (Fin M)) hc

theorem card_fin_rot {M c D : ℕ} (hM : 0 < M) (hc : c < M) :
    Nat.card {i : Fin M // c < ((i : ℕ) + D) % M} = M - 1 - c := by
  obtain ⟨ρ, hρ⟩ := exists_rot (Equiv.refl (Fin M)) hM D
  have e : {i : Fin M // c < ((i : ℕ) + D) % M} ≃ {j : Fin M // c < (j : ℕ)} :=
    Equiv.subtypeEquiv ρ (fun i => by simp only [hρ i, Equiv.refl_apply])
  rw [Nat.card_congr e]
  exact card_fin_gt hc

theorem eqn_sum {β : Type} {W U V : β → Prop} [Finite {x // W x}] [Finite {x // U x}]
    [Finite {x // V x}] (h : Nat.card {x // W x} = Nat.card {x // U x} + Nat.card {x // V x}) :
    Nonempty ({x // W x} ≃ {x // U x} ⊕ {x // V x}) :=
  Finite.card_eq.1 (by rw [Nat.card_sum]; exact h)

theorem eqn_prod {β : Type} {W U V : β → Prop} [Finite {x // W x}] [Finite {x // U x}]
    [Finite {x // V x}] (h : Nat.card {x // W x} = Nat.card {x // U x} * Nat.card {x // V x}) :
    Nonempty ({x // W x} ≃ {x // U x} × {x // V x}) :=
  Finite.card_eq.1 (by rw [Nat.card_prod]; exact h)

theorem eqn_bij {β : Type} {U V : β → Prop} [Finite {x // U x}] [Finite {x // V x}]
    (h : Nat.card {x // U x} = Nat.card {x // V x}) : Nonempty ({x // U x} ≃ {x // V x}) :=
  Finite.card_eq.1 h

end FinCount

/-! ### The intended structure -/

/-- The number of pool elements used for the grid of side `k`. -/
def gridN (k : ℕ) : ℕ := 2 * (k * k) ^ 3 + 2 * (k * k)

/-- The intended size of `W`: `∑_{i < M} i²`. -/
def wS (k : ℕ) : ℕ := ∑ i ∈ Finset.range (k * k), i ^ 2

/-- A unary relation as a predicate on lists. -/
def un {β : Type} (p : β → Prop) : List β → Prop
  | [x] => p x
  | _ => False

/-- A binary relation as a predicate on lists. -/
def bin {β : Type} (r : β → β → Prop) : List β → Prop
  | [x, y] => r x y
  | _ => False

/-- The gadget instance of a private tag of the grid. -/
def gadgetOf : ℕ → GI
  | 10 => giVAA
  | 11 => giV1
  | 12 => giV2
  | 13 => giP1
  | 14 => giP2
  | 15 => giSq
  | 16 => giW2
  | 17 => giW3
  | 18 => giW6
  | 19 => giEq2
  | 20 => giCol false
  | 21 => giWrapA false
  | 22 => giWrapB false
  | 23 => giNoWrap false
  | 25 => giCol true
  | 26 => giWrapA true
  | 27 => giWrapB true
  | 28 => giNoWrap true
  | 30 => giY
  | 31 => giIn
  | 32 => giR1
  | 33 => giR
  | 34 => giQ1
  | 35 => giQ
  | _ => giVAA

section Model

variable {β : Type} (J : LInterp voc β) (k : ℕ) (ι : Fin (gridN k) → β)

/-- The intended linear order of `V`: by position in the pool. -/
def tourR (x y : β) : Prop := inP ι (k * k) x ∧ inP ι (k * k) y ∧ ix ι x < ix ι y

/-- The intended `W`: pairs of in-neighbours, over all `x ∈ V`. -/
def WSig : Type :=
  Σ x : {x // inP ι (k * k) x}, {y // tourR k ι y x.1} × {y // tourR k ι y x.1}

open Classical in
/-- The map `g : W → V`, read off a chosen bijection of `W` with `WSig`. -/
noncomputable def gR (w x : β) : Prop :=
  if h : Nonempty ({w // inP ι (wS k) w} ≃ WSig k ι) then
    ∃ hw : inP ι (wS k) w, ((Classical.choice h) ⟨w, hw⟩).1.1 = x
  else False

/-- The intended step `T δ`. -/
def tR (δ : Bool) (x y : β) : Prop :=
  inP ι (k * k) x ∧ inP ι (k * k) y ∧ ix ι y = (ix ι x + stepD k δ) % (k * k)

/-- A binary relation whose row at `x ∈ V` is the initial segment of length `n (rank x)`. -/
def segR (n : ℕ → ℕ) (x y : β) : Prop := inP ι (k * k) x ∧ inP ι (n (ix ι x)) y

/-- The wrap flag `G δ`. -/
def wrapP (δ : Bool) (x : β) : Prop := inP ι (k * k) x ∧ k * k ≤ ix ι x + stepD k δ

/-- The intended grid symbols, other than the private ones, on top of `J`. -/
noncomputable def gridB : LInterp voc β := fun s =>
  match s with
  | .V => un (inP ι (k * k))
  | .Tour => bin (tourR k ι)
  | .W => un (inP ι (wS k))
  | .g => bin (gR k ι)
  | .Sg => un (inP ι 1)
  | .V1 => un (inP ι (k * k - 1))
  | .V2 => un (inP ι (2 * (k * k) - 1))
  | .P1 => un (inP ι (k * k * (k * k - 1)))
  | .P2 => un (inP ι (k * k * (k * k - 1) * (2 * (k * k) - 1)))
  | .W2 => un (inP ι (2 * wS k))
  | .W3 => un (inP ι (3 * wS k))
  | .W6 => un (inP ι (6 * wS k))
  | .F δ => bin (segR k ι (fun i => (i + stepD k δ) % (k * k)))
  | .G δ => un (wrapP k ι δ)
  | .X δ => bin (fun x y => wrapP k ι δ x ∧ inP ι (ix ι x + stepD k δ) y)
  | .T δ => bin (tR k ι δ)
  | .Q => bin (segR k ι (fun i => i / k))
  | .R => bin (segR k ι (fun i => i % k))
  | .Y => bin (segR k ι (fun i => i / k * k))
  | .R1 => bin (segR k ι (fun i => i % k + 1))
  | .Z => bin (segR k ι (fun i => k - 1 - i % k))
  | .Q1 => bin (segR k ι (fun i => i / k + 1))
  | .Z2 => bin (segR k ι (fun i => k - 1 - i / k))
  | .Hor => bin (fun x y => tR k ι false x y ∧ ∃ z, segR k ι (fun i => k - 1 - i % k) x z)
  | .Ver => bin (fun x y => tR k ι true x y ∧ ∃ z, segR k ι (fun i => k - 1 - i / k) x z)
  | s => J s

/-- The intended model: `gridB` with the private relations of the gadgets. -/
noncomputable def gridM : LInterp voc β := fun s =>
  match s with
  | .pr t j a => if 10 ≤ t ∧ t < 40 then GI.priv (gridB J k ι) (gadgetOf t) j
      else J (.pr t j a)
  | s => gridB J k ι s

/-- The intended model changes only grid symbols. -/
theorem gridM_agree (s : Sym) (hs : ¬ IsGridSym s) : gridM J k ι s = J s := by
  cases s with
  | pr t j a => exact ite_eq_right hs
  | _ => first | rfl | exact absurd trivial hs

theorem gridM_pr {t : ℕ} (ht : 10 ≤ t ∧ t < 40) (j a : ℕ) :
    gridM J k ι (.pr t j a) = GI.priv (gridB J k ι) (gadgetOf t) j := ite_eq_left ht

/-- The symbols other than the private ones. -/
def NoPr (s : Sym) : Prop := ∀ t j a, s ≠ .pr t j a

theorem gridM_base (s : Sym) (hs : NoPr s) : gridM J k ι s = gridB J k ι s := by
  cases s with
  | pr t j a => exact absurd rfl (hs t j a)
  | _ => rfl

theorem row_gridM {b : Base voc} (hb : b.SymIn NoPr) (ā : List β) :
    row (gridM J k ι) b ā = row (gridB J k ι) b ā := by
  funext x
  exact propext (Base.holds_congr (fun s hs => gridM_base J k ι s hs) hb _)

theorem rowsEq_gridM {G : GI} (hG : G.RowsIn NoPr) (ā : List β) :
    G.RowsEq (gridB J k ι) (gridM J k ι) ā := by
  cases G with
  | sum p W U V =>
    exact ⟨row_gridM J k ι hG.1 ā, row_gridM J k ι hG.2.1 ā, row_gridM J k ι hG.2.2 ā⟩
  | prod p W U V =>
    exact ⟨row_gridM J k ι hG.1 ā, row_gridM J k ι hG.2.1 ā, row_gridM J k ι hG.2.2 ā⟩
  | bij p U V => exact ⟨row_gridM J k ι hG.1 ā, row_gridM J k ι hG.2 ā⟩

/-- A gadget instance of the grid holds in the intended model where its equation holds. -/
theorem gi_holds {t : ℕ} {G : GI} (hok : G.OK) (ht : 10 ≤ t ∧ t < 40) (hG : gadgetOf t = G)
    (hR : G.RowsIn NoPr) {ā : List β} (hp : ā.length = G.depth) (h : G.Eqn (gridB J k ι) ā) :
    ∀ φ ∈ G.fms t, φ.Holds (gridM J k ι) ā :=
  GI.complete hok hp (rowsEq_gridM J k ι hR ā)
    (fun j a => by rw [gridM_pr J k ι ht, hG]) h

end Model

theorem noPr_dlt (δ : Bool) : (dlt δ).SymIn NoPr := by
  cases δ
  · exact fun _ _ _ h => nomatch h
  · exact fun _ _ _ h => nomatch h

theorem six_wS {k : ℕ} (hk : 0 < k) :
    6 * wS k = k * k * (k * k - 1) * (2 * (k * k) - 1) := by
  obtain ⟨a, ha⟩ : ∃ a, k * k = a + 1 := ⟨k * k - 1, by
    have : 0 < k * k := Nat.mul_pos hk hk
    omega⟩
  unfold wS
  rw [ha, six_sum_sq a, show a + 1 - 1 = a by omega, show 2 * (a + 1) - 1 = 2 * a + 1 by omega]

theorem gridN_big (k : ℕ) : k * k * (k * k - 1) * (2 * (k * k) - 1) ≤ gridN k := by
  unfold gridN
  have h1 : k * k * (k * k - 1) ≤ k * k * (k * k) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : k * k * (k * k - 1) * (2 * (k * k) - 1) ≤ k * k * (k * k) * (2 * (k * k)) :=
    Nat.mul_le_mul h1 (Nat.sub_le _ _)
  have h3 : k * k * (k * k) * (2 * (k * k)) = 2 * (k * k) ^ 3 := by ring
  omega

theorem gridN_two (k : ℕ) : 2 * (k * k) ≤ gridN k := by
  unfold gridN; omega

section Holds

variable {β : Type} {J : LInterp voc β} {k : ℕ} {ι : Fin (gridN k) → β}

/-- The hypotheses of the construction: a pool of `gridN k` distinct elements, and `A` of
size `k > 0`. -/
structure GridHyp (J : LInterp voc β) (k : ℕ) (ι : Fin (gridN k) → β) : Prop where
  inj : Function.Injective ι
  pos : 0 < k
  finA : Finite {a // J .A [a]}
  cardA : Nat.card {a // J .A [a]} = k

theorem card_in (H : GridHyp J k ι) {x : β} (hx : inP ι (k * k) x) :
    Finite {y // tourR k ι y x} ∧ Nat.card {y // tourR k ι y x} = ix ι x := by
  have hlt := ix_lt H.inj hx
  have e : {y // tourR k ι y x} ≃ {y // inP ι (ix ι x) y} := Equiv.subtypeEquivRight (fun y => by
    constructor
    · rintro ⟨hy, -, h⟩; exact (inP_iff_lt H.inj hy).2 h
    · intro hy; exact ⟨inP_mono hlt.le hy, hx, ix_lt H.inj hy⟩)
  have := gridN_two k
  obtain ⟨h1, h2⟩ := card_seg H.inj (n := ix ι x) (by omega)
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, h2]⟩

theorem card_out (H : GridHyp J k ι) {y : β} (hy : inP ι (k * k) y) :
    Finite {x // tourR k ι y x} ∧ Nat.card {x // tourR k ι y x} = k * k - 1 - ix ι y := by
  have e : {x // tourR k ι y x} ≃ {x // inP ι (k * k) x ∧ (fun i => ix ι y < i) (ix ι x)} :=
    Equiv.subtypeEquivRight (fun x => ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hy, h.1, h.2⟩⟩)
  have := gridN_two k
  obtain ⟨h1, h2⟩ := card_seg_and H.inj (n := k * k) (by omega) (fun i => ix ι y < i)
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, h2, card_fin_gt (ix_lt H.inj hy)]⟩

theorem card_row (H : GridHyp J k ι) (n : ℕ → ℕ) {x : β} (hx : inP ι (k * k) x)
    (hn : n (ix ι x) ≤ gridN k) :
    Finite {y // segR k ι n x y} ∧ Nat.card {y // segR k ι n x y} = n (ix ι x) := by
  have e : {y // segR k ι n x y} ≃ {y // inP ι (n (ix ι x)) y} :=
    Equiv.subtypeEquivRight (fun y => and_iff_right hx)
  obtain ⟨h1, h2⟩ := card_seg H.inj hn
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, h2]⟩

theorem card_WSig (H : GridHyp J k ι) : Finite (WSig k ι) ∧ Nat.card (WSig k ι) = wS k := by
  have := gridN_two k
  obtain ⟨fV, cV⟩ := card_seg H.inj (n := k * k) (by omega)
  have : ∀ x : {x // inP ι (k * k) x}, Finite ({y // tourR k ι y x.1} × {y // tourR k ι y x.1}) :=
    fun x => by have := (card_in H x.2).1; infer_instance
  let inst : Fintype {x // inP ι (k * k) x} := Fintype.ofFinite _
  refine ⟨by unfold WSig; infer_instance, ?_⟩
  unfold WSig
  rw [Nat.card_sigma]
  have h1 : ∀ x : {x // inP ι (k * k) x},
      Nat.card ({y // tourR k ι y x.1} × {y // tourR k ι y x.1}) = ix ι x.1 ^ 2 := by
    intro x
    rw [Nat.card_prod, (card_in H x.2).2, sq]
  simp only [h1]
  unfold wS
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (segEquiv H.inj (by omega)) _ _ (fun x => rfl)

theorem wSig_nonempty (H : GridHyp J k ι) :
    Nonempty ({w // inP ι (wS k) w} ≃ WSig k ι) := by
  have h6 := six_wS H.pos
  have hb := gridN_big k
  obtain ⟨f1, c1⟩ := card_seg H.inj (n := wS k) (by omega)
  obtain ⟨f2, c2⟩ := card_WSig H
  exact Finite.card_eq.1 (by rw [c1, c2])

/-- The fibers of `g`. -/
theorem fiber_equiv (H : GridHyp J k ι) {x : β} (hx : inP ι (k * k) x) :
    Nonempty ({w // gR k ι w x} ≃ {y // tourR k ι y x} × {y // tourR k ι y x}) := by
  have hW := wSig_nonempty H
  let eW := Classical.choice hW
  have hg : ∀ w, gR k ι w x ↔ ∃ hw : inP ι (wS k) w, (eW ⟨w, hw⟩).1.1 = x := by
    intro w
    unfold gR
    rw [dite_eq_left_of_eq_true (eq_true hW)]
  exact ⟨(Equiv.subtypeEquivRight hg).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeExists (fun w => inP ι (wS k) w)
      (fun w => (eW w).1.1 = x)).symm.trans <|
    (Equiv.subtypeEquiv eW (fun w => Iff.rfl)).trans <|
    (Equiv.subtypeEquivRight (fun p => ⟨fun h => Subtype.ext h,
      fun h => congrArg Subtype.val h⟩)).trans <|
    Equiv.sigmaSubtype (⟨x, hx⟩ : {x // inP ι (k * k) x})⟩

theorem gR_iff (H : GridHyp J k ι) {w x : β} :
    gR k ι w x ↔ ∃ hw : inP ι (wS k) w, ((Classical.choice (wSig_nonempty H)) ⟨w, hw⟩).1.1 = x := by
  unfold gR
  rw [dite_eq_left_of_eq_true (eq_true (wSig_nonempty H))]

theorem np {s : Sym} (h : ∀ t j a, s ≠ .pr t j a) : (Base.rel s : Base voc).SymIn NoPr := h

theorem nps {s : Sym} (h : ∀ t j a, s ≠ .pr t j a) : (Base.srel s : Base voc).SymIn NoPr := h

/-- **The order part holds in the intended model.** -/
theorem ordSys_holds (H : GridHyp J k ι) : ∀ φ ∈ ordSys, φ.Holds (gridM J k ι) [] := by
  have hk := H.pos
  have hM : 0 < k * k := Nat.mul_pos hk hk
  have hMN := gridN_two k
  have hBig := gridN_big k
  have h6 := six_wS hk
  have hP1 : k * k * (k * k - 1) ≤ k * k * (k * k - 1) * (2 * (k * k) - 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have fA := H.finA
  obtain ⟨fV, cV⟩ := card_seg H.inj (n := k * k) (by omega)
  obtain ⟨fSg, cSg⟩ := card_seg H.inj (n := 1) (by omega)
  obtain ⟨fV1, cV1⟩ := card_seg H.inj (n := k * k - 1) (by omega)
  obtain ⟨fV2, cV2⟩ := card_seg H.inj (n := 2 * (k * k) - 1) (by omega)
  obtain ⟨fP1, cP1⟩ := card_seg H.inj (n := k * k * (k * k - 1)) (by omega)
  obtain ⟨fP2, cP2⟩ := card_seg H.inj (n := k * k * (k * k - 1) * (2 * (k * k) - 1)) hBig
  obtain ⟨fW, cW⟩ := card_seg H.inj (n := wS k) (by omega)
  obtain ⟨fW2, cW2⟩ := card_seg H.inj (n := 2 * wS k) (by omega)
  obtain ⟨fW3, cW3⟩ := card_seg H.inj (n := 3 * wS k) (by omega)
  obtain ⟨fW6, cW6⟩ := card_seg H.inj (n := 6 * wS k) (by omega)
  have u0 : ∀ s : Sym, s.ar = 1 → RowOK 0 (Base.rel s : Base voc) := fun s hs => rowOK_rel_un hs 0
  intro φ hφ
  simp only [ordSys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · refine gi_holds J k ι (G := giVAA) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ (by omega) rfl
      ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_ φ h
    simp only [GI.Eqn, giVAA, rowU, Sym.ar]
    show Nonempty ({x // inP ι (k * k) x} ≃ {a // J .A [a]} × {a // J .A [a]})
    exact eqn_prod (by rw [cV, H.cardA])
  · rcases h with rfl | rfl | rfl | rfl
    · exact holds_axTourDom.2 (fun x y (h : tourR k ι x y) => ⟨h.1, h.2.1⟩)
    · exact holds_axTourAsym.2 (fun x y (h : tourR k ι x y) (h' : tourR k ι y x) => by
        have := h.2.2; have := h'.2.2; omega)
    · exact holds_axTourTot.2 (fun x y (hx : inP ι (k * k) x) (hy : inP ι (k * k) y) => by
        rcases Nat.lt_trichotomy (ix ι x) (ix ι y) with h | h | h
        · exact Or.inr (Or.inl ⟨hx, hy, h⟩)
        · exact Or.inl (ix_inj H.inj hy hx h.symm)
        · exact Or.inr (Or.inr ⟨hy, hx, h⟩))
    · rw [one_iff (ā := []) (p := 0) rfl (rowOK_rel_un (s := Sym.Sg) rfl 0),
        rowU (s := Sym.Sg) rfl]
      refine ⟨⟨ι ⟨0, by omega⟩, inP_pt (by omega) (by omega)⟩,
        fun x y (hx : inP ι 1 x) (hy : inP ι 1 y) => ?_⟩
      exact ix_inj H.inj hx hy (by have := ix_lt H.inj hx; have := ix_lt H.inj hy; omega)
  · refine gi_holds J k ι (G := giV1) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ (by omega) rfl
      ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_ φ h
    simp only [GI.Eqn, giV1, rowU, Sym.ar]
    show Nonempty ({x // inP ι (k * k) x} ≃ {x // inP ι (k * k - 1) x} ⊕ {x // inP ι 1 x})
    exact eqn_sum (by rw [cV, cV1, cSg]; omega)
  · refine gi_holds J k ι (G := giV2) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ (by omega) rfl
      ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_ φ h
    simp only [GI.Eqn, giV2, rowU, Sym.ar]
    show Nonempty ({x // inP ι (2 * (k * k) - 1) x} ≃
      {x // inP ι (k * k) x} ⊕ {x // inP ι (k * k - 1) x})
    exact eqn_sum (by rw [cV2, cV, cV1]; omega)
  · refine gi_holds J k ι (G := giP1) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ (by omega) rfl
      ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_ φ h
    simp only [GI.Eqn, giP1, rowU, Sym.ar]
    show Nonempty ({x // inP ι (k * k * (k * k - 1)) x} ≃
      {x // inP ι (k * k) x} × {x // inP ι (k * k - 1) x})
    exact eqn_prod (by rw [cP1, cV, cV1])
  · refine gi_holds J k ι (G := giP2) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ (by omega) rfl
      ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_ φ h
    simp only [GI.Eqn, giP2, rowU, Sym.ar]
    show Nonempty ({x // inP ι (k * k * (k * k - 1) * (2 * (k * k) - 1)) x} ≃
      {x // inP ι (k * k * (k * k - 1)) x} × {x // inP ι (2 * (k * k) - 1) x})
    exact eqn_prod (by rw [cP2, cP1, cV2])
  · rcases h with rfl | rfl | rfl | rfl
    · refine holds_axGdom.2 (fun w x (h : gR k ι w x) => ?_)
      obtain ⟨hw, rfl⟩ := (gR_iff H).1 h
      exact ⟨hw, (Classical.choice (wSig_nonempty H) ⟨w, hw⟩).1.2⟩
    · exact holds_axGtot.2 (fun w (hw : inP ι (wS k) w) =>
        ⟨_, (gR_iff H).2 ⟨hw, rfl⟩⟩)
    · refine holds_axGfun.2 (fun w x y (h1 : gR k ι w x) (h2 : gR k ι w y) => ?_)
      obtain ⟨hw, rfl⟩ := (gR_iff H).1 h1
      obtain ⟨hw', rfl⟩ := (gR_iff H).1 h2
      rfl
    · refine holds_atV.2 (fun x (hx : inP ι (k * k) x) => ?_)
      refine gi_holds J k ι (G := giSq)
        ⟨rowOK_srel_bin rfl, rowOK_srel_bin rfl, rowOK_srel_bin rfl⟩ (by omega) rfl
        ⟨nps (by simp), nps (by simp), nps (by simp)⟩ rfl ?_
      simp only [GI.Eqn, giSq, rowS, Sym.ar]
      show Nonempty ({w // gR k ι w x} ≃ {y // tourR k ι y x} × {y // tourR k ι y x})
      exact fiber_equiv H hx
  · refine gi_holds J k ι (G := giW2) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ (by omega) rfl
      ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_ φ h
    simp only [GI.Eqn, giW2, rowU, Sym.ar]
    show Nonempty ({x // inP ι (2 * wS k) x} ≃ {x // inP ι (wS k) x} ⊕ {x // inP ι (wS k) x})
    exact eqn_sum (by rw [cW2, cW]; omega)
  · refine gi_holds J k ι (G := giW3) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ (by omega) rfl
      ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_ φ h
    simp only [GI.Eqn, giW3, rowU, Sym.ar]
    show Nonempty ({x // inP ι (3 * wS k) x} ≃ {x // inP ι (2 * wS k) x} ⊕ {x // inP ι (wS k) x})
    exact eqn_sum (by rw [cW3, cW2, cW]; omega)
  · refine gi_holds J k ι (G := giW6) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ (by omega) rfl
      ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_ φ h
    simp only [GI.Eqn, giW6, rowU, Sym.ar]
    show Nonempty ({x // inP ι (6 * wS k) x} ≃
      {x // inP ι (3 * wS k) x} ⊕ {x // inP ι (3 * wS k) x})
    exact eqn_sum (by rw [cW6, cW3]; omega)
  · refine gi_holds J k ι (G := giEq2) ⟨u0 _ rfl, u0 _ rfl⟩ (by omega) rfl
      ⟨np (by simp), np (by simp)⟩ rfl ?_ φ h
    simp only [GI.Eqn, giEq2, rowU, Sym.ar]
    show Nonempty ({x // inP ι (6 * wS k) x} ≃
      {x // inP ι (k * k * (k * k - 1) * (2 * (k * k) - 1)) x})
    exact eqn_bij (by rw [cW6, cP2, h6])
theorem card_dlt (H : GridHyp J k ι) (δ : Bool) :
    Finite {y // gridB J k ι (dS δ) [y]} ∧ Nat.card {y // gridB J k ι (dS δ) [y]} = stepD k δ := by
  cases δ
  · have := gridN_two k
    have := H.pos
    have : 0 < k * k := Nat.mul_pos H.pos H.pos
    exact card_seg H.inj (n := 1) (by omega)
  · exact ⟨H.finA, H.cardA⟩

theorem stepD_le (H : GridHyp J k ι) (δ : Bool) : 0 < stepD k δ ∧ stepD k δ ≤ k * k := by
  have := H.pos
  cases δ
  · exact ⟨Nat.one_pos, Nat.mul_pos this this⟩
  · exact ⟨this, Nat.le_mul_of_pos_left k this⟩

theorem tb_gadget (δ : Bool) :
    gadgetOf (tb δ) = giCol δ ∧ gadgetOf (tb δ + 1) = giWrapA δ ∧
      gadgetOf (tb δ + 2) = giWrapB δ ∧ gadgetOf (tb δ + 3) = giNoWrap δ := by
  cases δ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The step parts hold in the intended model.** -/
theorem stepSys_holds (H : GridHyp J k ι) (δ : Bool) :
    ∀ φ ∈ stepSys δ, φ.Holds (gridM J k ι) [] := by
  have hk := H.pos
  have hM : 0 < k * k := Nat.mul_pos hk hk
  have hMN := gridN_two k
  obtain ⟨hD0, hD⟩ := stepD_le H δ
  obtain ⟨fΔ, cΔ⟩ := card_dlt H δ
  obtain ⟨fV, cV⟩ := card_seg H.inj (n := k * k) (by omega)
  have htb := tb_bounds δ
  obtain ⟨g0, g1, g2, g3⟩ := tb_gadget δ
  intro φ hφ
  simp only [stepSys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (rfl | rfl | rfl | rfl | rfl) | h
  · exact (holds_axFdom δ).2 (fun x y (h : segR k ι (fun i => (i + stepD k δ) % (k * k)) x y) =>
      ⟨h.1, inP_mono (le_of_lt (Nat.mod_lt _ hM)) h.2⟩)
  · refine holds_atV.2 (fun y (hy : inP ι (k * k) y) => ?_)
    refine gi_holds J k ι (G := giCol δ) ⟨rowOK_srel_bin rfl, rowOK_rel_bin rfl⟩ (by omega) g0
      ⟨nps (by simp), np (by simp)⟩ rfl ?_
    simp only [GI.Eqn, giCol, rowS, rowB, Sym.ar]
    show Nonempty ({x // segR k ι (fun i => (i + stepD k δ) % (k * k)) x y} ≃
      {x // tourR k ι y x})
    obtain ⟨f1, c1⟩ := card_out H hy
    have e : {x // segR k ι (fun i => (i + stepD k δ) % (k * k)) x y} ≃
        {x // inP ι (k * k) x ∧ ix ι y < (ix ι x + stepD k δ) % (k * k)} :=
      Equiv.subtypeEquivRight (fun x => and_congr_right (fun _ => inP_iff_lt H.inj hy))
    obtain ⟨f2, c2⟩ := card_seg_and H.inj (n := k * k) (by omega)
      (fun i => ix ι y < (i + stepD k δ) % (k * k))
    have : Finite {x // segR k ι (fun i => (i + stepD k δ) % (k * k)) x y} :=
      Finite.of_equiv _ e.symm
    exact eqn_bij (by rw [Nat.card_congr e, c2, c1, card_fin_rot hM (ix_lt H.inj hy)])
  · refine (holds_axWrap δ).2 (fun x (hx : inP ι (k * k) x) (hG : wrapP k ι δ x) => ?_)
    have hlt := ix_lt H.inj hx
    have e : {y // wrapP k ι δ x ∧ inP ι (ix ι x + stepD k δ) y} ≃
        {y // inP ι (ix ι x + stepD k δ) y} :=
      Equiv.subtypeEquivRight (fun y => and_iff_right hG)
    obtain ⟨f1, c1⟩ := card_seg H.inj (n := ix ι x + stepD k δ) (by omega)
    have : Finite {y // wrapP k ι δ x ∧ inP ι (ix ι x + stepD k δ) y} := Finite.of_equiv _ e.symm
    constructor
    · refine gi_holds J k ι (G := giWrapA δ)
        ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩ (by omega) g1
        ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_
      simp only [GI.Eqn, giWrapA, rowB, rowU, Sym.ar]
      show Nonempty ({y // wrapP k ι δ x ∧ inP ι (ix ι x + stepD k δ) y} ≃
        {y // segR k ι (fun i => (i + stepD k δ) % (k * k)) x y} ⊕ {y // inP ι (k * k) y})
      obtain ⟨f2, c2⟩ := card_row H (fun i => (i + stepD k δ) % (k * k)) hx
        (by show (ix ι x + stepD k δ) % (k * k) ≤ gridN k
            have := Nat.mod_lt (ix ι x + stepD k δ) hM; omega)
      have hw := hG.2
      exact eqn_sum (by
        rw [Nat.card_congr e, c1, c2, cV, Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt (by omega)]
        omega)
    · refine gi_holds J k ι (G := giWrapB δ)
        ⟨rowOK_rel_bin rfl, rowOK_srel_bin rfl, rowOK_dlt δ 1⟩ (by omega) g2
        ⟨np (by simp), nps (by simp), noPr_dlt δ⟩ rfl ?_
      simp only [GI.Eqn, giWrapB, rowB, rowS, rowD, Sym.ar]
      show Nonempty ({y // wrapP k ι δ x ∧ inP ι (ix ι x + stepD k δ) y} ≃
        {y // tourR k ι y x} ⊕ {y // gridB J k ι (dS δ) [y]})
      obtain ⟨f3, c3⟩ := card_in H hx
      exact eqn_sum (by rw [Nat.card_congr e, c1, c3, cΔ])
  · refine (holds_axNoWrap δ).2 (fun x (hx : inP ι (k * k) x) (hG : ¬ wrapP k ι δ x) => ?_)
    have hlt := ix_lt H.inj hx
    have hlt' : ix ι x + stepD k δ < k * k := by
      by_contra hc
      exact hG ⟨hx, by omega⟩
    constructor
    · refine gi_holds J k ι (G := giNoWrap δ)
        ⟨rowOK_rel_bin rfl, rowOK_srel_bin rfl, rowOK_dlt δ 1⟩ (by omega) g3
        ⟨np (by simp), nps (by simp), noPr_dlt δ⟩ rfl ?_
      simp only [GI.Eqn, giNoWrap, rowB, rowS, rowD, Sym.ar]
      show Nonempty ({y // segR k ι (fun i => (i + stepD k δ) % (k * k)) x y} ≃
        {y // tourR k ι y x} ⊕ {y // gridB J k ι (dS δ) [y]})
      obtain ⟨f2, c2⟩ := card_row H (fun i => (i + stepD k δ) % (k * k)) hx
        (by show (ix ι x + stepD k δ) % (k * k) ≤ gridN k
            have := Nat.mod_lt (ix ι x + stepD k δ) hM; omega)
      obtain ⟨f3, c3⟩ := card_in H hx
      exact eqn_sum (by rw [c2, c3, cΔ, Nat.mod_eq_of_lt hlt'])
    · refine ⟨ι ⟨k * k - 1, by omega⟩, inP_pt (by omega) (by omega), fun h => ?_⟩
      have h1 : k * k - 1 < (ix ι x + stepD k δ) % (k * k) := by
        have := ix_lt H.inj h.2
        rwa [ix_pool H.inj] at this
      have := Nat.mod_lt (ix ι x + stepD k δ) hM
      omega
  · exact (holds_axTdisj δ).2 (fun x y (h : tR k ι δ x y)
      (h' : segR k ι (fun i => (i + stepD k δ) % (k * k)) x y) => by
        have h3 : ix ι y < (ix ι x + stepD k δ) % (k * k) := ix_lt H.inj h'.2
        rw [← h.2.2] at h3
        exact lt_irrefl _ h3)
  · have hb : IsBij (fun x => inP ι (k * k) x) (fun x => inP ι (k * k) x) (tR k ι δ) := by
      obtain ⟨ρ, hρ⟩ := exists_rot (Equiv.refl (Fin (k * k))) hM (stepD k δ)
      refine ⟨fun x y h => ⟨h.1, h.2.1⟩, fun x hx => ?_, fun y hy => ?_,
        fun x y z h1 h2 => ?_, fun x y z h1 h2 => ?_⟩
      · have hlt := Nat.mod_lt (ix ι x + stepD k δ) hM
        exact ⟨ι ⟨(ix ι x + stepD k δ) % (k * k), by omega⟩, hx, inP_pt hlt (by omega),
          ix_pool H.inj _⟩
      · let j : Fin (k * k) := ⟨ix ι y, ix_lt H.inj hy⟩
        refine ⟨ι ⟨ρ.symm j, by omega⟩, inP_pt (ρ.symm j).2 (by omega), hy, ?_⟩
        rw [ix_pool H.inj]
        have := hρ (ρ.symm j)
        simp only [Equiv.apply_symm_apply, Equiv.refl_apply] at this
        exact this
      · exact ix_inj H.inj h1.2.1 h2.2.1 (h1.2.2.trans h2.2.2.symm)
      · have h3 : ρ ⟨ix ι x, ix_lt H.inj h1.1⟩ = ρ ⟨ix ι z, ix_lt H.inj h2.1⟩ :=
          Fin.ext (by rw [hρ, hρ]; exact h1.2.2.symm.trans h2.2.2)
        exact ix_inj H.inj h1.1 h2.1 (congrArg Fin.val (ρ.injective h3))
    exact (bij_iff (J := gridM J k ι) (ā := []) (p := 0) (U := .rel .V) (V := .rel .V)
      (R := Sym.T δ) rfl (rowOK_rel_un rfl 0) (rowOK_rel_un rfl 0) rfl).2 hb φ h

/-- **The division holds in the intended model.** -/
theorem divSys_holds (H : GridHyp J k ι) : ∀ φ ∈ divSys, φ.Holds (gridM J k ι) [] := by
  have hk := H.pos
  have hM : 0 < k * k := Nat.mul_pos hk hk
  have hMN := gridN_two k
  have hkM : k ≤ k * k := Nat.le_mul_of_pos_left k hk
  have fA := H.finA
  obtain ⟨fSg, cSg⟩ := card_seg H.inj (n := 1) (by omega)
  intro φ hφ
  simp only [divSys, List.mem_cons, List.not_mem_nil, or_false] at hφ
  have key : ∀ x, inP ι (k * k) x → ix ι x / k < k ∧ ix ι x % k < k ∧ ix ι x / k * k ≤ ix ι x ∧
      ix ι x < k * k := fun x hx => by
    have hlt := ix_lt H.inj hx
    exact ⟨(Nat.div_lt_iff_lt_mul hk).2 hlt, Nat.mod_lt _ hk, Nat.div_mul_le_self _ _, hlt⟩
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · refine holds_atV.2 (fun x (hx : inP ι (k * k) x) => ?_)
    obtain ⟨hq, hr, hqk, hlt⟩ := key x hx
    refine gi_holds J k ι (G := giY) ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩
      (by omega) rfl ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_
    simp only [GI.Eqn, giY, rowB, rowU, Sym.ar]
    show Nonempty ({y // segR k ι (fun i => i / k * k) x y} ≃
      {y // segR k ι (fun i => i / k) x y} × {a // J .A [a]})
    obtain ⟨f1, c1⟩ := card_row H (fun i => i / k * k) hx (by show ix ι x / k * k ≤ _; omega)
    obtain ⟨f2, c2⟩ := card_row H (fun i => i / k) hx (by show ix ι x / k ≤ _; omega)
    exact eqn_prod (by rw [c1, c2, H.cardA])
  · refine holds_atV.2 (fun x (hx : inP ι (k * k) x) => ?_)
    obtain ⟨hq, hr, hqk, hlt⟩ := key x hx
    refine gi_holds J k ι (G := giIn) ⟨rowOK_srel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_bin rfl⟩
      (by omega) rfl ⟨nps (by simp), np (by simp), np (by simp)⟩ rfl ?_
    simp only [GI.Eqn, giIn, rowB, rowS, Sym.ar]
    show Nonempty ({y // tourR k ι y x} ≃
      {y // segR k ι (fun i => i / k * k) x y} ⊕ {y // segR k ι (fun i => i % k) x y})
    obtain ⟨f0, c0⟩ := card_in H hx
    obtain ⟨f1, c1⟩ := card_row H (fun i => i / k * k) hx (by show ix ι x / k * k ≤ _; omega)
    obtain ⟨f2, c2⟩ := card_row H (fun i => i % k) hx (by show ix ι x % k ≤ _; omega)
    exact eqn_sum (by rw [c0, c1, c2, Nat.div_add_mod'])
  · refine holds_atV.2 (fun x (hx : inP ι (k * k) x) => ?_)
    obtain ⟨hq, hr, hqk, hlt⟩ := key x hx
    refine gi_holds J k ι (G := giR1) ⟨rowOK_rel_un rfl 1, rowOK_rel_bin rfl, rowOK_rel_bin rfl⟩
      (by omega) rfl ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_
    simp only [GI.Eqn, giR1, rowB, rowU, Sym.ar]
    show Nonempty ({a // J .A [a]} ≃
      {y // segR k ι (fun i => i % k + 1) x y} ⊕ {y // segR k ι (fun i => k - 1 - i % k) x y})
    obtain ⟨f1, c1⟩ := card_row H (fun i => i % k + 1) hx (by show ix ι x % k + 1 ≤ _; omega)
    obtain ⟨f2, c2⟩ := card_row H (fun i => k - 1 - i % k) hx
      (by show k - 1 - ix ι x % k ≤ _; omega)
    exact eqn_sum (by rw [c1, c2, H.cardA]; omega)
  · refine holds_atV.2 (fun x (hx : inP ι (k * k) x) => ?_)
    obtain ⟨hq, hr, hqk, hlt⟩ := key x hx
    refine gi_holds J k ι (G := giR) ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩
      (by omega) rfl ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_
    simp only [GI.Eqn, giR, rowB, rowU, Sym.ar]
    show Nonempty ({y // segR k ι (fun i => i % k + 1) x y} ≃
      {y // segR k ι (fun i => i % k) x y} ⊕ {y // inP ι 1 y})
    obtain ⟨f1, c1⟩ := card_row H (fun i => i % k + 1) hx (by show ix ι x % k + 1 ≤ _; omega)
    obtain ⟨f2, c2⟩ := card_row H (fun i => i % k) hx (by show ix ι x % k ≤ _; omega)
    exact eqn_sum (by rw [c1, c2, cSg])
  · refine holds_atV.2 (fun x (hx : inP ι (k * k) x) => ?_)
    obtain ⟨hq, hr, hqk, hlt⟩ := key x hx
    refine gi_holds J k ι (G := giQ1) ⟨rowOK_rel_un rfl 1, rowOK_rel_bin rfl, rowOK_rel_bin rfl⟩
      (by omega) rfl ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_
    simp only [GI.Eqn, giQ1, rowB, rowU, Sym.ar]
    show Nonempty ({a // J .A [a]} ≃
      {y // segR k ι (fun i => i / k + 1) x y} ⊕ {y // segR k ι (fun i => k - 1 - i / k) x y})
    obtain ⟨f1, c1⟩ := card_row H (fun i => i / k + 1) hx (by show ix ι x / k + 1 ≤ _; omega)
    obtain ⟨f2, c2⟩ := card_row H (fun i => k - 1 - i / k) hx
      (by show k - 1 - ix ι x / k ≤ _; omega)
    exact eqn_sum (by rw [c1, c2, H.cardA]; omega)
  · refine holds_atV.2 (fun x (hx : inP ι (k * k) x) => ?_)
    obtain ⟨hq, hr, hqk, hlt⟩ := key x hx
    refine gi_holds J k ι (G := giQ) ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩
      (by omega) rfl ⟨np (by simp), np (by simp), np (by simp)⟩ rfl ?_
    simp only [GI.Eqn, giQ, rowB, rowU, Sym.ar]
    show Nonempty ({y // segR k ι (fun i => i / k + 1) x y} ≃
      {y // segR k ι (fun i => i / k) x y} ⊕ {y // inP ι 1 y})
    obtain ⟨f1, c1⟩ := card_row H (fun i => i / k + 1) hx (by show ix ι x / k + 1 ≤ _; omega)
    obtain ⟨f2, c2⟩ := card_row H (fun i => i / k) hx (by show ix ι x / k ≤ _; omega)
    exact eqn_sum (by rw [c1, c2, cSg])

/-- `gridSys` holds in the intended model. -/
theorem gridSys_holds (H : GridHyp J k ι) : ∀ φ ∈ gridSys, φ.Holds (gridM J k ι) [] := by
  intro φ hφ
  simp only [gridSys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (((h | h) | h) | h) | (rfl | rfl)
  · exact ordSys_holds H φ h
  · exact stepSys_holds H false φ h
  · exact stepSys_holds H true φ h
  · exact divSys_holds H φ h
  · exact holds_axHor.2 (fun x y => Iff.rfl)
  · exact holds_axVer.2 (fun x y => Iff.rfl)
end Holds

/-- **Lemma `alg:lem:grid`, the intended model.** Let the unary set `A` be finite of size
`k > 0` in a structure `J` on a type with at least `gridN k` elements (given by an injection
`ι`). Then `J` expands, changing only grid symbols, to a model of `gridSys`. -/
theorem grid_complete {β : Type} {J : LInterp voc β} {k : ℕ} (hk : 0 < k)
    (hA : Finite {a // J .A [a]}) (hkA : Nat.card {a // J .A [a]} = k)
    (ι : Fin (gridN k) → β) (hι : Function.Injective ι) :
    ∃ J' : LInterp voc β, (∀ s, ¬ IsGridSym s → J' s = J s) ∧ ∀ φ ∈ gridSys, φ.Holds J' [] :=
  ⟨gridM J k ι, gridM_agree J k ι, gridSys_holds ⟨hι, hk, hA, hkA⟩⟩
end AlgLower

end OpenProblems
