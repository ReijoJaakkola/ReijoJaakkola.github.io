import OpenProblems.AlgLower.Grid
import OpenProblems.AlgLower.LargeSem
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Prod

/-!
# Lemma `alg:lem:grid`: soundness

Let `A` be a finite unary set of size `k` in a structure `J`, finite or infinite, that satisfies
`gridSys`. Then:

* `ord_sound`: `k > 0`, `|V| = M = k²`, and `Tour` is a linear order of `V`; the in-degree of `x`
  is its rank (the manuscript's `d_x`);
* `step_sound`: `T δ (x, y) ↔ rank y = (rank x + δ) mod M` for the steps `δ = 1` and `δ = k`;
* `div_sound`: `Z(x,·)` is nonempty iff `rank x mod k < k - 1`, and `Z2(x,·)` is nonempty iff
  `rank x / k < k - 1`;
* `grid_sound`: `V` is a `k × k` grid with horizontal steps `Hor` and vertical steps `Ver`.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

section Rows

variable {β : Type} {J : LInterp voc β}

theorem rowU {s : Sym} (hs : s.ar = 1) (ā : List β) : row J (.rel s) ā = fun x => J s [x] :=
  row_rel_un hs

theorem rowB {s : Sym} (hs : s.ar = 2) (x : β) : row J (.rel s) [x] = fun y => J s [x, y] := by
  funext y; simp [row, Base.Holds, Base.ar, hs]

theorem rowS {s : Sym} (hs : s.ar = 2) (x : β) : row J (.srel s) [x] = fun y => J s [y, x] :=
  row_srel_bin hs

/-- The symbol of the set `Δ`. -/
def dS (δ : Bool) : Sym := if δ then .A else .Sg

theorem rowD (δ : Bool) (ā : List β) : row J (dlt δ) ā = fun x => J (dS δ) [x] := by
  cases δ
  · exact rowU rfl ā
  · exact rowU rfl ā

theorem holds_atV {t : ℕ} {G : GI} :
    (atV t G).Holds J [] ↔ ∀ x, J .V [x] → ∀ φ ∈ G.fms t, φ.Holds J [x] := by
  simp [atV]

/-! ### The meaning of the single axioms -/

theorem holds_axTourDom :
    axTourDom.Holds J [] ↔ ∀ x y, J .Tour [x, y] → J .V [x] ∧ J .V [y] := by
  simp [axTourDom]

theorem holds_axTourAsym : axTourAsym.Holds J [] ↔ ∀ x y, J .Tour [x, y] → ¬ J .Tour [y, x] := by
  simp [axTourAsym]

theorem holds_axTourTot :
    axTourTot.Holds J [] ↔
      ∀ x y, J .V [x] → J .V [y] → y = x ∨ J .Tour [x, y] ∨ J .Tour [y, x] := by
  simp [axTourTot]

theorem holds_axGdom : axGdom.Holds J [] ↔ ∀ w x, J .g [w, x] → J .W [w] ∧ J .V [x] := by
  simp [axGdom]

theorem holds_axGtot : axGtot.Holds J [] ↔ ∀ w, J .W [w] → ∃ x, J .g [w, x] := by
  simp [axGtot]

theorem holds_axGfun : axGfun.Holds J [] ↔ ∀ w x y, J .g [w, x] → J .g [w, y] → y = x := by
  simp [axGfun]

theorem holds_axFdom (δ : Bool) :
    (axFdom δ).Holds J [] ↔ ∀ x y, J (.F δ) [x, y] → J .V [x] ∧ J .V [y] := by
  simp [axFdom]

theorem holds_axWrap (δ : Bool) :
    (axWrap δ).Holds J [] ↔ ∀ x, J .V [x] → J (.G δ) [x] →
      (∀ φ ∈ (giWrapA δ).fms (tb δ + 1), φ.Holds J [x]) ∧
        ∀ φ ∈ (giWrapB δ).fms (tb δ + 2), φ.Holds J [x] := by
  simp [axWrap, or_imp, forall_and]

theorem holds_axNoWrap (δ : Bool) :
    (axNoWrap δ).Holds J [] ↔ ∀ x, J .V [x] → ¬ J (.G δ) [x] →
      (∀ φ ∈ (giNoWrap δ).fms (tb δ + 3), φ.Holds J [x]) ∧ ∃ y, J .V [y] ∧ ¬ J (.F δ) [x, y] := by
  simp [axNoWrap]

theorem holds_axTdisj (δ : Bool) :
    (axTdisj δ).Holds J [] ↔ ∀ x y, J (.T δ) [x, y] → ¬ J (.F δ) [x, y] := by
  simp [axTdisj]

theorem holds_axHor :
    axHor.Holds J [] ↔ ∀ x y, J .Hor [x, y] ↔ J (.T false) [x, y] ∧ ∃ z, J .Z [x, z] := by
  simp [axHor]

theorem holds_axVer :
    axVer.Holds J [] ↔ ∀ x y, J .Ver [x, y] ↔ J (.T true) [x, y] ∧ ∃ z, J .Z2 [x, z] := by
  simp [axVer]

end Rows

/-! ### Cardinal arithmetic of equivalences -/

section Card

variable {α γ δ : Type}

theorem card_of_sum (e : α ≃ γ ⊕ δ) [Finite γ] [Finite δ] :
    Finite α ∧ Nat.card α = Nat.card γ + Nat.card δ :=
  ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, Nat.card_sum]⟩

theorem card_of_prod (e : α ≃ γ × δ) [Finite γ] [Finite δ] :
    Finite α ∧ Nat.card α = Nat.card γ * Nat.card δ :=
  ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, Nat.card_prod]⟩

/-- The parts of a finite sum are finite. -/
theorem fin_of_sum (e : α ≃ γ ⊕ δ) [Finite α] : Finite γ ∧ Finite δ :=
  ⟨Finite.of_injective (fun x => e.symm (Sum.inl x)) (fun _ _ h => by simpa using h),
   Finite.of_injective (fun x => e.symm (Sum.inr x)) (fun _ _ h => by simpa using h)⟩

theorem fin_of_sub {p q : α → Prop} [Finite {x // q x}] (h : ∀ x, p x → q x) :
    Finite {x // p x} :=
  Finite.of_injective (fun x : {x // p x} => (⟨x.1, h x.1 x.2⟩ : {x // q x}))
    (fun a b hab => Subtype.ext (by simpa using hab))

theorem natCard_eq_filter {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    Nat.card {x // p x} = (Finset.univ.filter p).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp))

/-- A subset of `β` contained in `V` as a subtype of `V`. -/
def subV {β : Type} {V p : β → Prop} (h : ∀ x, p x → V x) :
    {x // p x} ≃ {x : {x // V x} // p x.1} where
  toFun x := ⟨⟨x.1, h x.1 x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Card

/-! ### The order part -/

section Ord

variable {β : Type} {J : LInterp voc β} {k : ℕ}

/-- What the order part forces. -/
structure OrdData (J : LInterp voc β) (k : ℕ) : Prop where
  pos : 0 < k
  fin : Finite {x // J .V [x]}
  card : Nat.card {x // J .V [x]} = k * k
  sgFin : Finite {x // J .Sg [x]}
  sgCard : Nat.card {x // J .Sg [x]} = 1
  dom : ∀ x y, J .Tour [x, y] → J .V [x] ∧ J .V [y]
  rank : ∃ e : {x // J .V [x]} ≃ Fin (k * k),
    ∀ x y : {x // J .V [x]}, J .Tour [x.1, y.1] ↔ e x < e y

/-- **The order part is sound**: `|V| = k²` and `Tour` is a linear order of `V`. -/
theorem ord_sound (hA : Finite {a // J .A [a]}) (hk : Nat.card {a // J .A [a]} = k)
    (h : ∀ φ ∈ ordSys, φ.Holds J []) : OrdData J k := by
  classical
  have u0 : ∀ s : Sym, s.ar = 1 → RowOK 0 (Base.rel s : Base voc) := fun s hs => rowOK_rel_un hs 0
  have gi : ∀ (t : ℕ) (G : GI), G.OK → G.depth = 0 → (∀ φ ∈ G.fms t, φ ∈ ordSys) →
      G.Eqn J [] := fun t G hok hd hm =>
    GI.sound hok (by rw [hd]; rfl) (fun φ hφ => h φ (hm φ hφ))
  -- `V ≃ A × A`
  obtain ⟨eV⟩ : Nonempty ({x // J .V [x]} ≃ {a // J .A [a]} × {a // J .A [a]}) := by
    have := gi 10 giVAA ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl (fun φ hφ => by simp [ordSys, hφ])
    simpa only [GI.Eqn, giVAA, rowU, Sym.ar] using this
  obtain ⟨hVf, hVc⟩ := card_of_prod eV
  rw [hk] at hVc
  -- the tournament
  have hdom := holds_axTourDom.1 (h axTourDom (by simp [ordSys]))
  have hasym := holds_axTourAsym.1 (h axTourAsym (by simp [ordSys]))
  have htot := holds_axTourTot.1 (h axTourTot (by simp [ordSys]))
  -- the singleton `Sg`
  have hSg : Finite {x // J .Sg [x]} ∧ Nat.card {x // J .Sg [x]} = 1 := by
    have := h (one 0 (.rel .Sg)) (by simp [ordSys])
    rw [one_iff (ā := []) (p := 0) rfl (rowOK_rel_un (s := Sym.Sg) rfl 0),
      rowU (s := Sym.Sg) rfl] at this
    obtain ⟨⟨x, hx⟩, h2⟩ := this
    have : Subsingleton {x // J .Sg [x]} := ⟨fun a b => Subtype.ext (h2 a.1 b.1 a.2 b.2)⟩
    have : Nonempty {x // J .Sg [x]} := ⟨⟨x, hx⟩⟩
    exact ⟨inferInstance, Nat.card_unique⟩
  have := hSg.1
  -- `V ≃ V1 ⊕ Sg`
  obtain ⟨eV1⟩ : Nonempty ({x // J .V [x]} ≃ {x // J .V1 [x]} ⊕ {x // J .Sg [x]}) := by
    have := gi 11 giV1 ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl (fun φ hφ => by simp [ordSys, hφ])
    simpa only [GI.Eqn, giV1, rowU, Sym.ar] using this
  have := (fin_of_sum eV1).1
  have hV1c := (card_of_sum eV1).2
  rw [hSg.2] at hV1c
  -- `V2 ≃ V ⊕ V1`
  obtain ⟨eV2⟩ : Nonempty ({x // J .V2 [x]} ≃ {x // J .V [x]} ⊕ {x // J .V1 [x]}) := by
    have := gi 12 giV2 ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl (fun φ hφ => by simp [ordSys, hφ])
    simpa only [GI.Eqn, giV2, rowU, Sym.ar] using this
  obtain ⟨hV2f, hV2c⟩ := card_of_sum eV2
  -- `P1 ≃ V × V1`, `P2 ≃ P1 × V2`
  obtain ⟨eP1⟩ : Nonempty ({x // J .P1 [x]} ≃ {x // J .V [x]} × {x // J .V1 [x]}) := by
    have := gi 13 giP1 ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl (fun φ hφ => by simp [ordSys, hφ])
    simpa only [GI.Eqn, giP1, rowU, Sym.ar] using this
  obtain ⟨hP1f, hP1c⟩ := card_of_prod eP1
  obtain ⟨eP2⟩ : Nonempty ({x // J .P2 [x]} ≃ {x // J .P1 [x]} × {x // J .V2 [x]}) := by
    have := gi 14 giP2 ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl (fun φ hφ => by simp [ordSys, hφ])
    simpa only [GI.Eqn, giP2, rowU, Sym.ar] using this
  obtain ⟨hP2f, hP2c⟩ := card_of_prod eP2
  -- `W` and the fibers of `g`
  have hgdom := holds_axGdom.1 (h axGdom (by simp [ordSys]))
  have hgtot := holds_axGtot.1 (h axGtot (by simp [ordSys]))
  have hgfun := holds_axGfun.1 (h axGfun (by simp [ordSys]))
  have hfib : ∀ x, J .V [x] →
      Nonempty ({w // J .g [w, x]} ≃ {y // J .Tour [y, x]} × {y // J .Tour [y, x]}) := by
    have := holds_atV.1 (h (atV 15 giSq) (by simp [ordSys]))
    intro x hx
    have h2 := GI.sound (t := 15) (G := giSq) (ā := [x])
      ⟨rowOK_srel_bin rfl, rowOK_srel_bin rfl, rowOK_srel_bin rfl⟩ rfl (this x hx)
    simpa only [GI.Eqn, giSq, rowS, Sym.ar] using h2
  have hInF : ∀ x, Finite {y // J .Tour [y, x]} := fun x => fin_of_sub (fun y hy => (hdom y x hy).1)
  have hfibC : ∀ x : {x // J .V [x]}, Finite {w // J .g [w, x.1]} ∧
      Nat.card {w // J .g [w, x.1]} = Nat.card {y // J .Tour [y, x.1]} ^ 2 := by
    intro x
    obtain ⟨e⟩ := hfib x.1 x.2
    have := hInF x.1
    obtain ⟨h1, h2⟩ := card_of_prod e
    exact ⟨h1, by rw [h2, sq]⟩
  let f : {w // J .W [w]} → {x // J .V [x]} := fun w =>
    ⟨Classical.choose (hgtot w.1 w.2), (hgdom _ _ (Classical.choose_spec (hgtot w.1 w.2))).2⟩
  have hf : ∀ (w : {w // J .W [w]}) (x : {x // J .V [x]}), f w = x ↔ J .g [w.1, x.1] := by
    intro w x
    constructor
    · rintro rfl; exact Classical.choose_spec (hgtot w.1 w.2)
    · intro hg; exact Subtype.ext (hgfun _ _ _ (Classical.choose_spec (hgtot w.1 w.2)) hg).symm
  let hfibEq : ∀ x : {x // J .V [x]}, {w : {w // J .W [w]} // f w = x} ≃ {w // J .g [w, x.1]} :=
    fun x =>
      { toFun := fun w => ⟨w.1.1, (hf w.1 x).1 w.2⟩
        invFun := fun w => ⟨⟨w.1, (hgdom _ _ w.2).1⟩, (hf _ x).2 w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let hWsig : {w // J .W [w]} ≃ Σ x : {x // J .V [x]}, {w // J .g [w, x.1]} :=
    (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight hfibEq)
  have : ∀ x : {x // J .V [x]}, Finite {w // J .g [w, x.1]} := fun x => (hfibC x).1
  let inst : Fintype {x // J .V [x]} := Fintype.ofFinite _
  have hWf : Finite {w // J .W [w]} := Finite.of_equiv _ hWsig.symm
  have hWc : Nat.card {w // J .W [w]} =
      ∑ x : {x // J .V [x]}, Nat.card {y // J .Tour [y, x.1]} ^ 2 := by
    rw [Nat.card_congr hWsig, Nat.card_sigma]
    exact Finset.sum_congr rfl (fun x _ => (hfibC x).2)
  -- `W6 = 6 W ≃ P2`
  obtain ⟨eW2⟩ : Nonempty ({x // J .W2 [x]} ≃ {x // J .W [x]} ⊕ {x // J .W [x]}) := by
    have := gi 16 giW2 ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl (fun φ hφ => by simp [ordSys, hφ])
    simpa only [GI.Eqn, giW2, rowU, Sym.ar] using this
  obtain ⟨hW2f, hW2c⟩ := card_of_sum eW2
  obtain ⟨eW3⟩ : Nonempty ({x // J .W3 [x]} ≃ {x // J .W2 [x]} ⊕ {x // J .W [x]}) := by
    have := gi 17 giW3 ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl (fun φ hφ => by simp [ordSys, hφ])
    simpa only [GI.Eqn, giW3, rowU, Sym.ar] using this
  obtain ⟨hW3f, hW3c⟩ := card_of_sum eW3
  obtain ⟨eW6⟩ : Nonempty ({x // J .W6 [x]} ≃ {x // J .W3 [x]} ⊕ {x // J .W3 [x]}) := by
    have := gi 18 giW6 ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl (fun φ hφ => by simp [ordSys, hφ])
    simpa only [GI.Eqn, giW6, rowU, Sym.ar] using this
  obtain ⟨hW6f, hW6c⟩ := card_of_sum eW6
  obtain ⟨eq2⟩ : Nonempty ({x // J .W6 [x]} ≃ {x // J .P2 [x]}) := by
    have := gi 19 giEq2 ⟨u0 _ rfl, u0 _ rfl⟩ rfl (fun φ hφ => by simp [ordSys, hφ])
    simpa only [GI.Eqn, giEq2, rowU, Sym.ar] using this
  have h6 := Nat.card_congr eq2
  -- the tournament on `V` and its in-degrees
  let T : {x // J .V [x]} → {x // J .V [x]} → Prop := fun x y => J .Tour [x.1, y.1]
  have hin : ∀ x : {x // J .V [x]}, (inN T x).card = Nat.card {y // J .Tour [y, x.1]} := by
    intro x
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr
      { toFun := fun y => ⟨y.1.1, mem_inN.1 y.2⟩
        invFun := fun y => ⟨⟨y.1, (hdom _ _ y.2).1⟩, mem_inN.2 y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hTasym : ∀ x y, T x y → ¬ T y x := fun x y => hasym x.1 y.1
  have hTtot : ∀ x y, x ≠ y → T x y ∨ T y x := by
    intro x y hxy
    rcases htot x.1 y.1 x.2 y.2 with h1 | h1
    · exact absurd (Subtype.ext h1).symm hxy
    · exact h1
  set a := Nat.card {x // J .V1 [x]} with ha
  have hcardV : Fintype.card {x // J .V [x]} = a + 1 := by
    rw [← Nat.card_eq_fintype_card]; omega
  have hsq : ∑ x, (inN T x).card ^ 2 =
      ∑ i ∈ Finset.range (Fintype.card {x // J .V [x]}), i ^ 2 := by
    rw [hcardV]
    have hs6 := six_sum_sq a
    have hP : Nat.card {x // J .P2 [x]} = (a + 1) * a * (2 * a + 1) := by
      rw [hP2c, hP1c, hV2c, hV1c]; ring
    simp only [hin]
    rw [← hWc]
    generalize (a + 1) * a * (2 * a + 1) = X at hs6 hP
    omega
  have htrans := tournament_trans hTasym hTtot hsq
  obtain ⟨e, -, he⟩ := tournament_rank hTasym hTtot htrans
  have hMk : Fintype.card {x // J .V [x]} = k * k := by
    rw [← Nat.card_eq_fintype_card]; exact hVc
  exact
    { pos := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0] at hVc; omega
        · exact h0
      fin := hVf
      card := hVc
      sgFin := hSg.1
      sgCard := hSg.2
      dom := hdom
      rank := ⟨e.trans (finCongr hMk), fun x y =>
        (he x y).trans Iff.rfl⟩ }

end Ord

/-! ### The steps -/

section Step

open Classical

variable {β : Type} {J : LInterp voc β} {k : ℕ}

/-- The size of the step `δ`: `1` for `δ = false` and `k` for `δ = true`. -/
def stepD (k : ℕ) (δ : Bool) : ℕ := if δ then k else 1

theorem card_dS (hA : Finite {a // J .A [a]}) (hk : Nat.card {a // J .A [a]} = k)
    (ho : OrdData J k) (δ : Bool) :
    Finite {x // J (dS δ) [x]} ∧ Nat.card {x // J (dS δ) [x]} = stepD k δ := by
  cases δ
  · exact ⟨ho.sgFin, ho.sgCard⟩
  · exact ⟨hA, hk⟩

/-- The in-neighbourhood of `x` has `rank x` elements. -/
theorem card_In (ho : OrdData J k) (e : {x // J .V [x]} ≃ Fin (k * k))
    (he : ∀ x y : {x // J .V [x]}, J .Tour [x.1, y.1] ↔ e x < e y) (x : {x // J .V [x]}) :
    Finite {y // J .Tour [y, x.1]} ∧ Nat.card {y // J .Tour [y, x.1]} = e x := by
  have := ho.fin
  let inst : Fintype {x // J .V [x]} := Fintype.ofFinite _
  have e1 : {y // J .Tour [y, x.1]} ≃ {y : {x // J .V [x]} // (e y : ℕ) < e x} :=
    (subV (fun y hy => (ho.dom y x.1 hy).1)).trans
      (Equiv.subtypeEquivRight (fun y => he y x))
  refine ⟨fin_of_sub (fun y hy => (ho.dom y x.1 hy).1), ?_⟩
  rw [Nat.card_congr e1, natCard_eq_filter]
  exact card_val_lt e (le_of_lt (e x).2)

/-- The out-neighbourhood of `y` has `M - 1 - rank y` elements. -/
theorem card_Out (ho : OrdData J k) (e : {x // J .V [x]} ≃ Fin (k * k))
    (he : ∀ x y : {x // J .V [x]}, J .Tour [x.1, y.1] ↔ e x < e y) (y : {x // J .V [x]}) :
    Finite {x // J .Tour [y.1, x]} ∧ Nat.card {x // J .Tour [y.1, x]} = k * k - 1 - e y := by
  have := ho.fin
  let inst : Fintype {x // J .V [x]} := Fintype.ofFinite _
  have e1 : {x // J .Tour [y.1, x]} ≃ {x : {x // J .V [x]} // (e y : ℕ) < e x} :=
    (subV (fun x hx => (ho.dom y.1 x hx).2)).trans
      (Equiv.subtypeEquivRight (fun x => he y x))
  refine ⟨fin_of_sub (fun x hx => (ho.dom y.1 x hx).2), ?_⟩
  rw [Nat.card_congr e1, natCard_eq_filter]
  exact card_val_gt e (e y).2

/-- **The steps are sound**: `T δ` is the cyclic step `rank ↦ (rank + δ) mod M` on `V`. -/
theorem step_sound (hA : Finite {a // J .A [a]}) (hk : Nat.card {a // J .A [a]} = k)
    (ho : OrdData J k) (e : {x // J .V [x]} ≃ Fin (k * k))
    (he : ∀ x y : {x // J .V [x]}, J .Tour [x.1, y.1] ↔ e x < e y) (δ : Bool)
    (h : ∀ φ ∈ stepSys δ, φ.Holds J []) :
    (∀ x y, J (.T δ) [x, y] → J .V [x] ∧ J .V [y]) ∧
      ∀ x y : {x // J .V [x]},
        J (.T δ) [x.1, y.1] ↔ (e y : ℕ) = ((e x : ℕ) + stepD k δ) % (k * k) := by
  have := ho.fin
  let inst : Fintype {x // J .V [x]} := Fintype.ofFinite _
  have hM : 0 < k * k := Nat.mul_pos ho.pos ho.pos
  obtain ⟨hΔf, hΔc⟩ := card_dS hA hk ho δ
  have hDle : stepD k δ ≤ k * k := by
    cases δ
    · show 1 ≤ k * k; omega
    · show k ≤ k * k; exact Nat.le_mul_of_pos_left k ho.pos
  have hFdom := (holds_axFdom δ).1 (h _ (by simp [stepSys]))
  -- column sums
  have hcol : ∀ y : {x // J .V [x]},
      (Finset.univ.filter (fun x : {x // J .V [x]} => J (.F δ) [x.1, y.1])).card =
        k * k - 1 - e y := by
    have := holds_atV.1 (h (atV (tb δ) (giCol δ)) (by simp [stepSys]))
    intro y
    obtain ⟨eC⟩ : Nonempty ({x // J (.F δ) [x, y.1]} ≃ {x // J .Tour [y.1, x]}) := by
      have h2 := GI.sound (t := tb δ) (G := giCol δ) (ā := [y.1])
        ⟨rowOK_srel_bin rfl, rowOK_rel_bin rfl⟩ rfl (this y.1 y.2)
      simpa only [GI.Eqn, giCol, rowS, rowB, Sym.ar] using h2
    obtain ⟨hOf, hOc⟩ := card_Out ho e he y
    rw [← natCard_eq_filter, ← Nat.card_congr (subV (fun x hx => (hFdom x y.1 hx).1)),
      Nat.card_congr eC, hOc]
  -- row sums
  obtain ⟨ρ, hρ⟩ := exists_rot e hM (stepD k δ)
  have hrow : ∀ x : {x // J .V [x]},
      (Finset.univ.filter (fun y : {x // J .V [x]} => J (.F δ) [x.1, y.1])).card = ρ x := by
    intro x
    rw [hρ x, ← natCard_eq_filter, ← Nat.card_congr (subV (fun y hy => (hFdom x.1 y hy).2))]
    obtain ⟨hIf, hIc⟩ := card_In ho e he x
    have hex := (e x).2
    by_cases hG : J (.G δ) [x.1]
    · obtain ⟨hA', hB'⟩ := (holds_axWrap δ).1 (h _ (by simp [stepSys])) x.1 x.2 hG
      obtain ⟨eA⟩ : Nonempty ({y // J (.X δ) [x.1, y]} ≃
          {y // J (.F δ) [x.1, y]} ⊕ {y // J .V [y]}) := by
        have h2 := GI.sound (t := tb δ + 1) (G := giWrapA δ) (ā := [x.1])
          ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩ rfl hA'
        simpa only [GI.Eqn, giWrapA, rowB, rowU, Sym.ar] using h2
      obtain ⟨eB⟩ : Nonempty ({y // J (.X δ) [x.1, y]} ≃
          {y // J .Tour [y, x.1]} ⊕ {y // J (dS δ) [y]}) := by
        have h2 := GI.sound (t := tb δ + 2) (G := giWrapB δ) (ā := [x.1])
          ⟨rowOK_rel_bin rfl, rowOK_srel_bin rfl, rowOK_dlt δ 1⟩ rfl hB'
        simpa only [GI.Eqn, giWrapB, rowB, rowS, rowD, Sym.ar] using h2
      obtain ⟨hXf, hXc⟩ := card_of_sum eB
      have hFf := (fin_of_sum eA).1
      have hXc' := (card_of_sum eA).2
      rw [ho.card] at hXc'
      rw [hIc, hΔc] at hXc
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · obtain ⟨hC', z, hz, hnz⟩ := (holds_axNoWrap δ).1 (h _ (by simp [stepSys])) x.1 x.2 hG
      obtain ⟨eC⟩ : Nonempty ({y // J (.F δ) [x.1, y]} ≃
          {y // J .Tour [y, x.1]} ⊕ {y // J (dS δ) [y]}) := by
        have h2 := GI.sound (t := tb δ + 3) (G := giNoWrap δ) (ā := [x.1])
          ⟨rowOK_rel_bin rfl, rowOK_srel_bin rfl, rowOK_dlt δ 1⟩ rfl hC'
        simpa only [GI.Eqn, giNoWrap, rowB, rowS, rowD, Sym.ar] using h2
      obtain ⟨hFf, hFc⟩ := card_of_sum eC
      rw [hIc, hΔc] at hFc
      have hlt : Nat.card {y // J (.F δ) [x.1, y]} < k * k := by
        rw [← ho.card, Nat.card_congr (subV (fun y hy => (hFdom x.1 y hy).2))]
        exact Finite.card_subtype_lt (x := ⟨z, hz⟩) hnz
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  -- the Ferrers shape
  have hF := ferrers e ρ (fun x y => J (.F δ) [x.1, y.1]) hrow hcol
  -- the permutation
  have hb : IsBij (fun x => J .V [x]) (fun x => J .V [x]) (fun x y => J (.T δ) [x, y]) := by
    have := (bij_iff (J := J) (ā := []) (p := 0) (U := .rel .V) (V := .rel .V) (R := Sym.T δ) rfl
      (rowOK_rel_un rfl 0) (rowOK_rel_un rfl 0) rfl).1
      (fun φ hφ => h φ (by simp [stepSys, hφ]))
    simpa only [rowU, Sym.ar, List.nil_append] using this
  have hdisj := (holds_axTdisj δ).1 (h _ (by simp [stepSys]))
  have hτ : ∀ x, (ρ x : ℕ) ≤ e (hb.equiv x) := by
    intro x
    have h1 := hdisj _ _ (hb.equiv_spec x)
    have h2 := hF x (hb.equiv x)
    rw [h2] at h1
    omega
  have hshift := perm_shift e ρ hb.equiv hτ
  refine ⟨hb.sub, fun x y => ?_⟩
  rw [← hρ x]
  constructor
  · intro hT
    have hy : hb.equiv x = y := Subtype.ext (hb.fn _ _ _ (hb.equiv_spec x) hT)
    rw [← hy, hshift x]
  · intro hy
    have : hb.equiv x = y := e.injective (Fin.ext (by rw [hshift x, hy]))
    rw [← this]
    exact hb.equiv_spec x

/-! ### Division with remainder -/

/-- **The division is sound**: `Z(x,·)` is nonempty iff `rank x mod k < k - 1`, and `Z2(x,·)` is
nonempty iff `rank x / k < k - 1`. -/
theorem div_sound (hA : Finite {a // J .A [a]}) (hk : Nat.card {a // J .A [a]} = k)
    (ho : OrdData J k) (e : {x // J .V [x]} ≃ Fin (k * k))
    (he : ∀ x y : {x // J .V [x]}, J .Tour [x.1, y.1] ↔ e x < e y)
    (h : ∀ φ ∈ divSys, φ.Holds J []) (x : {x // J .V [x]}) :
    ((∃ z, J .Z [x.1, z]) ↔ (e x : ℕ) % k < k - 1) ∧
      ((∃ z, J .Z2 [x.1, z]) ↔ (e x : ℕ) / k < k - 1) := by
  have gi : ∀ (t : ℕ) (G : GI), G.OK → G.depth = 1 → atV t G ∈ divSys → G.Eqn J [x.1] :=
    fun t G hok hd hm => GI.sound hok (by rw [hd]; rfl) (holds_atV.1 (h _ hm) x.1 x.2)
  obtain ⟨eY⟩ : Nonempty ({y // J .Y [x.1, y]} ≃ {y // J .Q [x.1, y]} × {a // J .A [a]}) := by
    have := gi 30 giY ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩ rfl
      (by simp [divSys])
    simpa only [GI.Eqn, giY, rowB, rowU, Sym.ar] using this
  obtain ⟨eIn⟩ : Nonempty ({y // J .Tour [y, x.1]} ≃ {y // J .Y [x.1, y]} ⊕ {y // J .R [x.1, y]}) := by
    have := gi 31 giIn ⟨rowOK_srel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_bin rfl⟩ rfl
      (by simp [divSys])
    simpa only [GI.Eqn, giIn, rowB, rowS, Sym.ar] using this
  obtain ⟨eR1⟩ : Nonempty ({a // J .A [a]} ≃ {y // J .R1 [x.1, y]} ⊕ {y // J .Z [x.1, y]}) := by
    have := gi 32 giR1 ⟨rowOK_rel_un rfl 1, rowOK_rel_bin rfl, rowOK_rel_bin rfl⟩ rfl
      (by simp [divSys])
    simpa only [GI.Eqn, giR1, rowB, rowU, Sym.ar] using this
  obtain ⟨eR⟩ : Nonempty ({y // J .R1 [x.1, y]} ≃ {y // J .R [x.1, y]} ⊕ {a // J .Sg [a]}) := by
    have := gi 33 giR ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩ rfl
      (by simp [divSys])
    simpa only [GI.Eqn, giR, rowB, rowU, Sym.ar] using this
  obtain ⟨eQ1⟩ : Nonempty ({a // J .A [a]} ≃ {y // J .Q1 [x.1, y]} ⊕ {y // J .Z2 [x.1, y]}) := by
    have := gi 34 giQ1 ⟨rowOK_rel_un rfl 1, rowOK_rel_bin rfl, rowOK_rel_bin rfl⟩ rfl
      (by simp [divSys])
    simpa only [GI.Eqn, giQ1, rowB, rowU, Sym.ar] using this
  obtain ⟨eQ⟩ : Nonempty ({y // J .Q1 [x.1, y]} ≃ {y // J .Q [x.1, y]} ⊕ {a // J .Sg [a]}) := by
    have := gi 35 giQ ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩ rfl
      (by simp [divSys])
    simpa only [GI.Eqn, giQ, rowB, rowU, Sym.ar] using this
  have := ho.sgFin
  obtain ⟨hIf, hIc⟩ := card_In ho e he x
  obtain ⟨hYf, hRf⟩ := fin_of_sum eIn
  have hInC := (card_of_sum eIn).2
  obtain ⟨hR1f, hZf⟩ := fin_of_sum eR1
  have hAc := (card_of_sum eR1).2
  have hR1c := (card_of_sum eR).2
  obtain ⟨hQ1f, hZ2f⟩ := fin_of_sum eQ1
  have hAc2 := (card_of_sum eQ1).2
  obtain ⟨hQf, -⟩ := fin_of_sum eQ
  have hQ1c := (card_of_sum eQ).2
  have hYc := (card_of_prod eY).2
  rw [hk] at hAc hAc2 hYc
  rw [ho.sgCard] at hR1c hQ1c
  rw [hIc] at hInC
  have hpos := ho.pos
  -- `rank x = q k + r` with `r, q < k`
  have hu : (e x : ℕ) / k = Nat.card {y // J .Q [x.1, y]} ∧
      (e x : ℕ) % k = Nat.card {y // J .R [x.1, y]} := by
    refine (Nat.div_mod_unique hpos).2 ⟨?_, by omega⟩
    rw [hInC, hYc, Nat.mul_comm]; omega
  have hZ : (∃ z, J .Z [x.1, z]) ↔ 0 < Nat.card {z // J .Z [x.1, z]} := by
    rw [Finite.card_pos_iff]; exact nonempty_subtype.symm
  have hZ2 : (∃ z, J .Z2 [x.1, z]) ↔ 0 < Nat.card {z // J .Z2 [x.1, z]} := by
    rw [Finite.card_pos_iff]; exact nonempty_subtype.symm
  rw [hu.1, hu.2, hZ, hZ2]
  omega

/-! ### The grid -/

theorem hor_arith {k n n' : ℕ} (hk : 0 < k) (hn : n < k * k) (hn' : n' < k * k) :
    (n' = (n + 1) % (k * k) ∧ n % k < k - 1) ↔ (n' % k = n % k + 1 ∧ n' / k = n / k) := by
  have hd := Nat.div_add_mod n k
  have hd' := Nat.div_add_mod n' k
  have hr := Nat.mod_lt n hk
  have hr' := Nat.mod_lt n' hk
  constructor
  · rintro ⟨h1, h2⟩
    have hu : (n + 1) / k = n / k ∧ (n + 1) % k = n % k + 1 :=
      (Nat.div_mod_unique hk).2 ⟨by omega, by omega⟩
    have hlt : n + 1 < k * k := by
      rcases Nat.lt_or_ge (n + 1) (k * k) with h | h
      · exact h
      · have h3 : n + 1 = k * k := by omega
        rw [h3, Nat.mul_mod_right] at hu
        omega
    rw [Nat.mod_eq_of_lt hlt] at h1
    subst h1
    exact ⟨hu.2, hu.1⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at hd'
    have h3 : n' = n + 1 := by omega
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    exact h3

theorem ver_arith {k n n' : ℕ} (hk : 0 < k) (_hn : n < k * k) (hn' : n' < k * k) :
    (n' = (n + k) % (k * k) ∧ n / k < k - 1) ↔ (n' % k = n % k ∧ n' / k = n / k + 1) := by
  have hd := Nat.div_add_mod n k
  have hd' := Nat.div_add_mod n' k
  have hr := Nat.mod_lt n hk
  constructor
  · rintro ⟨h1, h2⟩
    have hu : (n + k) / k = n / k + 1 ∧ (n + k) % k = n % k :=
      (Nat.div_mod_unique hk).2 ⟨by rw [Nat.mul_add]; omega, hr⟩
    have hlt : n + k < k * k := by
      have h3 : k * (n / k + 2) ≤ k * k := Nat.mul_le_mul_left k (by omega)
      rw [Nat.mul_add] at h3
      omega
    rw [Nat.mod_eq_of_lt hlt] at h1
    subst h1
    exact ⟨hu.2, hu.1⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, Nat.mul_add] at hd'
    have h3 : n' = n + k := by omega
    have hq : n' / k < k := (Nat.div_lt_iff_lt_mul hk).2 hn'
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    exact h3

end Step

section Grid

variable {β : Type} {J : LInterp voc β} {k : ℕ}

/-- The grid structure on `V` given by a coordinate map `π : V ≃ Fin k × Fin k`
(column, row): `Hor` steps from `(i, j)` to `(i + 1, j)` and `Ver` from `(i, j)` to `(i, j + 1)`,
and there are no other `Hor` or `Ver` edges. -/
structure GridOn (J : LInterp voc β) (k : ℕ) (π : {x // J .V [x]} ≃ Fin k × Fin k) : Prop where
  hor : ∀ x y : {x // J .V [x]},
    J .Hor [x.1, y.1] ↔ ((π y).1 : ℕ) = (π x).1 + 1 ∧ (π y).2 = (π x).2
  ver : ∀ x y : {x // J .V [x]},
    J .Ver [x.1, y.1] ↔ (π y).1 = (π x).1 ∧ ((π y).2 : ℕ) = (π x).2 + 1
  horV : ∀ x y, J .Hor [x, y] → J .V [x] ∧ J .V [y]
  verV : ∀ x y, J .Ver [x, y] → J .V [x] ∧ J .V [y]

/-- `V` is a `k × k` grid with horizontal steps `Hor` and vertical steps `Ver`. -/
def IsGrid (J : LInterp voc β) (k : ℕ) : Prop :=
  ∃ π : {x // J .V [x]} ≃ Fin k × Fin k, GridOn J k π

/-- **Lemma `alg:lem:grid`, soundness.** In every structure, finite or infinite, in which the unary
set `A` is finite of size `k` and `gridSys` holds, `V` is a `k × k` grid with the horizontal steps
`Hor` and the vertical steps `Ver`. -/
theorem grid_sound (hA : Finite {a // J .A [a]}) (hk : Nat.card {a // J .A [a]} = k)
    (h : ∀ φ ∈ gridSys, φ.Holds J []) : IsGrid J k := by
  have ho := ord_sound hA hk (fun φ hφ => h φ (by simp [gridSys, hφ]))
  obtain ⟨e, he⟩ := ho.rank
  obtain ⟨hT0dom, hT0⟩ := step_sound hA hk ho e he false
    (fun φ hφ => h φ (by simp [gridSys, hφ]))
  obtain ⟨hT1dom, hT1⟩ := step_sound hA hk ho e he true
    (fun φ hφ => h φ (by simp [gridSys, hφ]))
  have hdiv := div_sound hA hk ho e he (fun φ hφ => h φ (by simp [gridSys, hφ]))
  have hHor := holds_axHor.1 (h axHor (by simp [gridSys]))
  have hVer := holds_axVer.1 (h axVer (by simp [gridSys]))
  let π : {x // J .V [x]} ≃ Fin k × Fin k :=
    (e.trans finProdFinEquiv.symm).trans (Equiv.prodComm _ _)
  have hπ1 : ∀ x, ((π x).1 : ℕ) = (e x : ℕ) % k := fun x => by
    simp [π, finProdFinEquiv]
  have hπ2 : ∀ x, ((π x).2 : ℕ) = (e x : ℕ) / k := fun x => by
    simp [π, finProdFinEquiv]
  refine ⟨π, ⟨fun x y => ?_, fun x y => ?_, fun x y hxy => ?_, fun x y hxy => ?_⟩⟩
  · rw [hHor, hT0 x y, (hdiv x).1, Fin.ext_iff, hπ1, hπ1, hπ2, hπ2]
    exact hor_arith ho.pos (e x).2 (e y).2
  · rw [hVer, hT1 x y, (hdiv x).2, Fin.ext_iff, hπ1, hπ1, hπ2, hπ2]
    exact ver_arith ho.pos (e x).2 (e y).2
  · exact hT0dom x y ((hHor x y).1 hxy).1
  · exact hT1dom x y ((hVer x y).1 hxy).1

end Grid
end AlgLower

end OpenProblems
