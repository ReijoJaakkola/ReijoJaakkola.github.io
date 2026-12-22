import OpenProblems.AlgLower.Inst
import OpenProblems.AlgLower.Comb

/-!
# The system of Lemma `alg:lem:grid`

The fixed system `gridSys` makes the new unary sort `V` a grid of side `k`, given a unary set
`A` of size `k`. It follows the proof of Lemma `alg:lem:grid` in the manuscript:

* **order part** (`ordSys`): `|V| = |A|² = M`; a tournament `Tour` on `V`; the size of `W` is
  `∑ d_x²` (`W` carries a total map `g` to `V` whose fiber over `x` is matched to `In(x)²`, where
  `In(x)` is the in-neighbourhood of `x`); equation (2) `6 |W| = M(M-1)(2M-1)`, through the
  auxiliary sorts `Sg` (one element), `V1 = M - 1`, `V2 = 2M - 1`, `P1 = M · V1`,
  `P2 = P1 · V2`, `W2 = 2W`, `W3 = 3W`, `W6 = 6W` and a matching `W6 ≃ P2`;
* **step part** (`stepSys δ`, `δ = false` for the step `1` and `δ = true` for the step `k`):
  `F δ ⊆ V²` with column sums `M - 1 - d_y` (a matching of the column with the out-neighbourhood)
  and row sums `(d_x + δ) mod M`, by the two cases of the flag `G δ`: if `G δ (x)` then
  `|X(x,·)| = |F(x,·)| + M = d_x + δ`, otherwise `|F(x,·)| = d_x + δ` and some `y ∈ V` is not
  in the row; a permutation `T δ` of `V` disjoint from `F δ`;
* **division** (`divSys`): `d_x = k q_x + r_x` with `|Q(x,·)| = q_x`, `|R(x,·)| = r_x`,
  `|Z(x,·)| = k - 1 - r_x` and `|Z2(x,·)| = k - 1 - q_x`;
* **steps** (`axHor`, `axVer`): `Hor = T false` where `Z(x,·)` is nonempty (`r_x < k - 1`), and
  `Ver = T true` where `Z2(x,·)` is nonempty (`q_x < k - 1`).

Every gadget is a `GI` instance with its own private tag. The private tags of the grid are
`10`–`35`.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

/-- A gadget instance at every element `x₀` of `V`. -/
def atV (t : ℕ) (G : GI) : Fm voc := .all (.imp (ra .V 0) (.conj (G.fms t)))

/-! ### Order part -/

/-- `V ≃ A × A`. -/
def giVAA : GI := .prod 0 (.rel .V) (.rel .A) (.rel .A)
/-- `Tour ⊆ V × V`. -/
def axTourDom : Fm voc := .all (.all (.imp (ra .Tour 1) (.and (ra .V 0) (ra .V 1))))
/-- `Tour` is asymmetric. -/
def axTourAsym : Fm voc := .all (.all (.imp (ra .Tour 1) (.neg (rs .Tour 1))))
/-- `Tour` is total on `V`. -/
def axTourTot : Fm voc :=
  .all (.all (.imp (.and (ra .V 0) (ra .V 1)) (.or (eqa 0 1) (.or (ra .Tour 1) (rs .Tour 1)))))
/-- `V ≃ V1 ⊕ Sg`. -/
def giV1 : GI := .sum 0 (.rel .V) (.rel .V1) (.rel .Sg)
/-- `V2 ≃ V ⊕ V1`. -/
def giV2 : GI := .sum 0 (.rel .V2) (.rel .V) (.rel .V1)
/-- `P1 ≃ V × V1`. -/
def giP1 : GI := .prod 0 (.rel .P1) (.rel .V) (.rel .V1)
/-- `P2 ≃ P1 × V2`. -/
def giP2 : GI := .prod 0 (.rel .P2) (.rel .P1) (.rel .V2)
/-- `g ⊆ W × V`. -/
def axGdom : Fm voc := .all (.all (.imp (ra .g 1) (.and (ra .W 0) (ra .V 1))))
/-- `g` is total on `W`. -/
def axGtot : Fm voc := .all (.imp (ra .W 0) (.ex (ra .g 1)))
/-- `g` is functional. -/
def axGfun : Fm voc := .all (.all (.all (.imp (.and (ra .g 1) (ra .g 2)) (eqa 1 2))))
/-- In the section of `x ∈ V`: the fiber of `g` over `x` is `In(x) × In(x)`. -/
def giSq : GI := .prod 1 (.srel .g) (.srel .Tour) (.srel .Tour)
/-- `W2 ≃ W ⊕ W`. -/
def giW2 : GI := .sum 0 (.rel .W2) (.rel .W) (.rel .W)
/-- `W3 ≃ W2 ⊕ W`. -/
def giW3 : GI := .sum 0 (.rel .W3) (.rel .W2) (.rel .W)
/-- `W6 ≃ W3 ⊕ W3`. -/
def giW6 : GI := .sum 0 (.rel .W6) (.rel .W3) (.rel .W3)
/-- `W6 ≃ P2`: equation (2). -/
def giEq2 : GI := .bij 0 (.rel .W6) (.rel .P2)

/-- The order part of the grid system. -/
def ordSys : List (Fm voc) :=
  giVAA.fms 10 ++ [axTourDom, axTourAsym, axTourTot, one 0 (.rel .Sg)] ++ giV1.fms 11 ++
    giV2.fms 12 ++ giP1.fms 13 ++ giP2.fms 14 ++ [axGdom, axGtot, axGfun, atV 15 giSq] ++
    giW2.fms 16 ++ giW3.fms 17 ++ giW6.fms 18 ++ giEq2.fms 19

/-! ### Step part -/

/-- The set `Δ` of size `δ`: `Sg` for the step `1` and `A` for the step `k`. -/
def dlt (δ : Bool) : Base voc := if δ then .rel .A else .rel .Sg

/-- The first private tag of the step `δ`. -/
def tb (δ : Bool) : ℕ := if δ then 25 else 20

/-- `F δ ⊆ V × V`. -/
def axFdom (δ : Bool) : Fm voc := .all (.all (.imp (ra (.F δ) 1) (.and (ra .V 0) (ra .V 1))))
/-- Column sums: in the section of `y ∈ V`, the column of `F δ` is matched to the
out-neighbourhood of `y`. -/
def giCol (δ : Bool) : GI := .bij 1 (.srel (.F δ)) (.rel .Tour)
/-- Wrap case: `X(x,·) ≃ F(x,·) ⊕ V`. -/
def giWrapA (δ : Bool) : GI := .sum 1 (.rel (.X δ)) (.rel (.F δ)) (.rel .V)
/-- Wrap case: `X(x,·) ≃ In(x) ⊕ Δ`. -/
def giWrapB (δ : Bool) : GI := .sum 1 (.rel (.X δ)) (.srel .Tour) (dlt δ)
/-- No wrap: `F(x,·) ≃ In(x) ⊕ Δ`. -/
def giNoWrap (δ : Bool) : GI := .sum 1 (.rel (.F δ)) (.srel .Tour) (dlt δ)

/-- Row sums in the wrap case `G δ (x)`. -/
def axWrap (δ : Bool) : Fm voc :=
  .all (.imp (.and (ra .V 0) (ra (.G δ) 0))
    (.conj ((giWrapA δ).fms (tb δ + 1) ++ (giWrapB δ).fms (tb δ + 2))))

/-- Row sums in the case `¬ G δ (x)`: the row is `In(x) + Δ` and misses some `y ∈ V`. -/
def axNoWrap (δ : Bool) : Fm voc :=
  .all (.imp (.and (ra .V 0) (.neg (ra (.G δ) 0)))
    (.and (.conj ((giNoWrap δ).fms (tb δ + 3))) (.ex (.and (ra .V 1) (.neg (ra (.F δ) 1))))))

/-- `T δ` is disjoint from `F δ`. -/
def axTdisj (δ : Bool) : Fm voc := .all (.all (.imp (ra (.T δ) 1) (.neg (ra (.F δ) 1))))

/-- The step part for `δ`; `T δ` is a permutation of `V` (a matching of `V` with itself). -/
def stepSys (δ : Bool) : List (Fm voc) :=
  [axFdom δ, atV (tb δ) (giCol δ), axWrap δ, axNoWrap δ, axTdisj δ] ++
    bij (σ := voc) 0 (.rel .V) (.rel .V) (.T δ)

/-! ### Division and steps -/

/-- `Y(x,·) ≃ Q(x,·) × A`. -/
def giY : GI := .prod 1 (.rel .Y) (.rel .Q) (.rel .A)
/-- `In(x) ≃ Y(x,·) ⊕ R(x,·)`. -/
def giIn : GI := .sum 1 (.srel .Tour) (.rel .Y) (.rel .R)
/-- `A ≃ R1(x,·) ⊕ Z(x,·)`. -/
def giR1 : GI := .sum 1 (.rel .A) (.rel .R1) (.rel .Z)
/-- `R1(x,·) ≃ R(x,·) ⊕ Sg`. -/
def giR : GI := .sum 1 (.rel .R1) (.rel .R) (.rel .Sg)
/-- `A ≃ Q1(x,·) ⊕ Z2(x,·)`. -/
def giQ1 : GI := .sum 1 (.rel .A) (.rel .Q1) (.rel .Z2)
/-- `Q1(x,·) ≃ Q(x,·) ⊕ Sg`. -/
def giQ : GI := .sum 1 (.rel .Q1) (.rel .Q) (.rel .Sg)

/-- The division `d_x = k q_x + r_x` at every `x ∈ V`. -/
def divSys : List (Fm voc) :=
  [atV 30 giY, atV 31 giIn, atV 32 giR1, atV 33 giR, atV 34 giQ1, atV 35 giQ]

/-- Horizontal steps: `T false` where `r_x < k - 1`. -/
def axHor : Fm voc := .all (.all (.iff (ra .Hor 1) (.and (ra (.T false) 1) (.ex (ra .Z 2)))))

/-- Vertical steps: `T true` where `q_x < k - 1`. -/
def axVer : Fm voc := .all (.all (.iff (ra .Ver 1) (.and (ra (.T true) 1) (.ex (ra .Z2 2)))))

/-- **The system of Lemma `alg:lem:grid`.** It does not depend on `k`. -/
def gridSys : List (Fm voc) :=
  ordSys ++ stepSys false ++ stepSys true ++ divSys ++ [axHor, axVer]

/-! ### Scoping and size -/

theorem rowOK_rel_un {s : Sym} (hs : s.ar = 1) (p : ℕ) : RowOK p (Base.rel s : Base voc) :=
  ⟨show 1 ≤ s.ar by omega, show s.ar ≤ p + 1 by omega⟩

theorem rowOK_rel_bin {s : Sym} (hs : s.ar = 2) : RowOK 1 (Base.rel s : Base voc) :=
  ⟨show 1 ≤ s.ar by omega, show s.ar ≤ 1 + 1 by omega⟩

theorem rowOK_srel_bin {s : Sym} (hs : s.ar = 2) : RowOK 1 (Base.srel s : Base voc) :=
  ⟨show 2 ≤ s.ar by omega, show s.ar ≤ 1 + 1 by omega⟩

theorem rowOK_dlt (δ : Bool) (p : ℕ) : RowOK p (dlt δ) := by
  cases δ
  · exact rowOK_rel_un rfl p
  · exact rowOK_rel_un rfl p

theorem atV_scoped {t : ℕ} {G : GI} (hok : G.OK) (hd : G.depth = 1) : (atV t G).Scoped 5 0 := by
  simp only [atV, scoped_all, scoped_imp, scoped_conj]
  refine ⟨by simp [Sym.ar], by omega, ?_⟩
  have := GI.fms_scoped (t := t) hok (N := 5) (by omega)
  rwa [hd] at this

theorem gi0_scoped {t : ℕ} {G : GI} (hok : G.OK) (hd : G.depth = 0) :
    ∀ φ ∈ G.fms t, φ.Scoped 5 0 := by
  have := GI.fms_scoped (t := t) hok (N := 5) (by omega)
  rwa [hd] at this

theorem ordSys_scoped : ∀ φ ∈ ordSys, φ.Scoped 5 0 := by
  have u0 : ∀ s : Sym, s.ar = 1 → RowOK 0 (Base.rel s : Base voc) := fun s hs => rowOK_rel_un hs 0
  intro φ hφ
  simp only [ordSys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact gi0_scoped (G := giVAA) (t := 10) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl φ h
  · rcases h with rfl | rfl | rfl | rfl
    · simp [axTourDom, Sym.ar]
    · simp [axTourAsym, Sym.ar]
    · simp [axTourTot, Sym.ar]
    · exact one_scoped (rowOK_rel_un rfl 0) (by omega)
  · exact gi0_scoped (G := giV1) (t := 11) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl φ h
  · exact gi0_scoped (G := giV2) (t := 12) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl φ h
  · exact gi0_scoped (G := giP1) (t := 13) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl φ h
  · exact gi0_scoped (G := giP2) (t := 14) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl φ h
  · rcases h with rfl | rfl | rfl | rfl
    · simp [axGdom, Sym.ar]
    · simp [axGtot, Sym.ar]
    · simp [axGfun, Sym.ar]
    · exact atV_scoped (G := giSq) ⟨rowOK_srel_bin rfl, rowOK_srel_bin rfl, rowOK_srel_bin rfl⟩
        rfl
  · exact gi0_scoped (G := giW2) (t := 16) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl φ h
  · exact gi0_scoped (G := giW3) (t := 17) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl φ h
  · exact gi0_scoped (G := giW6) (t := 18) ⟨u0 _ rfl, u0 _ rfl, u0 _ rfl⟩ rfl φ h
  · exact gi0_scoped (G := giEq2) (t := 19) ⟨u0 _ rfl, u0 _ rfl⟩ rfl φ h
theorem stepSys_scoped (δ : Bool) : ∀ φ ∈ stepSys δ, φ.Scoped 5 0 := by
  intro φ hφ
  simp only [stepSys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (rfl | rfl | rfl | rfl | rfl) | h
  · simp [axFdom, Sym.ar]
  · exact atV_scoped (G := giCol δ) ⟨rowOK_srel_bin rfl, rowOK_rel_bin rfl⟩ rfl
  · simp only [axWrap, scoped_all, scoped_imp, scoped_and, scoped_conj, List.mem_append]
    refine ⟨⟨by simp [Sym.ar], by simp [Sym.ar]⟩, by omega, ?_⟩
    rintro ψ (hψ | hψ)
    · exact GI.fms_scoped (G := giWrapA δ)
        ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩ (by simp [giWrapA, GI.depth])
        ψ hψ
    · exact GI.fms_scoped (G := giWrapB δ)
        ⟨rowOK_rel_bin rfl, rowOK_srel_bin rfl, rowOK_dlt δ 1⟩ (by simp [giWrapB, GI.depth])
        ψ hψ
  · simp only [axNoWrap, scoped_all, scoped_imp, scoped_and, scoped_conj, scoped_neg, scoped_ex]
    refine ⟨⟨by simp [Sym.ar], by simp [Sym.ar]⟩, ⟨by omega, ?_⟩, by simp [Sym.ar],
      by simp [Sym.ar]⟩
    exact GI.fms_scoped (G := giNoWrap δ)
      ⟨rowOK_rel_bin rfl, rowOK_srel_bin rfl, rowOK_dlt δ 1⟩ (by simp [giNoWrap, GI.depth])
  · simp [axTdisj, Sym.ar]
  · exact bij_scoped (σ := voc) (U := .rel Sym.V) (V := .rel Sym.V) (R := Sym.T δ)
      (rowOK_rel_un rfl 0) (rowOK_rel_un rfl 0) rfl (by omega) φ h

theorem divSys_scoped : ∀ φ ∈ divSys, φ.Scoped 5 0 := by
  intro φ hφ
  simp only [divSys, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact atV_scoped (G := giY) ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩ rfl
  · exact atV_scoped (G := giIn) ⟨rowOK_srel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_bin rfl⟩ rfl
  · exact atV_scoped (G := giR1) ⟨rowOK_rel_un rfl 1, rowOK_rel_bin rfl, rowOK_rel_bin rfl⟩ rfl
  · exact atV_scoped (G := giR) ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩ rfl
  · exact atV_scoped (G := giQ1) ⟨rowOK_rel_un rfl 1, rowOK_rel_bin rfl, rowOK_rel_bin rfl⟩ rfl
  · exact atV_scoped (G := giQ) ⟨rowOK_rel_bin rfl, rowOK_rel_bin rfl, rowOK_rel_un rfl 1⟩ rfl

/-- Every formula of `gridSys` is closed and uses at most five variables. -/
theorem gridSys_scoped : ∀ φ ∈ gridSys, φ.Scoped 5 0 := by
  intro φ hφ
  simp only [gridSys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (((h | h) | h) | h) | (rfl | rfl)
  · exact ordSys_scoped φ h
  · exact stepSys_scoped false φ h
  · exact stepSys_scoped true φ h
  · exact divSys_scoped φ h
  · simp [axHor, Sym.ar]
  · simp [axVer, Sym.ar]

theorem size_atV (t : ℕ) (G : GI) : (atV t G).size ≤ 200 := by
  have h1 := G.fsize_le t
  have h2 := G.length_le t
  simp only [atV, Fm.all, Fm.imp, Fm.size, size_conj]
  omega

/-- `gridSys` has constant size. -/
theorem fsize_gridSys : fsize gridSys ≤ 20000 := by
  have hs : ∀ (G : GI) (t : ℕ), fsize (G.fms t) ≤ 157 := GI.fsize_le
  have ha : ∀ (t : ℕ) (G : GI), (atV t G).size ≤ 200 := size_atV
  have hw : ∀ δ : Bool, (axWrap δ).size ≤ 400 := by
    intro δ
    have h1 := hs (giWrapA δ) (tb δ + 1)
    have h2 := hs (giWrapB δ) (tb δ + 2)
    have h3 := (giWrapA δ).length_le (tb δ + 1)
    have h4 := (giWrapB δ).length_le (tb δ + 2)
    simp only [axWrap, Fm.all, Fm.imp, Fm.size, size_conj, fsize_append, List.length_append]
    omega
  have hn : ∀ δ : Bool, (axNoWrap δ).size ≤ 300 := by
    intro δ
    have h1 := hs (giNoWrap δ) (tb δ + 3)
    have h2 := (giNoWrap δ).length_le (tb δ + 3)
    simp only [axNoWrap, Fm.all, Fm.imp, Fm.size, size_conj]
    omega
  have hst : ∀ δ : Bool, fsize (stepSys δ) ≤ 1200 := by
    intro δ
    have h1 := ha (tb δ) (giCol δ)
    have h2 := hw δ
    have h3 := hn δ
    simp only [stepSys, fsize_append, fsize_cons, fsize_nil, fsize_bij]
    simp only [axFdom, axTdisj, Fm.all, Fm.imp, Fm.size]
    omega
  have hord : fsize ordSys ≤ 5000 := by
    have := hs giVAA 10
    have := hs giV1 11
    have := hs giV2 12
    have := hs giP1 13
    have := hs giP2 14
    have := ha 15 giSq
    have := hs giW2 16
    have := hs giW3 17
    have := hs giW6 18
    have := hs giEq2 19
    simp only [ordSys, fsize_append, fsize_cons, fsize_nil, size_one]
    simp only [axTourDom, axTourAsym, axTourTot, axGdom, axGtot, axGfun, Fm.all, Fm.imp, Fm.or,
      Fm.size]
    omega
  have hdiv : fsize divSys ≤ 1200 := by
    have := ha 30 giY
    have := ha 31 giIn
    have := ha 32 giR1
    have := ha 33 giR
    have := ha 34 giQ1
    have := ha 35 giQ
    simp only [divSys, fsize_cons, fsize_nil]
    omega
  have h1 := hst false
  have h2 := hst true
  simp only [gridSys, fsize_append, fsize_cons, fsize_nil]
  simp only [axHor, axVer, Fm.all, Fm.iff, Fm.imp, Fm.size]
  omega

/-! ### Symbols -/

/-- The symbols of the grid construction (other than its input `A`). -/
def IsGridSym : Sym → Prop
  | .V | .Tour | .W | .g | .Sg | .V1 | .V2 | .P1 | .P2 | .W2 | .W3 | .W6 => True
  | .F _ | .G _ | .X _ | .T _ => True
  | .Q | .R | .Y | .R1 | .Z | .Q1 | .Z2 | .Hor | .Ver => True
  | .pr t _ _ => 10 ≤ t ∧ t < 40
  | _ => False

/-- The symbols of `gridSys`: grid symbols and the input `A`. -/
def GridIn (s : Sym) : Prop := IsGridSym s ∨ s = .A

theorem gi_symIn {t : ℕ} {G : GI} (hG : G.RowsIn GridIn) (h1 : 10 ≤ t) (h2 : t < 40) :
    ∀ φ ∈ G.fms t, φ.SymIn GridIn :=
  GI.symIn hG (fun _ _ => Or.inl ⟨h1, h2⟩)

theorem atV_symIn {t : ℕ} {G : GI} (hG : G.RowsIn GridIn) (h1 : 10 ≤ t) (h2 : t < 40) :
    (atV t G).SymIn GridIn := by
  simp only [atV, symIn_all, symIn_imp, symIn_atom, symIn_rel, symIn_conj]
  exact ⟨Or.inl trivial, gi_symIn hG h1 h2⟩

theorem dlt_symIn (δ : Bool) : (dlt δ).SymIn GridIn := by
  cases δ
  · exact Or.inl trivial
  · exact Or.inr rfl

theorem tb_bounds (δ : Bool) : 20 ≤ tb δ ∧ tb δ ≤ 25 := by cases δ <;> simp [tb]

theorem ordSys_symIn : ∀ φ ∈ ordSys, φ.SymIn GridIn := by
  intro φ hφ
  simp only [ordSys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact gi_symIn (G := giVAA) ⟨Or.inl trivial, Or.inr rfl, Or.inr rfl⟩ (by omega) (by omega)
      φ h
  · rcases h with rfl | rfl | rfl | rfl
    · simp [axTourDom, GridIn, IsGridSym]
    · simp [axTourAsym, GridIn, IsGridSym]
    · simp [axTourTot, GridIn, IsGridSym]
    · exact one_symIn (Or.inl trivial)
  · exact gi_symIn (G := giV1) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega) φ h
  · exact gi_symIn (G := giV2) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega) φ h
  · exact gi_symIn (G := giP1) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega) φ h
  · exact gi_symIn (G := giP2) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega) φ h
  · rcases h with rfl | rfl | rfl | rfl
    · simp [axGdom, GridIn, IsGridSym]
    · simp [axGtot, GridIn, IsGridSym]
    · simp [axGfun, GridIn, IsGridSym]
    · exact atV_symIn (G := giSq) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
        (by omega)
  · exact gi_symIn (G := giW2) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega) φ h
  · exact gi_symIn (G := giW3) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega) φ h
  · exact gi_symIn (G := giW6) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega) φ h
  · exact gi_symIn (G := giEq2) ⟨Or.inl trivial, Or.inl trivial⟩ (by omega) (by omega) φ h

theorem stepSys_symIn (δ : Bool) : ∀ φ ∈ stepSys δ, φ.SymIn GridIn := by
  have hb := tb_bounds δ
  intro φ hφ
  simp only [stepSys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (rfl | rfl | rfl | rfl | rfl) | h
  · simp [axFdom, GridIn, IsGridSym]
  · exact atV_symIn (G := giCol δ) ⟨Or.inl trivial, Or.inl trivial⟩ (by omega) (by omega)
  · simp only [axWrap, symIn_all, symIn_imp, symIn_and, symIn_atom, symIn_rel, symIn_conj,
      List.mem_append]
    refine ⟨⟨Or.inl trivial, Or.inl trivial⟩, ?_⟩
    rintro ψ (hψ | hψ)
    · exact gi_symIn (G := giWrapA δ) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩
        (by omega) (by omega) ψ hψ
    · exact gi_symIn (G := giWrapB δ) ⟨Or.inl trivial, Or.inl trivial, dlt_symIn δ⟩
        (by omega) (by omega) ψ hψ
  · simp only [axNoWrap, symIn_all, symIn_imp, symIn_and, symIn_atom, symIn_rel, symIn_conj,
      symIn_neg, symIn_ex]
    exact ⟨⟨Or.inl trivial, Or.inl trivial⟩, gi_symIn (G := giNoWrap δ)
      ⟨Or.inl trivial, Or.inl trivial, dlt_symIn δ⟩ (by omega) (by omega),
      Or.inl trivial, Or.inl trivial⟩
  · simp [axTdisj, GridIn, IsGridSym]
  · exact bij_symIn (σ := voc) (P := GridIn) (U := .rel Sym.V) (V := .rel Sym.V) (R := Sym.T δ)
      (Or.inl trivial) (Or.inl trivial) (Or.inl trivial) φ h

theorem divSys_symIn : ∀ φ ∈ divSys, φ.SymIn GridIn := by
  intro φ hφ
  simp only [divSys, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact atV_symIn (G := giY) ⟨Or.inl trivial, Or.inl trivial, Or.inr rfl⟩ (by omega) (by omega)
  · exact atV_symIn (G := giIn) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega)
  · exact atV_symIn (G := giR1) ⟨Or.inr rfl, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega)
  · exact atV_symIn (G := giR) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega)
  · exact atV_symIn (G := giQ1) ⟨Or.inr rfl, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega)
  · exact atV_symIn (G := giQ) ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩ (by omega)
      (by omega)

/-- `gridSys` uses only the grid symbols and its input `A`. -/
theorem gridSys_symIn : ∀ φ ∈ gridSys, φ.SymIn GridIn := by
  intro φ hφ
  simp only [gridSys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with (((h | h) | h) | h) | (rfl | rfl)
  · exact ordSys_symIn φ h
  · exact stepSys_symIn false φ h
  · exact stepSys_symIn true φ h
  · exact divSys_symIn φ h
  · simp [axHor, GridIn, IsGridSym]
  · simp [axVer, GridIn, IsGridSym]

end AlgLower

end OpenProblems