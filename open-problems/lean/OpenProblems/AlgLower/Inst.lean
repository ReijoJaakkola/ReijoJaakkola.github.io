import OpenProblems.AlgLower.Syms

/-!
# Gadget instances with private tags

A gadget instance `G : GI` is a sum `|W| = |U| + |V|`, a product `|W| = |U| · |V|`, or a
matching `|U| = |V|` at anchor depth `p`, with input rows given by base relations. With a tag
`t`, its formulas `G.fms t` use the private symbols `pr t j a` (slot `j`, arity `a`).

* `GI.sound`: if the formulas hold at an anchor `ā`, the cardinal equation `G.Eqn` holds there,
  as a bijection of sets (no finiteness assumed).
* `GI.complete`: conversely, if the cardinal equation holds at `ā` in a structure `J`, and the
  private symbols of tag `t` are interpreted by `priv J G` (witnesses chosen from the rows of
  `J`), the formulas hold at `ā` in every structure that agrees with `J` on the input rows.
  This is how the intended models supply "the functions and private bijections".
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

/-- A gadget instance at depth `p`: a sum `W = U + V`, a product `W = U · V`, or a matching
`U = V`. -/
inductive GI : Type
  | sum (p : ℕ) (W U V : Base voc)
  | prod (p : ℕ) (W U V : Base voc)
  | bij (p : ℕ) (U V : Base voc)

namespace GI

/-- The anchor depth. -/
def depth : GI → ℕ
  | sum p _ _ _ => p
  | prod p _ _ _ => p
  | bij p _ _ => p

/-- The formulas of the instance with private tag `t`. -/
def fms (t : ℕ) : GI → List (Fm voc)
  | sum p W U V =>
      AlgLower.sum p W U V (.pr t 0 (p + 1)) (.pr t 1 (p + 1)) (.pr t 2 (p + 2)) (.pr t 3 (p + 2))
  | prod p W U V => AlgLower.prod p W U V (.pr t 0 (p + 2)) (.pr t 1 (p + 3))
  | bij p U V => AlgLower.bij p U V (.pr t 0 (p + 2))

/-- The input rows are well formed. -/
def OK : GI → Prop
  | sum p W U V => RowOK p W ∧ RowOK p U ∧ RowOK p V
  | prod p W U V => RowOK p W ∧ RowOK p U ∧ RowOK p V
  | bij p U V => RowOK p U ∧ RowOK p V

/-- The symbols of the input rows satisfy `P`. -/
def RowsIn (P : Sym → Prop) : GI → Prop
  | sum _ W U V => W.SymIn P ∧ U.SymIn P ∧ V.SymIn P
  | prod _ W U V => W.SymIn P ∧ U.SymIn P ∧ V.SymIn P
  | bij _ U V => U.SymIn P ∧ V.SymIn P

variable {β : Type}

/-- The input rows of the instance agree in `J` and `J'` at `ā`. -/
def RowsEq (J J' : LInterp voc β) (ā : List β) : GI → Prop
  | sum _ W U V => row J' W ā = row J W ā ∧ row J' U ā = row J U ā ∧ row J' V ā = row J V ā
  | prod _ W U V => row J' W ā = row J W ā ∧ row J' U ā = row J U ā ∧ row J' V ā = row J V ā
  | bij _ U V => row J' U ā = row J U ā ∧ row J' V ā = row J V ā

/-- The cardinal equation of the instance at the anchor `ā`, as a bijection of sets. -/
def Eqn (J : LInterp voc β) (ā : List β) : GI → Prop
  | sum _ W U V => Nonempty ({x // row J W ā x} ≃ {x // row J U ā x} ⊕ {x // row J V ā x})
  | prod _ W U V => Nonempty ({x // row J W ā x} ≃ {x // row J U ā x} × {x // row J V ā x})
  | bij _ U V => Nonempty ({x // row J U ā x} ≃ {x // row J V ā x})

/-- **Soundness of a gadget instance.** -/
theorem sound {J : LInterp voc β} {ā : List β} {t : ℕ} {G : GI} (hok : G.OK)
    (hp : ā.length = G.depth) (h : ∀ φ ∈ G.fms t, φ.Holds J ā) : G.Eqn J ā := by
  cases G with
  | sum p W U V => exact ⟨((sum_iff hp hok.1 hok.2.1 hok.2.2 rfl rfl rfl rfl).mp h).equiv⟩
  | prod p W U V => exact ⟨((prod_iff hp hok.1 hok.2.1 hok.2.2 rfl rfl).mp h).equiv⟩
  | bij p U V => exact ⟨((bij_iff hp hok.1 hok.2 rfl).mp h).equiv⟩

/-! ### Chosen witnesses -/

/-- Witnesses of a sum: the two parts and the two matchings. -/
abbrev SumWit (β : Type) : Type := (β → Prop) × (β → Prop) × (β → β → Prop) × (β → β → Prop)

/-- Witnesses of a product: the map and the matchings of the fibers. -/
abbrev ProdWit (β : Type) : Type := (β → β → Prop) × (β → β → β → Prop)

open Classical in
/-- Chosen sum witnesses for given rows, if there are any. -/
noncomputable def sumWit (W U V : β → Prop) : SumWit β :=
  if h : ∃ w : SumWit β, IsSum W U V w.1 w.2.1 w.2.2.1 w.2.2.2 then Classical.choose h
  else (fun _ => False, fun _ => False, fun _ _ => False, fun _ _ => False)

open Classical in
/-- Chosen product witnesses for given rows, if there are any. -/
noncomputable def prodWit (W U V : β → Prop) : ProdWit β :=
  if h : ∃ w : ProdWit β, IsProd W U V w.1 w.2 then Classical.choose h
  else (fun _ _ => False, fun _ _ _ => False)

open Classical in
/-- A chosen matching for given rows, if there is one. -/
noncomputable def bijWit (U V : β → Prop) : β → β → Prop :=
  if h : ∃ R : β → β → Prop, IsBij U V R then Classical.choose h else fun _ _ => False

theorem sumWit_spec {W U V : β → Prop} (e : {x // W x} ≃ {x // U x} ⊕ {x // V x}) :
    IsSum W U V (sumWit W U V).1 (sumWit W U V).2.1 (sumWit W U V).2.2.1 (sumWit W U V).2.2.2 := by
  have h : ∃ w : SumWit β, IsSum W U V w.1 w.2.1 w.2.2.1 w.2.2.2 :=
    ⟨(sumL e, sumR e, sumRelL e, sumRelR e), isSum_of_equiv e⟩
  unfold sumWit
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

theorem prodWit_spec {W U V : β → Prop} (e : {x // W x} ≃ {x // U x} × {x // V x}) :
    IsProd W U V (prodWit W U V).1 (prodWit W U V).2 := by
  have h : ∃ w : ProdWit β, IsProd W U V w.1 w.2 := ⟨(prodF e, prodM e), isProd_of_equiv e⟩
  unfold prodWit
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

theorem bijWit_spec {U V : β → Prop} (e : {x // U x} ≃ {x // V x}) : IsBij U V (bijWit U V) := by
  have h : ∃ R : β → β → Prop, IsBij U V R := ⟨bijRel e, isBij_of_equiv e⟩
  unfold bijWit
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- **The private relations** of the instance `G`, slot `j`, chosen from the rows of `J`: a list
`ā ++ r` with `ā` of length `p` is read as the anchor `ā` followed by the arguments `r`. -/
noncomputable def priv (J : LInterp voc β) (G : GI) (j : ℕ) (l : List β) : Prop :=
  match G with
  | sum p W U V =>
      let w := sumWit (row J W (l.take p)) (row J U (l.take p)) (row J V (l.take p))
      match j, l.drop p with
      | 0, [x] => w.1 x
      | 1, [x] => w.2.1 x
      | 2, [x, y] => w.2.2.1 x y
      | 3, [x, y] => w.2.2.2 x y
      | _, _ => False
  | prod p W U V =>
      let w := prodWit (row J W (l.take p)) (row J U (l.take p)) (row J V (l.take p))
      match j, l.drop p with
      | 0, [x, y] => w.1 x y
      | 1, [x, y, z] => w.2 x y z
      | _, _ => False
  | bij p U V =>
      match j, l.drop p with
      | 0, [x, y] => bijWit (row J U (l.take p)) (row J V (l.take p)) x y
      | _, _ => False

/-- **Completeness of a gadget instance.** -/
theorem complete {J J' : LInterp voc β} {ā : List β} {t : ℕ} {G : GI} (hok : G.OK)
    (hp : ā.length = G.depth) (hrow : G.RowsEq J J' ā)
    (hpriv : ∀ j a, J' (.pr t j a) = priv J G j) (h : G.Eqn J ā) :
    ∀ φ ∈ G.fms t, φ.Holds J' ā := by
  cases G with
  | sum p W U V =>
    obtain ⟨e⟩ := h
    have hp' : ā.length = p := hp
    rw [fms, sum_iff hp' hok.1 hok.2.1 hok.2.2 rfl rfl rfl rfl, hrow.1, hrow.2.1, hrow.2.2]
    simp only [hpriv, priv, List.take_left' hp', List.drop_left' hp']
    exact sumWit_spec e
  | prod p W U V =>
    obtain ⟨e⟩ := h
    have hp' : ā.length = p := hp
    rw [fms, prod_iff hp' hok.1 hok.2.1 hok.2.2 rfl rfl, hrow.1, hrow.2.1, hrow.2.2]
    simp only [hpriv, priv, List.take_left' hp', List.drop_left' hp']
    exact prodWit_spec e
  | bij p U V =>
    obtain ⟨e⟩ := h
    have hp' : ā.length = p := hp
    rw [fms, bij_iff hp' hok.1 hok.2 rfl, hrow.1, hrow.2]
    simp only [hpriv, priv, List.take_left' hp', List.drop_left' hp']
    exact bijWit_spec e

/-! ### Scoping, size and symbols -/

theorem fms_scoped {G : GI} (hok : G.OK) {N t : ℕ} (hN : G.depth + 4 ≤ N) :
    ∀ φ ∈ G.fms t, φ.Scoped N G.depth := by
  cases G with
  | sum p W U V =>
    exact sum_scoped hok.1 hok.2.1 hok.2.2 rfl rfl rfl rfl (by simp only [depth] at hN; omega)
  | prod p W U V => exact prod_scoped hok.1 hok.2.1 hok.2.2 rfl rfl hN
  | bij p U V => exact bij_scoped hok.1 hok.2 rfl (by simp only [depth] at hN; omega)

theorem fsize_le (G : GI) (t : ℕ) : fsize (G.fms t) ≤ 157 := by
  cases G with
  | sum p W U V => rw [fms, fsize_sum]
  | prod p W U V => rw [fms, fsize_prod]; omega
  | bij p U V => rw [fms, fsize_bij]; omega

theorem length_le (G : GI) (t : ℕ) : (G.fms t).length ≤ 12 := by
  cases G <;> simp [fms, AlgLower.sum, AlgLower.prod, AlgLower.bij]

theorem symIn {P : Sym → Prop} {G : GI} {t : ℕ} (hG : G.RowsIn P) (ht : ∀ j a, P (.pr t j a)) :
    ∀ φ ∈ G.fms t, φ.SymIn P := by
  cases G with
  | sum p W U V => exact sum_symIn hG.1 hG.2.1 hG.2.2 (ht _ _) (ht _ _) (ht _ _) (ht _ _)
  | prod p W U V => exact prod_symIn hG.1 hG.2.1 hG.2.2 (ht _ _) (ht _ _)
  | bij p U V => exact bij_symIn hG.1 hG.2 (ht _ _)

end GI

end AlgLower

end OpenProblems
