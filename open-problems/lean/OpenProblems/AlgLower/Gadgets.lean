import OpenProblems.AlgLower.FmBounds
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# 001, lower bound: cardinality gadgets in sections

Subsections "Compilation into the algebra" and "A forced finite cardinality of fourfold
exponential size" of 001. Elementary equations about the sizes of unary sets are expressed with
fresh relations, and every construction may be prefixed by anchor coordinates: a gadget *at depth
`p`* is a list of formulas in a context of `p` variables `ā`. Its unary inputs are the rows
`b(ā↾(j-1), ·)` of base relations `b` of arity `j ≤ p + 1` (`row`); in particular a unary
predicate is a constant row. Its private relations carry the anchor as a prefix, so the private
relations of distinct sections are independent.

* `bij p U V R`: `R(ā, ·, ·)` is a matching between the rows `U` and `V`: contained in `U × V`,
  with projection `U`, converse projection `V`, and functional in both orientations
  (`bij_iff`). It forces `U ≃ V` (`IsBij.equiv`), and every bijection gives a matching
  (`isBij_of_equiv`). It uses contexts of `p + 3` variables.
* `sum p W U V W₁ W₂ R₁ R₂`: `W(ā, ·)` is partitioned into `W₁, W₂` matched to `U, V`; it forces
  `W ≃ U ⊕ V` (`IsSum.equiv`), and conversely (`isSum_of_equiv`).
* `prod p W U V f M`: `f(ā, ·, ·)` is a map from `W` to `U`, and in the section of every member
  `u` of `U` its fiber is matched to `V` by `M(ā, u, ·, ·)` (`bij` at depth `p + 1`). It forces
  `W ≃ U × V` (`IsProd.equiv`) without assuming any set finite, and conversely
  (`isProd_of_equiv`). It uses contexts of `p + 4` variables, so that at depth `1` every
  relation symbol has arity at most five.
* `two p U` and `one p U`: the row `U` has exactly two elements, resp. exactly one.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

variable {σ : Vocab} {A : Type}

/-! ### Atoms in a context with an anchor prefix -/

/-- The row of the base relation `b` at the anchor `ā`. -/
def row (J : LInterp σ A) (b : Base σ) (ā : List A) (x : A) : Prop :=
  b.Holds J (ā.take (b.ar - 1) ++ [x])

theorem getElem?_app_len {ā r : List A} {t : ℕ} : (ā ++ r)[ā.length + t]? = r[t]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

@[simp] theorem holds_atom_app {J : LInterp σ A} {b : Base σ} {ā r : List A} {t : ℕ} :
    (Fm.atom b (ā.length + t)).Holds J (ā ++ r) ↔
      ∃ a, r[t]? = some a ∧ b.Holds J ((ā ++ r).take (b.ar - 1) ++ [a]) := by
  simp only [Fm.Holds, getElem?_app_len]

@[simp] theorem holds_atom_app0 {J : LInterp σ A} {b : Base σ} {ā r : List A} :
    (Fm.atom b ā.length).Holds J (ā ++ r) ↔
      ∃ a, r[0]? = some a ∧ b.Holds J ((ā ++ r).take (b.ar - 1) ++ [a]) := by
  have := holds_atom_app (J := J) (b := b) (ā := ā) (r := r) (t := 0)
  simpa using this

theorem take_app_len {ā r : List A} {g : ℕ} : (ā ++ r).take (ā.length + g) = ā ++ r.take g := by
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

theorem take_app_le {ā r : List A} {n : ℕ} (h : n ≤ ā.length) : (ā ++ r).take n = ā.take n :=
  List.take_append_of_le_length h

@[simp] theorem sw_append_triple (l : List A) (a b c : A) : sw (l ++ [a, b, c]) = l ++ [a, c, b] := by
  have : l ++ [a, b, c] = (l ++ [a]) ++ [b, c] := by simp
  rw [this, sw_append_pair]
  simp

@[simp] theorem sw_append_quad (l : List A) (a b c d : A) :
    sw (l ++ [a, b, c, d]) = l ++ [a, b, d, c] := by
  have : l ++ [a, b, c, d] = (l ++ [a, b]) ++ [c, d] := by simp
  rw [this, sw_append_pair]
  simp

theorem row_snoc {J : LInterp σ A} {b : Base σ} {ā : List A} {u : A} (h : b.ar ≤ ā.length + 1) :
    row J b (ā ++ [u]) = row J b ā := by
  funext x
  unfold row
  rw [take_app_le (by omega)]

/-- An input row at the anchor `ā`. -/
theorem holds_row {J : LInterp σ A} {b : Base σ} {ā r : List A} {t : ℕ}
    (hb : b.ar ≤ ā.length + 1) :
    (Fm.atom b (ā.length + t)).Holds J (ā ++ r) ↔ ∃ a, r[t]? = some a ∧ row J b ā a := by
  rw [holds_atom_app, take_app_le (by omega)]
  rfl

theorem holds_row0 {J : LInterp σ A} {b : Base σ} {ā r : List A} (hb : b.ar ≤ ā.length + 1) :
    (Fm.atom b ā.length).Holds J (ā ++ r) ↔ ∃ a, r[0]? = some a ∧ row J b ā a := by
  have := holds_row (J := J) (b := b) (ā := ā) (r := r) (t := 0) hb
  simpa using this

/-- A private relation of arity `p + g + 1` at the anchor `ā`. -/
theorem holds_priv {J : LInterp σ A} {R : σ.Sym} {ā r : List A} {g t : ℕ}
    (hR : σ.arity R = ā.length + g + 1) :
    (Fm.atom (.rel R) (ā.length + t)).Holds J (ā ++ r) ↔
      ∃ a, r[t]? = some a ∧ J R (ā ++ (r.take g ++ [a])) := by
  rw [holds_atom_app]
  simp only [Base.Holds, Base.ar, hR, Nat.add_sub_cancel, take_app_len, List.append_assoc]

theorem holds_priv0 {J : LInterp σ A} {R : σ.Sym} {ā r : List A} {g : ℕ}
    (hR : σ.arity R = ā.length + g + 1) :
    (Fm.atom (.rel R) ā.length).Holds J (ā ++ r) ↔
      ∃ a, r[0]? = some a ∧ J R (ā ++ (r.take g ++ [a])) := by
  have := holds_priv (J := J) (R := R) (ā := ā) (r := r) (t := 0) hR
  simpa using this

/-- A swapped private relation of arity `p + g + 1` at the anchor `ā`. -/
theorem holds_spriv {J : LInterp σ A} {R : σ.Sym} {ā r : List A} {g t : ℕ}
    (hR : σ.arity R = ā.length + g + 1) :
    (Fm.atom (.srel R) (ā.length + t)).Holds J (ā ++ r) ↔
      ∃ a, r[t]? = some a ∧ J R (sw (ā ++ (r.take g ++ [a]))) := by
  rw [holds_atom_app]
  simp only [Base.Holds, Base.ar, hR, Nat.add_sub_cancel, take_app_len, List.append_assoc]

/-- The equality `x_{p+g} = x_{p+t}` at the anchor `ā`. -/
theorem holds_eqv {J : LInterp σ A} {ā r : List A} {g t : ℕ} :
    (Fm.atom (.eqv (ā.length + g + 2)) (ā.length + t)).Holds J (ā ++ r) ↔
      ∃ a, r[t]? = some a ∧ sw (ā ++ (r.take (g + 1) ++ [a])) = ā ++ (r.take (g + 1) ++ [a]) := by
  rw [holds_atom_app]
  simp only [Base.Holds, Base.ar, show ā.length + g + 2 - 1 = ā.length + (g + 1) by omega,
    take_app_len, List.append_assoc]

theorem holds_eqv2 {J : LInterp σ A} {ā r : List A} {t : ℕ} :
    (Fm.atom (.eqv (ā.length + 2)) (ā.length + t)).Holds J (ā ++ r) ↔
      ∃ a, r[t]? = some a ∧ sw (ā ++ (r.take 1 ++ [a])) = ā ++ (r.take 1 ++ [a]) :=
  holds_eqv (g := 0)

theorem holds_eqv3 {J : LInterp σ A} {ā r : List A} {t : ℕ} :
    (Fm.atom (.eqv (ā.length + 3)) (ā.length + t)).Holds J (ā ++ r) ↔
      ∃ a, r[t]? = some a ∧ sw (ā ++ (r.take 2 ++ [a])) = ā ++ (r.take 2 ++ [a]) :=
  holds_eqv (g := 1)

theorem holds_eqv4 {J : LInterp σ A} {ā r : List A} {t : ℕ} :
    (Fm.atom (.eqv (ā.length + 4)) (ā.length + t)).Holds J (ā ++ r) ↔
      ∃ a, r[t]? = some a ∧ sw (ā ++ (r.take 3 ++ [a])) = ā ++ (r.take 3 ++ [a]) :=
  holds_eqv (g := 2)

/-- A private row at the anchor `ā`. -/
theorem row_priv {J : LInterp σ A} {R : σ.Sym} {ā : List A} (hR : σ.arity R = ā.length + 1) :
    row J (.rel R) ā = fun x => J R (ā ++ [x]) := by
  funext x
  simp only [row, Base.Holds, Base.ar, hR, Nat.add_sub_cancel, List.take_length]

/-- A swapped private binary row at the anchor `ā`. -/
theorem row_spriv {J : LInterp σ A} {R : σ.Sym} {ā : List A} {u : A}
    (hR : σ.arity R = ā.length + 2) :
    row J (.srel R) (ā ++ [u]) = fun x => J R (ā ++ [x, u]) := by
  funext x
  simp only [row, Base.Holds, Base.ar, hR, show ā.length + 2 - 1 = ā.length + 1 by omega]
  rw [List.take_of_length_le (by simp)]
  simp

/-! ### Matchings -/

/-- `R` is a matching between `U` and `V`. -/
structure IsBij (U V : A → Prop) (R : A → A → Prop) : Prop where
  sub : ∀ x y, R x y → U x ∧ V y
  tot : ∀ x, U x → ∃ y, R x y
  sur : ∀ y, V y → ∃ x, R x y
  fn : ∀ x y z, R x y → R x z → y = z
  inj : ∀ x y z, R x y → R z y → x = z

namespace IsBij

variable {U V : A → Prop} {R : A → A → Prop}

/-- The bijection of a matching. -/
noncomputable def toFun (h : IsBij U V R) (x : {x // U x}) : {y // V y} :=
  ⟨Classical.choose (h.tot x.1 x.2), (h.sub _ _ (Classical.choose_spec (h.tot x.1 x.2))).2⟩

theorem toFun_spec (h : IsBij U V R) (x : {x // U x}) : R x.1 (h.toFun x).1 :=
  Classical.choose_spec (h.tot x.1 x.2)

theorem bijective (h : IsBij U V R) : Function.Bijective h.toFun := by
  constructor
  · intro x x' he
    have h1 := h.toFun_spec x
    have h2 := h.toFun_spec x'
    rw [he] at h1
    exact Subtype.ext (h.inj _ _ _ h1 h2)
  · intro y
    obtain ⟨x, hx⟩ := h.sur y.1 y.2
    refine ⟨⟨x, (h.sub _ _ hx).1⟩, Subtype.ext ?_⟩
    exact h.fn _ _ _ (h.toFun_spec ⟨x, (h.sub _ _ hx).1⟩) hx

/-- **A matching gives a bijection.** -/
noncomputable def equiv (h : IsBij U V R) : {x // U x} ≃ {y // V y} :=
  Equiv.ofBijective _ h.bijective

theorem equiv_spec (h : IsBij U V R) (x : {x // U x}) : R x.1 (h.equiv x).1 := h.toFun_spec x

end IsBij

/-- The matching of a bijection. -/
def bijRel {U V : A → Prop} (e : {x // U x} ≃ {y // V y}) (x y : A) : Prop :=
  ∃ h : U x, (e ⟨x, h⟩).1 = y

/-- **A bijection gives a matching.** -/
theorem isBij_of_equiv {U V : A → Prop} (e : {x // U x} ≃ {y // V y}) :
    IsBij U V (bijRel e) where
  sub := by rintro x y ⟨h, rfl⟩; exact ⟨h, (e ⟨x, h⟩).2⟩
  tot := fun x h => ⟨_, h, rfl⟩
  sur := fun y hy => ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, by simp⟩
  fn := by rintro x y z ⟨h, rfl⟩ ⟨h', rfl⟩; rfl
  inj := by
    rintro x y z ⟨h, rfl⟩ ⟨h', he⟩
    have := e.injective (Subtype.ext he)
    exact (congrArg Subtype.val this).symm

/-- The matching gadget at depth `p`. -/
def bij (p : ℕ) (U V : Base σ) (R : σ.Sym) : List (Fm σ) :=
  [.all (.all (.imp (.atom (.rel R) (p + 1)) (.and (.atom U p) (.atom V (p + 1))))),
   .all (.imp (.atom U p) (.ex (.atom (.rel R) (p + 1)))),
   .all (.imp (.atom V p) (.ex (.atom (.srel R) (p + 1)))),
   .all (.all (.all (.imp (.and (.atom (.rel R) (p + 1)) (.atom (.rel R) (p + 2)))
      (.atom (.eqv (p + 3)) (p + 2))))),
   .all (.all (.all (.imp (.and (.atom (.srel R) (p + 1)) (.atom (.srel R) (p + 2)))
      (.atom (.eqv (p + 3)) (p + 2)))))]

/-- An input row of a gadget at depth `p`. -/
def RowOK (p : ℕ) (b : Base σ) : Prop := b.OK ∧ b.ar ≤ p + 1

theorem bij_iff {J : LInterp σ A} {p : ℕ} {U V : Base σ} {R : σ.Sym} {ā : List A}
    (hp : ā.length = p) (hU : RowOK p U) (hV : RowOK p V) (hR : σ.arity R = p + 2) :
    (∀ φ ∈ bij p U V R, φ.Holds J ā) ↔
      IsBij (row J U ā) (row J V ā) (fun x y => J R (ā ++ [x, y])) := by
  subst hp
  have hR1 : σ.arity R = ā.length + 1 + 1 := hR
  have hU1 := hU.2
  have hV1 := hV.2
  simp only [bij, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Fm.holds_all, Fm.holds_imp, Fm.holds_and, Fm.holds_ex,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [show ā.length + 3 = ā.length + 1 + 2 by omega]
  simp only [holds_priv hR1, holds_spriv hR1, holds_row hV1, holds_row0 hU1,
    holds_row0 hV1, holds_eqv]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    exists_eq_left', List.take, List.cons_append, List.nil_append, sw_append_pair,
    sw_append_triple, List.append_cancel_left_eq, List.cons.injEq, true_and, and_true]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, fun x y z hy hz => (h4 x y z ⟨hy, hz⟩).2,
      fun x y z hx hz => (h5 y x z ⟨hx, hz⟩).2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, fun x y z h => ⟨(h4 x y z h.1 h.2).symm, h4 x y z h.1 h.2⟩,
      fun x y z h => ⟨(h5 y x z h.1 h.2).symm, h5 y x z h.1 h.2⟩⟩

/-! ### Sums -/

/-- `W` is partitioned into `W₁` and `W₂`, matched to `U` and `V` by `R₁` and `R₂`. -/
structure IsSum (W U V W₁ W₂ : A → Prop) (R₁ R₂ : A → A → Prop) : Prop where
  part : ∀ x, W x ↔ W₁ x ∨ W₂ x
  disj : ∀ x, ¬ (W₁ x ∧ W₂ x)
  b₁ : IsBij W₁ U R₁
  b₂ : IsBij W₂ V R₂

namespace IsSum

variable {W U V W₁ W₂ : A → Prop} {R₁ R₂ : A → A → Prop}

/-- The bijection `W ≃ U ⊕ V` of a sum. -/
noncomputable def toFun (h : IsSum W U V W₁ W₂ R₁ R₂) (x : {x // W x}) :
    {x // U x} ⊕ {x // V x} := by
  classical
  exact if h1 : W₁ x.1 then Sum.inl (h.b₁.equiv ⟨x.1, h1⟩)
    else Sum.inr (h.b₂.equiv ⟨x.1, ((h.part x.1).mp x.2).resolve_left h1⟩)

theorem bijective (h : IsSum W U V W₁ W₂ R₁ R₂) : Function.Bijective h.toFun := by
  classical
  constructor
  · intro x y hxy
    unfold toFun at hxy
    by_cases hx : W₁ x.1 <;> by_cases hy : W₁ y.1 <;>
      simp only [hx, hy, dite_true, dite_false, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at hxy
    · have := congrArg Subtype.val (h.b₁.equiv.injective hxy)
      exact Subtype.ext this
    · have := congrArg Subtype.val (h.b₂.equiv.injective hxy)
      exact Subtype.ext this
  · rintro (u | v)
    · let x := h.b₁.equiv.symm u
      refine ⟨⟨x.1, (h.part x.1).mpr (Or.inl x.2)⟩, ?_⟩
      unfold toFun
      rw [dite_eq_left x.2]
      simp [x]
    · let x := h.b₂.equiv.symm v
      have hn : ¬ W₁ x.1 := fun h1 => h.disj x.1 ⟨h1, x.2⟩
      refine ⟨⟨x.1, (h.part x.1).mpr (Or.inr x.2)⟩, ?_⟩
      unfold toFun
      rw [dite_eq_right hn]
      simp [x]

/-- **A sum gives `W ≃ U ⊕ V`.** -/
noncomputable def equiv (h : IsSum W U V W₁ W₂ R₁ R₂) : {x // W x} ≃ {x // U x} ⊕ {x // V x} :=
  Equiv.ofBijective _ h.bijective

end IsSum

section SumOfEquiv

variable {W U V : A → Prop} (e : {x // W x} ≃ {x // U x} ⊕ {x // V x})

/-- The first part of the partition of a bijection `W ≃ U ⊕ V`. -/
def sumL (x : A) : Prop := ∃ h : W x, (e ⟨x, h⟩).isLeft
/-- The second part. -/
def sumR (x : A) : Prop := ∃ h : W x, (e ⟨x, h⟩).isRight
/-- The matching of the first part. -/
def sumRelL (x y : A) : Prop := ∃ h : W x, ∃ hy : U y, e ⟨x, h⟩ = Sum.inl ⟨y, hy⟩
/-- The matching of the second part. -/
def sumRelR (x y : A) : Prop := ∃ h : W x, ∃ hy : V y, e ⟨x, h⟩ = Sum.inr ⟨y, hy⟩

/-- **A bijection `W ≃ U ⊕ V` gives a sum.** -/
theorem isSum_of_equiv : IsSum W U V (sumL e) (sumR e) (sumRelL e) (sumRelR e) where
  part x := by
    constructor
    · intro h
      cases hc : e ⟨x, h⟩ with
      | inl u => exact Or.inl ⟨h, by rw [hc]; rfl⟩
      | inr v => exact Or.inr ⟨h, by rw [hc]; rfl⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  disj x := by
    rintro ⟨⟨h, h1⟩, ⟨h', h2⟩⟩
    cases hc : e ⟨x, h⟩ with
    | inl u => rw [hc] at h2; simp at h2
    | inr v => rw [hc] at h1; simp at h1
  b₁ := {
    sub := by
      rintro x y ⟨h, hy, he⟩
      exact ⟨⟨h, by rw [he]; rfl⟩, hy⟩
    tot := by
      rintro x ⟨h, hl⟩
      cases hc : e ⟨x, h⟩ with
      | inl u => exact ⟨u.1, h, u.2, hc⟩
      | inr v => rw [hc] at hl; simp at hl
    sur := fun y hy => ⟨(e.symm (Sum.inl ⟨y, hy⟩)).1, (e.symm (Sum.inl ⟨y, hy⟩)).2, hy, by simp⟩
    fn := by
      rintro x y z ⟨h, hy, he⟩ ⟨h', hz, he'⟩
      rw [he] at he'
      simp only [Sum.inl.injEq, Subtype.mk.injEq] at he'
      exact he'
    inj := by
      rintro x y z ⟨h, hy, he⟩ ⟨h', hy', he'⟩
      have : e ⟨x, h⟩ = e ⟨z, h'⟩ := by rw [he, he']
      exact congrArg Subtype.val (e.injective this) }
  b₂ := {
    sub := by
      rintro x y ⟨h, hy, he⟩
      exact ⟨⟨h, by rw [he]; rfl⟩, hy⟩
    tot := by
      rintro x ⟨h, hl⟩
      cases hc : e ⟨x, h⟩ with
      | inl u => rw [hc] at hl; simp at hl
      | inr v => exact ⟨v.1, h, v.2, hc⟩
    sur := fun y hy => ⟨(e.symm (Sum.inr ⟨y, hy⟩)).1, (e.symm (Sum.inr ⟨y, hy⟩)).2, hy, by simp⟩
    fn := by
      rintro x y z ⟨h, hy, he⟩ ⟨h', hz, he'⟩
      rw [he] at he'
      simp only [Sum.inr.injEq, Subtype.mk.injEq] at he'
      exact he'
    inj := by
      rintro x y z ⟨h, hy, he⟩ ⟨h', hy', he'⟩
      have : e ⟨x, h⟩ = e ⟨z, h'⟩ := by rw [he, he']
      exact congrArg Subtype.val (e.injective this) }

end SumOfEquiv

/-- The sum gadget `|W| = |U| + |V|` at depth `p`, with private rows `W₁, W₂` and matchings
`R₁, R₂`. -/
def sum (p : ℕ) (W U V : Base σ) (W₁ W₂ R₁ R₂ : σ.Sym) : List (Fm σ) :=
  [.all (.iff (.atom W p) (.or (.atom (.rel W₁) p) (.atom (.rel W₂) p))),
   .all (.neg (.and (.atom (.rel W₁) p) (.atom (.rel W₂) p)))] ++
  bij p (.rel W₁) U R₁ ++ bij p (.rel W₂) V R₂

theorem sum_iff {J : LInterp σ A} {p : ℕ} {W U V : Base σ} {W₁ W₂ R₁ R₂ : σ.Sym} {ā : List A}
    (hp : ā.length = p) (hW : RowOK p W) (hU : RowOK p U) (hV : RowOK p V)
    (h₁ : σ.arity W₁ = p + 1) (h₂ : σ.arity W₂ = p + 1) (hR₁ : σ.arity R₁ = p + 2)
    (hR₂ : σ.arity R₂ = p + 2) :
    (∀ φ ∈ sum p W U V W₁ W₂ R₁ R₂, φ.Holds J ā) ↔
      IsSum (row J W ā) (row J U ā) (row J V ā) (fun x => J W₁ (ā ++ [x]))
        (fun x => J W₂ (ā ++ [x])) (fun x y => J R₁ (ā ++ [x, y]))
        (fun x y => J R₂ (ā ++ [x, y])) := by
  have hW₁ : RowOK p (.rel W₁ : Base σ) := ⟨show 1 ≤ σ.arity W₁ by omega, by
    show σ.arity W₁ ≤ p + 1; omega⟩
  have hW₂ : RowOK p (.rel W₂ : Base σ) := ⟨show 1 ≤ σ.arity W₂ by omega, by
    show σ.arity W₂ ≤ p + 1; omega⟩
  have e₁ := bij_iff (J := J) hp hW₁ hU hR₁
  have e₂ := bij_iff (J := J) hp hW₂ hV hR₂
  subst hp
  rw [row_priv h₁] at e₁
  rw [row_priv h₂] at e₂
  simp only [sum, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  have hW1 := hW.2
  have key : ∀ x, (Fm.atom (.rel W₁) ā.length).Holds J (ā ++ [x]) ↔ J W₁ (ā ++ [x]) := by
    intro x
    rw [holds_priv0 (g := 0) h₁]
    simp
  have key2 : ∀ x, (Fm.atom (.rel W₂) ā.length).Holds J (ā ++ [x]) ↔ J W₂ (ā ++ [x]) := by
    intro x
    rw [holds_priv0 (g := 0) h₂]
    simp
  have keyW : ∀ x, (Fm.atom W ā.length).Holds J (ā ++ [x]) ↔ row J W ā x := by
    intro x
    rw [holds_row0 hW1]
    simp
  constructor
  · intro h
    have h1 := h _ (Or.inl (Or.inl (Or.inl rfl)))
    have h2 := h _ (Or.inl (Or.inl (Or.inr rfl)))
    simp only [Fm.holds_all, Fm.holds_iff, Fm.holds_or, Fm.holds_neg, Fm.holds_and, key, key2,
      keyW] at h1 h2
    exact ⟨h1, h2, e₁.mp fun φ hφ => h φ (Or.inl (Or.inr hφ)),
      e₂.mp fun φ hφ => h φ (Or.inr hφ)⟩
  · rintro ⟨h1, h2, b1, b2⟩ φ hφ
    rcases hφ with ((rfl | rfl) | hφ) | hφ
    · simp only [Fm.holds_all, Fm.holds_iff, Fm.holds_or, key, key2, keyW]
      exact h1
    · simp only [Fm.holds_all, Fm.holds_neg, Fm.holds_and, key, key2]
      exact h2
    · exact e₁.mpr b1 φ hφ
    · exact e₂.mpr b2 φ hφ

/-! ### Products -/

/-- `f` is a map from `W` to `U`, and the fiber of every `u ∈ U` is matched to `V` by `M u`. -/
structure IsProd (W U V : A → Prop) (f : A → A → Prop) (M : A → A → A → Prop) : Prop where
  sub : ∀ w u, f w u → W w ∧ U u
  tot : ∀ w, W w → ∃ u, f w u
  fn : ∀ w u u', f w u → f w u' → u = u'
  fib : ∀ u, U u → IsBij (fun w => f w u) V (M u)

namespace IsProd

variable {W U V : A → Prop} {f : A → A → Prop} {M : A → A → A → Prop}

/-- The bijection `W ≃ U × V` of a product. -/
noncomputable def toFun (h : IsProd W U V f M) (w : {w // W w}) : {u // U u} × {v // V v} :=
  (⟨Classical.choose (h.tot w.1 w.2), (h.sub _ _ (Classical.choose_spec (h.tot w.1 w.2))).2⟩,
   (h.fib _ (h.sub _ _ (Classical.choose_spec (h.tot w.1 w.2))).2).equiv
     ⟨w.1, Classical.choose_spec (h.tot w.1 w.2)⟩)

theorem toFun_spec (h : IsProd W U V f M) (w : {w // W w}) :
    f w.1 (h.toFun w).1.1 ∧ M (h.toFun w).1.1 w.1 (h.toFun w).2.1 :=
  ⟨Classical.choose_spec (h.tot w.1 w.2),
    (h.fib _ (h.sub _ _ (Classical.choose_spec (h.tot w.1 w.2))).2).equiv_spec
      ⟨w.1, Classical.choose_spec (h.tot w.1 w.2)⟩⟩

theorem bijective (h : IsProd W U V f M) : Function.Bijective h.toFun := by
  constructor
  · intro w w' hw
    obtain ⟨f1, m1⟩ := h.toFun_spec w
    obtain ⟨f2, m2⟩ := h.toFun_spec w'
    rw [hw] at f1 m1
    have hu := (h.sub _ _ f2).2
    exact Subtype.ext ((h.fib _ hu).inj _ _ _ m1 m2)
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have b := h.fib u hu
    obtain ⟨w, hw⟩ := b.sur v hv
    have hfw := (b.sub _ _ hw).1
    have hW := (h.sub _ _ hfw).1
    refine ⟨⟨w, hW⟩, ?_⟩
    obtain ⟨f1, m1⟩ := h.toFun_spec ⟨w, hW⟩
    have e1 : (h.toFun ⟨w, hW⟩).1.1 = u := h.fn _ _ _ f1 hfw
    have e2 : (h.toFun ⟨w, hW⟩).2.1 = v := by
      rw [e1] at m1
      exact b.fn _ _ _ m1 hw
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)

/-- **A product gives `W ≃ U × V`**, without assuming any of the sets finite. -/
noncomputable def equiv (h : IsProd W U V f M) : {w // W w} ≃ {u // U u} × {v // V v} :=
  Equiv.ofBijective _ h.bijective

end IsProd

section ProdOfEquiv

variable {W U V : A → Prop} (e : {w // W w} ≃ {u // U u} × {v // V v})

/-- The map of a bijection `W ≃ U × V`. -/
def prodF (w u : A) : Prop := ∃ h : W w, (e ⟨w, h⟩).1.1 = u
/-- The matchings of a bijection `W ≃ U × V`. -/
def prodM (u w v : A) : Prop := ∃ h : W w, (e ⟨w, h⟩).1.1 = u ∧ (e ⟨w, h⟩).2.1 = v

/-- **A bijection `W ≃ U × V` gives a product.** -/
theorem isProd_of_equiv : IsProd W U V (prodF e) (prodM e) where
  sub := by rintro w u ⟨h, rfl⟩; exact ⟨h, (e ⟨w, h⟩).1.2⟩
  tot := fun w h => ⟨_, h, rfl⟩
  fn := by rintro w u u' ⟨h, rfl⟩ ⟨h', rfl⟩; rfl
  fib u hu := {
    sub := by
      rintro w v ⟨h, h1, rfl⟩
      exact ⟨⟨h, h1⟩, (e ⟨w, h⟩).2.2⟩
    tot := by
      rintro w ⟨h, h1⟩
      exact ⟨_, h, h1, rfl⟩
    sur := fun v hv => ⟨(e.symm (⟨u, hu⟩, ⟨v, hv⟩)).1, (e.symm (⟨u, hu⟩, ⟨v, hv⟩)).2,
      by simp, by simp⟩
    fn := by
      rintro w v v' ⟨h, -, rfl⟩ ⟨h', -, rfl⟩
      rfl
    inj := by
      rintro w v w' ⟨h, h1, h2⟩ ⟨h', h1', h2'⟩
      have : e ⟨w, h⟩ = e ⟨w', h'⟩ :=
        Prod.ext (Subtype.ext (h1.trans h1'.symm)) (Subtype.ext (h2.trans h2'.symm))
      exact congrArg Subtype.val (e.injective this) }

end ProdOfEquiv

/-- The product gadget `|W| = |U| · |V|` at depth `p`, with the private map `f` (arity `p + 2`)
and the private matchings `M` (arity `p + 3`). -/
def prod (p : ℕ) (W U V : Base σ) (f M : σ.Sym) : List (Fm σ) :=
  [.all (.all (.imp (.atom (.rel f) (p + 1)) (.and (.atom W p) (.atom U (p + 1))))),
   .all (.imp (.atom W p) (.ex (.atom (.rel f) (p + 1)))),
   .all (.all (.all (.imp (.and (.atom (.rel f) (p + 1)) (.atom (.rel f) (p + 2)))
      (.atom (.eqv (p + 3)) (p + 2))))),
   .all (.imp (.atom U p) (.conj (bij (p + 1) (.srel f) V M)))]

theorem prod_iff {J : LInterp σ A} {p : ℕ} {W U V : Base σ} {f M : σ.Sym} {ā : List A}
    (hp : ā.length = p) (hW : RowOK p W) (hU : RowOK p U) (hV : RowOK p V)
    (hf : σ.arity f = p + 2) (hM : σ.arity M = p + 3) :
    (∀ φ ∈ prod p W U V f M, φ.Holds J ā) ↔
      IsProd (row J W ā) (row J U ā) (row J V ā) (fun w u => J f (ā ++ [w, u]))
        (fun u w v => J M (ā ++ [u, w, v])) := by
  subst hp
  have hf1 : σ.arity f = ā.length + 1 + 1 := hf
  have hW1 := hW.2
  have hU1 := hU.2
  have hV1 := hV.2
  have hsf : ∀ u : A, RowOK ((ā ++ [u]).length) (.srel f : Base σ) := fun u =>
    ⟨show 2 ≤ σ.arity f by omega, by show σ.arity f ≤ _; simp; omega⟩
  have hV' : ∀ u : A, RowOK ((ā ++ [u]).length) V := fun u =>
    ⟨hV.1, by simp; omega⟩
  have hM' : ∀ u : A, σ.arity M = (ā ++ [u]).length + 2 := fun u => by simp; omega
  have key : ∀ u : A, (∀ φ ∈ bij (ā.length + 1) (.srel f) V M, φ.Holds J (ā ++ [u])) ↔
      IsBij (fun w => J f (ā ++ [w, u])) (row J V ā) (fun w v => J M (ā ++ [u, w, v])) := by
    intro u
    have := bij_iff (J := J) (ā := ā ++ [u]) (by simp) (hsf u) (hV' u) (hM' u)
    rw [row_spriv hf, row_snoc hV1] at this
    simpa using this
  simp only [prod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Fm.holds_all, Fm.holds_imp, Fm.holds_and, Fm.holds_ex, Fm.holds_conj, List.append_assoc,
    List.cons_append, List.nil_append, key]
  rw [show ā.length + 3 = ā.length + 1 + 2 by omega]
  simp only [holds_priv hf1, holds_row hU1, holds_row0 hU1, holds_row0 hW1, holds_eqv]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    exists_eq_left', List.take, List.cons_append, List.nil_append, sw_append_triple,
    List.append_cancel_left_eq, List.cons.injEq, true_and, and_true]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun w u u' hu hu' => (h3 w u u' ⟨hu, hu'⟩).2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun w u u' h => ⟨(h3 w u u' h.1 h.2).symm, h3 w u u' h.1 h.2⟩, h4⟩

/-! ### Constants -/

/-- The row `U` has exactly two elements. -/
def two (p : ℕ) (U : Base σ) : Fm σ :=
  .ex (.ex (.and (.neg (.atom (.eqv (p + 2)) (p + 1))) (.and (.atom U p) (.and (.atom U (p + 1))
    (.all (.imp (.atom U (p + 2)) (.or (.atom (.eqv (p + 2)) (p + 2))
      (.atom (.eqv (p + 3)) (p + 2)))))))))

theorem two_iff {J : LInterp σ A} {p : ℕ} {U : Base σ} {ā : List A} (hp : ā.length = p)
    (hU : RowOK p U) :
    (two p U).Holds J ā ↔
      ∃ x y, x ≠ y ∧ row J U ā x ∧ row J U ā y ∧ ∀ z, row J U ā z → z = x ∨ z = y := by
  subst hp
  have hU1 := hU.2
  simp only [two, Fm.holds_ex, Fm.holds_and, Fm.holds_neg, Fm.holds_all, Fm.holds_imp,
    Fm.holds_or, List.append_assoc, List.cons_append, List.nil_append]
  simp only [holds_row hU1, holds_row0 hU1, holds_eqv2, holds_eqv3]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    exists_eq_left', List.take, List.cons_append, List.nil_append, sw_append_pair,
    sw_append_triple, List.append_cancel_left_eq, List.cons.injEq, true_and, and_true]
  constructor
  · rintro ⟨x, y, hxy, hx, hy, hz⟩
    refine ⟨x, y, fun h => hxy ⟨h.symm, h⟩, hx, hy, fun z h => ?_⟩
    rcases hz z h with h' | h'
    · exact Or.inl h'.1
    · exact Or.inr h'.1
  · rintro ⟨x, y, hxy, hx, hy, hz⟩
    refine ⟨x, y, fun h => hxy h.2, hx, hy, fun z h => ?_⟩
    rcases hz z h with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- The row `U` has exactly one element. -/
def one (p : ℕ) (U : Base σ) : Fm σ :=
  .and (.ex (.atom U p))
    (.all (.all (.imp (.and (.atom U p) (.atom U (p + 1))) (.atom (.eqv (p + 2)) (p + 1)))))

/-! ### Scoping and size -/

section Scoping

variable {N : ℕ}

@[simp] theorem ok_rel {R : σ.Sym} : (Base.rel R).OK ↔ 1 ≤ σ.arity R := Iff.rfl
@[simp] theorem ok_srel {R : σ.Sym} : (Base.srel R).OK ↔ 2 ≤ σ.arity R := Iff.rfl
@[simp] theorem ok_eqv {j : ℕ} : (Base.eqv j : Base σ).OK ↔ 2 ≤ j := Iff.rfl
@[simp] theorem ar_rel {R : σ.Sym} : (Base.rel R).ar = σ.arity R := rfl
@[simp] theorem ar_srel {R : σ.Sym} : (Base.srel R).ar = σ.arity R := rfl
@[simp] theorem ar_eqv {j : ℕ} : (Base.eqv j : Base σ).ar = j := rfl

@[simp] theorem scoped_all {φ : Fm σ} {k : ℕ} : (Fm.all φ).Scoped N k ↔ φ.Scoped N (k + 1) :=
  Iff.rfl
@[simp] theorem scoped_imp {φ ψ : Fm σ} {k : ℕ} :
    (Fm.imp φ ψ).Scoped N k ↔ φ.Scoped N k ∧ ψ.Scoped N k := Iff.rfl
@[simp] theorem scoped_iff {φ ψ : Fm σ} {k : ℕ} :
    (Fm.iff φ ψ).Scoped N k ↔ φ.Scoped N k ∧ ψ.Scoped N k := by
  simp only [Fm.iff, Fm.Scoped, scoped_imp]; tauto
@[simp] theorem scoped_or {φ ψ : Fm σ} {k : ℕ} :
    (Fm.or φ ψ).Scoped N k ↔ φ.Scoped N k ∧ ψ.Scoped N k := Iff.rfl
@[simp] theorem scoped_neg {φ : Fm σ} {k : ℕ} : (Fm.neg φ).Scoped N k ↔ φ.Scoped N k := Iff.rfl
@[simp] theorem scoped_and {φ ψ : Fm σ} {k : ℕ} :
    (Fm.and φ ψ).Scoped N k ↔ φ.Scoped N k ∧ ψ.Scoped N k := Iff.rfl
@[simp] theorem scoped_ex {φ : Fm σ} {k : ℕ} : (Fm.ex φ).Scoped N k ↔ φ.Scoped N (k + 1) :=
  Iff.rfl
@[simp] theorem scoped_swp {φ : Fm σ} {k : ℕ} :
    (Fm.swp φ).Scoped N k ↔ 2 ≤ k ∧ φ.Scoped N k := Iff.rfl
@[simp] theorem scoped_tt {k : ℕ} : (Fm.tt : Fm σ).Scoped N k ↔ k ≤ N := Iff.rfl
@[simp] theorem scoped_ff {k : ℕ} : (Fm.ff : Fm σ).Scoped N k ↔ k ≤ N := Iff.rfl
@[simp] theorem scoped_atom {b : Base σ} {i k : ℕ} :
    (Fm.atom b i).Scoped N k ↔ b.OK ∧ b.ar ≤ i + 1 ∧ i < k ∧ k ≤ N := Iff.rfl
theorem scoped_conj {Φ : List (Fm σ)} {k : ℕ} :
    (Fm.conj Φ).Scoped N k ↔ k ≤ N ∧ ∀ φ ∈ Φ, φ.Scoped N k := by
  induction Φ with
  | nil => simp [Fm.conj]
  | cons φ Φ ih =>
    simp only [Fm.conj, scoped_and, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
theorem scoped_disj {Φ : List (Fm σ)} {k : ℕ} :
    (Fm.disj Φ).Scoped N k ↔ k ≤ N ∧ ∀ φ ∈ Φ, φ.Scoped N k := by
  induction Φ with
  | nil => simp [Fm.disj]
  | cons φ Φ ih =>
    simp only [Fm.disj, scoped_or, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩

theorem rowOK_mono {p q : ℕ} {b : Base σ} (h : RowOK p b) (hpq : p ≤ q) : RowOK q b :=
  ⟨h.1, by have := h.2; omega⟩

theorem bij_scoped {p : ℕ} {U V : Base σ} {R : σ.Sym} (hU : RowOK p U) (hV : RowOK p V)
    (hR : σ.arity R = p + 2) (hN : p + 3 ≤ N) : ∀ φ ∈ bij p U V R, φ.Scoped N p := by
  obtain ⟨hU1, hU2⟩ := hU
  obtain ⟨hV1, hV2⟩ := hV
  simp only [bij, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    scoped_all, scoped_imp, scoped_and, scoped_atom, scoped_ex, ok_rel, ok_srel, ok_eqv, ar_rel, ar_srel, ar_eqv, hR, hU1, hV1,
    true_and]
  omega

theorem sum_scoped {p : ℕ} {W U V : Base σ} {W₁ W₂ R₁ R₂ : σ.Sym} (hW : RowOK p W)
    (hU : RowOK p U) (hV : RowOK p V) (h₁ : σ.arity W₁ = p + 1) (h₂ : σ.arity W₂ = p + 1)
    (hR₁ : σ.arity R₁ = p + 2) (hR₂ : σ.arity R₂ = p + 2) (hN : p + 3 ≤ N) :
    ∀ φ ∈ sum p W U V W₁ W₂ R₁ R₂, φ.Scoped N p := by
  have hW₁ : RowOK p (.rel W₁ : Base σ) := ⟨show 1 ≤ σ.arity W₁ by omega, by
    show σ.arity W₁ ≤ p + 1; omega⟩
  have hW₂ : RowOK p (.rel W₂ : Base σ) := ⟨show 1 ≤ σ.arity W₂ by omega, by
    show σ.arity W₂ ≤ p + 1; omega⟩
  intro φ hφ
  simp only [sum, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with ((rfl | rfl) | hφ) | hφ
  · obtain ⟨hW1, hW2⟩ := hW
    simp only [scoped_all, scoped_iff, scoped_or, scoped_atom, ok_rel, ok_srel, ok_eqv, ar_rel, ar_srel, ar_eqv, h₁, h₂, hW1,
      true_and]
    omega
  · simp only [scoped_all, scoped_neg, scoped_and, scoped_atom, ok_rel, ok_srel, ok_eqv, ar_rel, ar_srel, ar_eqv, h₁, h₂]
    omega
  · exact bij_scoped hW₁ hU hR₁ hN φ hφ
  · exact bij_scoped hW₂ hV hR₂ hN φ hφ

theorem prod_scoped {p : ℕ} {W U V : Base σ} {f M : σ.Sym} (hW : RowOK p W) (hU : RowOK p U)
    (hV : RowOK p V) (hf : σ.arity f = p + 2) (hM : σ.arity M = p + 3) (hN : p + 4 ≤ N) :
    ∀ φ ∈ prod p W U V f M, φ.Scoped N p := by
  have hsf : RowOK (p + 1) (.srel f : Base σ) := ⟨show 2 ≤ σ.arity f by omega, by
    show σ.arity f ≤ p + 1 + 1; omega⟩
  have hb := bij_scoped (N := N) hsf (rowOK_mono hV (Nat.le_succ p)) hM (by omega)
  obtain ⟨hW1, hW2⟩ := hW
  obtain ⟨hU1, hU2⟩ := hU
  intro φ hφ
  simp only [prod, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · simp only [scoped_all, scoped_imp, scoped_and, scoped_atom, ok_rel, ok_srel, ok_eqv, ar_rel, ar_srel, ar_eqv, hf, hW1, hU1,
      true_and]
    omega
  · simp only [scoped_all, scoped_imp, scoped_ex, scoped_atom, ok_rel, ok_srel, ok_eqv, ar_rel, ar_srel, ar_eqv, hf, hW1,
      true_and]
    omega
  · simp only [scoped_all, scoped_imp, scoped_and, scoped_atom, ok_rel, ok_srel, ok_eqv, ar_rel, ar_srel, ar_eqv, hf]
    omega
  · simp only [scoped_all, scoped_imp, scoped_atom, scoped_conj]
    exact ⟨⟨hU1, by omega, by omega, by omega⟩, by omega, hb⟩

theorem two_scoped {p : ℕ} {U : Base σ} (hU : RowOK p U) (hN : p + 3 ≤ N) :
    (two p U).Scoped N p := by
  obtain ⟨hU1, hU2⟩ := hU
  simp only [two, scoped_ex, scoped_and, scoped_neg, scoped_all, scoped_imp, scoped_or,
    scoped_atom, ok_rel, ok_srel, ok_eqv, ar_rel, ar_srel, ar_eqv, hU1, true_and]
  omega

theorem one_scoped {p : ℕ} {U : Base σ} (hU : RowOK p U) (hN : p + 2 ≤ N) :
    (one p U).Scoped N p := by
  obtain ⟨hU1, hU2⟩ := hU
  simp only [one, scoped_ex, scoped_and, scoped_all, scoped_imp, scoped_atom, ok_eqv, ar_eqv,
    hU1, true_and]
  omega

end Scoping

/-- The sum of the sizes of a list of formulas. -/
def fsize (Φ : List (Fm σ)) : ℕ := (Φ.map Fm.size).sum

@[simp] theorem fsize_nil : fsize ([] : List (Fm σ)) = 0 := rfl
@[simp] theorem fsize_cons (φ : Fm σ) (Φ : List (Fm σ)) : fsize (φ :: Φ) = φ.size + fsize Φ := rfl
@[simp] theorem fsize_append (Φ Ψ : List (Fm σ)) : fsize (Φ ++ Ψ) = fsize Φ + fsize Ψ := by
  simp [fsize]

theorem size_conj (Φ : List (Fm σ)) : (Fm.conj Φ).size = fsize Φ + Φ.length + 1 := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih => simp only [Fm.conj, Fm.size, ih, fsize_cons, List.length_cons]; omega

theorem size_disj (Φ : List (Fm σ)) : (Fm.disj Φ).size = fsize Φ + 4 * Φ.length + 2 := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih =>
    simp only [Fm.disj, Fm.or, Fm.size, ih, fsize_cons, List.length_cons]; omega

theorem fsize_bij (p : ℕ) (U V : Base σ) (R : σ.Sym) : fsize (bij p U V R) = 63 := by
  simp [bij, Fm.size, Fm.all, Fm.imp]

theorem fsize_sum (p : ℕ) (W U V : Base σ) (W₁ W₂ R₁ R₂ : σ.Sym) :
    fsize (sum p W U V W₁ W₂ R₁ R₂) = 157 := by
  simp only [sum, fsize_append, fsize_bij]
  simp [Fm.size, Fm.all, Fm.iff, Fm.imp, Fm.or]

theorem fsize_prod (p : ℕ) (W U V : Base σ) (f M : σ.Sym) : fsize (prod p W U V f M) = 114 := by
  simp only [prod, fsize_cons, fsize_nil, Fm.all, Fm.imp, Fm.size, size_conj, fsize_bij]
  simp [bij]

theorem size_two (p : ℕ) (U : Base σ) : (two p U).size = 22 := by
  simp [two, Fm.size, Fm.all, Fm.imp, Fm.or]

theorem size_one (p : ℕ) (U : Base σ) : (one p U).size = 16 := by
  simp [one, Fm.size, Fm.all, Fm.imp]

theorem one_iff {J : LInterp σ A} {p : ℕ} {U : Base σ} {ā : List A} (hp : ā.length = p)
    (hU : RowOK p U) :
    (one p U).Holds J ā ↔ (∃ x, row J U ā x) ∧ ∀ x y, row J U ā x → row J U ā y → x = y := by
  subst hp
  have hU1 := hU.2
  simp only [one, Fm.holds_ex, Fm.holds_and, Fm.holds_all, Fm.holds_imp, List.append_assoc,
    List.cons_append, List.nil_append]
  simp only [holds_row hU1, holds_row0 hU1, holds_eqv2]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    exists_eq_left', List.take, List.cons_append, List.nil_append, sw_append_pair,
    List.append_cancel_left_eq, List.cons.injEq, true_and, and_true, List.nil_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x y hx hy => (h2 x y ⟨hx, hy⟩).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x y h => ⟨(h2 x y h.1 h.2).symm, h2 x y h.1 h.2⟩⟩

end AlgLower

end OpenProblems
