import OpenProblems.GRA.Tuples
import Mathlib.Data.List.Forall2

/-!
# Facts at the end of a tuple, and similar tuples

This file prepares the small-model theorem for the ordered algebra `GRA(s, I, ¬, C, ∩, ∃)`
(R. Jaakkola, Master's thesis, Theorem 6.13). The information about a tuple `l` that the terms
without projection can see is:
* for each relation symbol `R`, the two facts `fact0 I R l` and `fact1 I R l`: `R` holds at `l`,
  respectively at `l` with its last two coordinates swapped, after padding to the arity of `R` by
  repeating the last coordinate;
* the 1-types of the coordinates of `l`.

The atomic terms of `GRA(s, I)` built from `R` express exactly these two facts:
`R(x₁, …, x_{k-2}, x_{k-1}, x_k, …, x_k)` and `R(x₁, …, x_{k-2}, x_k, x_{k-1}, …, x_{k-1})`.

Two tuples are *similar* (`Sim`) if their coordinates have the same 1-types and they agree on these
facts at their own length. Similarity is preserved
* by swapping the last two coordinates (`Sim.swap`),
* by repeating the last coordinate (`Sim.dup`), and
* by passing to the last coordinate (`Sim.last`).

`Sim.swap` and `Sim.dup` are the two parts of the thesis's Lemma 6.9 in corrected form. Its first
part concerns the swapped tuple `(a₁, …, a_{k-2}, a_k, a_{k-1})`. Read as a statement about the
tuple `(a₁, …, a_k, a_{k-1})` of length `k + 1`, the first part is false: a ternary `R` gives the
fact `R(a₁, a₂, a₁)` at `(a₁, a₂, a₁)`, while the type of `(a₁, a₂)` only records `R(a₁, a₂, a₂)`
and `R(a₂, a₁, a₁)`.
-/

universe u v

namespace OpenProblems

open Dissertation

namespace GRA

variable {τ : Vocab}

section Facts

variable {A : Type u} (I : τ.Interp A)

/-- `R` holds at `l`, padded to the arity of `R` by repeating the last coordinate. -/
def fact0 (R : τ.Sym) (l : List A) : Prop :=
  Term.Holds I (Term.atom R) (pad l (τ.arity R))

/-- `R` holds at `l` with its last two coordinates swapped, padded as in `fact0`. -/
def fact1 (R : τ.Sym) (l : List A) : Prop :=
  fact0 I R (sw l)

variable {I}

theorem fact0_length {R : τ.Sym} {l : List A} (h : fact0 I R l) : l.length ≤ τ.arity R := by
  have h1 : (pad l (τ.arity R)).length = τ.arity R := Term.holds_length _ h
  have h2 := length_le_length_pad l (τ.arity R)
  omega

theorem fact1_length {R : τ.Sym} {l : List A} (h : fact1 I R l) : l.length ≤ τ.arity R := by
  have := fact0_length h
  rwa [length_sw] at this

theorem holds_atom_iff {R : τ.Sym} {l : List A} :
    Term.Holds I (Term.atom R) l ↔ l.length = τ.arity R ∧ fact0 I R l := by
  constructor
  · intro h
    have hl : l.length = τ.arity R := Term.holds_length _ h
    refine ⟨hl, ?_⟩
    unfold fact0
    rw [pad_of_length_eq hl]
    exact h
  · rintro ⟨hl, h⟩
    unfold fact0 at h
    rwa [pad_of_length_eq hl] at h

theorem fact0_dup {R : τ.Sym} (l : List A) (x : A) :
    fact0 I R (l ++ [x, x]) ↔ l.length + 2 ≤ τ.arity R ∧ fact0 I R (l ++ [x]) := by
  constructor
  · intro h
    have h2 := fact0_length h
    simp only [List.length_append, List.length_cons, List.length_nil] at h2
    refine ⟨by omega, ?_⟩
    unfold fact0 at h ⊢
    rwa [pad_snoc_dup l x _ (by omega)] at h
  · rintro ⟨h2, h⟩
    unfold fact0 at h ⊢
    rwa [pad_snoc_dup l x _ h2]

theorem fact1_dup {R : τ.Sym} (l : List A) (x : A) :
    fact1 I R (l ++ [x, x]) ↔ fact0 I R (l ++ [x, x]) := by
  unfold fact1
  rw [sw_append_pair]

theorem fact1_singleton {R : τ.Sym} (x : A) : fact1 I R [x] ↔ fact0 I R [x] := by
  unfold fact1
  rw [sw_of_length_lt (by simp)]

theorem fact1_nil {R : τ.Sym} : fact1 I R ([] : List A) ↔ fact0 I R [] := by
  unfold fact1
  rw [sw_of_length_lt (by simp)]

theorem fact1_sw {R : τ.Sym} (l : List A) : fact1 I R (sw l) ↔ fact0 I R l := by
  unfold fact1
  rw [sw_sw]

theorem fact0_append_pair_swap {R : τ.Sym} (l : List A) (a b : A) :
    fact0 I R (l ++ [b, a]) ↔ fact1 I R (l ++ [a, b]) := by
  unfold fact1
  rw [sw_append_pair]

end Facts

section Forall₂

variable {A : Type u} {B : Type v} {R : B → A → Prop}

theorem forall₂_snoc_left {e : List B} {x : B} {a : List A}
    (h : List.Forall₂ R (e ++ [x]) a) : ∃ a' y, a = a' ++ [y] ∧ List.Forall₂ R e a' ∧ R x y := by
  have h' : List.Forall₂ R (e ++ [x]).reverse a.reverse := List.forall₂_reverse_iff.mpr h
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at h'
  obtain ⟨y, t, hxy, ht, ha⟩ := List.forall₂_cons_left_iff.mp h'
  refine ⟨t.reverse, y, ?_, ?_, hxy⟩
  · rw [← List.reverse_reverse a, ha]
    simp
  · rw [← List.forall₂_reverse_iff, List.reverse_reverse]
    exact ht

theorem forall₂_snoc {e : List B} {a : List A} {x : B} {y : A}
    (h : List.Forall₂ R e a) (hxy : R x y) : List.Forall₂ R (e ++ [x]) (a ++ [y]) :=
  List.rel_append h (List.Forall₂.cons hxy List.Forall₂.nil)

theorem forall₂_snoc_iff {e : List B} {a : List A} {x : B} {y : A} :
    List.Forall₂ R (e ++ [x]) (a ++ [y]) ↔ List.Forall₂ R e a ∧ R x y := by
  constructor
  · intro h
    obtain ⟨a', y', ha, h1, h2⟩ := forall₂_snoc_left h
    obtain ⟨rfl, h3⟩ := List.append_inj' ha (by simp)
    simp only [List.cons.injEq, and_true] at h3
    subst h3
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact forall₂_snoc h1 h2

end Forall₂

section Sim

variable {A : Type u} {B : Type v} (S : τ.Sym → Prop) (J : τ.Interp B) (I : τ.Interp A)

/-- The elements `x` of `(B, J)` and `y` of `(A, I)` have the same 1-type with respect to the
symbols in `S`. -/
def SameOne (x : B) (y : A) : Prop :=
  ∀ R, S R → (fact0 J R [x] ↔ fact0 I R [y])

/-- Similar tuples, with respect to the symbols in `S`: their coordinates have the same 1-types,
and they agree on the facts at their own length. -/
structure Sim (e : List B) (a : List A) : Prop where
  one : List.Forall₂ (SameOne S J I) e a
  zero : ∀ R, S R → (fact0 J R e ↔ fact0 I R a)
  first : ∀ R, S R → (fact1 J R e ↔ fact1 I R a)

variable {S J I}

namespace Sim

theorem length_eq {e : List B} {a : List A} (h : Sim S J I e a) : e.length = a.length :=
  h.one.length_eq

theorem nil (h : ∀ R, S R → (fact0 J R [] ↔ fact0 I R [])) : Sim S J I [] [] :=
  ⟨List.Forall₂.nil, h, fun R hR => by rw [fact1_nil, fact1_nil]; exact h R hR⟩

theorem atom {e : List B} {a : List A} (h : Sim S J I e a) {R : τ.Sym} (hR : S R) :
    Term.Holds J (Term.atom R) e ↔ Term.Holds I (Term.atom R) a := by
  rw [holds_atom_iff, holds_atom_iff, h.length_eq, h.zero R hR]

/-- Similarity is preserved by swapping the last two coordinates (Lemma 6.9 of the thesis, first
part, corrected). -/
theorem swap {e : List B} {a : List A} (h : Sim S J I e a) : Sim S J I (sw e) (sw a) := by
  refine ⟨?_, fun R hR => h.first R hR, fun R hR => ?_⟩
  · by_cases h2 : 2 ≤ e.length
    · obtain ⟨e', x1, x2, rfl⟩ := exists_append_pair h2
      have h1 := h.one
      rw [show e' ++ [x1, x2] = (e' ++ [x1]) ++ [x2] by simp] at h1
      obtain ⟨a1, y2, rfl, h1', hx2⟩ := forall₂_snoc_left h1
      obtain ⟨a', y1, rfl, h0, hx1⟩ := forall₂_snoc_left h1'
      rw [sw_append_pair, show a' ++ [y1] ++ [y2] = a' ++ [y1, y2] by simp, sw_append_pair,
        show e' ++ [x2, x1] = (e' ++ [x2]) ++ [x1] by simp,
        show a' ++ [y2, y1] = (a' ++ [y2]) ++ [y1] by simp]
      exact forall₂_snoc (forall₂_snoc h0 hx2) hx1
    · have hl := h.length_eq
      rw [sw_of_length_lt (l := e) (by omega), sw_of_length_lt (l := a) (by omega)]
      exact h.one
  · rw [fact1_sw, fact1_sw]
    exact h.zero R hR

/-- Similarity is preserved by repeating the last coordinate (Lemma 6.9 of the thesis, second
part). -/
theorem dup {e : List B} {a : List A} {x : B} {y : A} (h : Sim S J I (e ++ [x]) (a ++ [y])) :
    Sim S J I (e ++ [x, x]) (a ++ [y, y]) := by
  have hl : e.length = a.length := by
    have := h.length_eq
    simp only [List.length_append, List.length_singleton] at this
    omega
  obtain ⟨-, hxy⟩ := forall₂_snoc_iff.mp h.one
  refine ⟨?_, fun R hR => ?_, fun R hR => ?_⟩
  · rw [show e ++ [x, x] = (e ++ [x]) ++ [x] by simp,
      show a ++ [y, y] = (a ++ [y]) ++ [y] by simp]
    exact forall₂_snoc h.one hxy
  · rw [fact0_dup, fact0_dup, hl, h.zero R hR]
  · rw [fact1_dup, fact1_dup, fact0_dup, fact0_dup, hl, h.zero R hR]

/-- Similarity passes to the last coordinates. -/
theorem last {e : List B} {a : List A} {x : B} {y : A} (h : Sim S J I (e ++ [x]) (a ++ [y])) :
    Sim S J I [x] [y] := by
  obtain ⟨-, hxy⟩ := forall₂_snoc_iff.mp h.one
  exact ⟨List.Forall₂.cons hxy List.Forall₂.nil, hxy, fun R hR => by
    rw [fact1_singleton, fact1_singleton]
    exact hxy R hR⟩

theorem snoc_decomp {e : List B} {a : List A} {x : B} (h : Sim S J I (e ++ [x]) a) :
    ∃ a' y, a = a' ++ [y] := by
  obtain ⟨a', y, rfl, -, -⟩ := forall₂_snoc_left h.one
  exact ⟨a', y, rfl⟩

theorem snoc_decomp' {e : List B} {a : List A} {y : A} (h : Sim S J I e (a ++ [y])) :
    ∃ e' x, e = e' ++ [x] := by
  rcases eq_nil_or_snoc e with rfl | ⟨e', x, rfl⟩
  · have := h.length_eq
    simp at this
  · exact ⟨e', x, rfl⟩

end Sim

end Sim

end GRA

end OpenProblems
