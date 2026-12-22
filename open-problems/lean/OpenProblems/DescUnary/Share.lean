import OpenProblems.DescUnary.Prenex
import Mathlib.Data.List.GetD

/-!
# 015: a single occurrence of a table (Lemma `una:lem:share`)

Lemma `una:lem:share` of the manuscript: let `Φ(R)` be a first-order formula of size `L` in
negation normal form in which a binary predicate `R` occurs only positively, and let `D(u, v)` be a
formula, possibly with free parameters. On domains of size at least two, `Φ` with `R` interpreted
by `D` is expressible by a formula of size `|D| + O(L + 1)` using at most one occurrence of `D`.

Formalization.
* `withR τ` is `τ` with one extra binary symbol `R` (the symbol `none`), and `expand I Rel`
  interprets `R` by the relation `Rel`. `PosR Φ` says that `R` occurs only positively in `Φ`.
* `fill D Θ` replaces every occurrence of `R` in `Θ` by `D`, and `nR Θ` counts the occurrences of
  `R` in `Θ`. A formula using one occurrence of `D` is `fill D Θ` with `nR Θ = 1`.
* `Φ` with `R` interpreted by `D` is read semantically: `R(a, b)` means that `D` holds when `u` is
  assigned `a`, `v` is assigned `b`, and the parameters of `D` keep their values from the outer
  assignment.

`share` proves the lemma with the explicit bound `|D| + 8L + 7`. The argument variables `u ≠ v`
of `D` are placeholders for the arguments of `R` and are assumed not to occur free in `Φ`.
The construction is the one of the manuscript: the prenex form `Q z̄ θ` of `Φ` (file `Prenex`), a
fresh variable `c`, marks `vᵢ = c` in place of the occurrences `R(sᵢ, tᵢ)` of `R` in `θ`, and the
single check `∀u ∀v [⋀ᵢ (vᵢ ≠ c ∨ u ≠ sᵢ ∨ v ≠ tᵢ) ∨ D(u, v)]`.
-/

universe w

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

variable {τ : Vocab}

/-! ## The vocabulary with one more binary symbol -/

/-- The vocabulary `τ` together with one new binary symbol `R`, represented by `none`. -/
abbrev withR (τ : Vocab) : Vocab where
  Sym := Option τ.Sym
  arity R := R.elim 2 τ.arity

/-- The first argument place of `R`. -/
def i0 : Fin ((withR τ).arity none) := ⟨0, show 0 < 2 by omega⟩

/-- The second argument place of `R`. -/
def i1 : Fin ((withR τ).arity none) := ⟨1, show 1 < 2 by omega⟩

/-- The atom `R(x, y)`. -/
def rAtom (x y : ℕ) : Fml (withR τ) := .rel none fun i => if i.val = 0 then x else y

/-- The expansion of `(A, I)` that interprets `R` by `Rel`. -/
def expand {A : Type*} (I : τ.Interp A) (Rel : A → A → Prop) : (withR τ).Interp A := fun R =>
  match R with
  | none => fun xs => Rel (xs i0) (xs i1)
  | some R => I R

theorem holds_rAtom {A : Type*} (I : τ.Interp A) (Rel : A → A → Prop) (x y : ℕ) (s : ℕ → A) :
    (rAtom x y : Fml (withR τ)).Holds (expand I Rel) s ↔ Rel (s x) (s y) := by
  show Rel (s (if (0 : ℕ) = 0 then x else y)) (s (if (1 : ℕ) = 0 then x else y)) ↔ _
  simp

theorem free_rAtom (x y z : ℕ) : (rAtom x y : Fml (withR τ)).Free z → z = x ∨ z = y := by
  rintro ⟨i, hi⟩
  by_cases h : i.val = 0
  · left; rw [← hi]; simp [h]
  · right; rw [← hi]; simp [h]

/-- `τ`-formulas as `withR τ`-formulas. -/
def lift : Fml τ → Fml (withR τ)
  | .rel R xs => .rel (some R) xs
  | .nrel R xs => .nrel (some R) xs
  | .eq x y => .eq x y
  | .neq x y => .neq x y
  | .and φ ψ => .and (lift φ) (lift ψ)
  | .or φ ψ => .or (lift φ) (lift ψ)
  | .ex x φ => .ex x (lift φ)
  | .all x φ => .all x (lift φ)

/-- `R` occurs only positively. -/
def PosR : Fml (withR τ) → Prop
  | .rel _ _ => True
  | .nrel none _ => False
  | .nrel (some _) _ => True
  | .eq _ _ => True
  | .neq _ _ => True
  | .and φ ψ => PosR φ ∧ PosR ψ
  | .or φ ψ => PosR φ ∧ PosR ψ
  | .ex _ φ => PosR φ
  | .all _ φ => PosR φ

/-- The number of occurrences of `R`. -/
def nR : Fml (withR τ) → ℕ
  | .rel none _ => 1
  | .rel (some _) _ => 0
  | .nrel none _ => 1
  | .nrel (some _) _ => 0
  | .eq _ _ => 0
  | .neq _ _ => 0
  | .and φ ψ => nR φ + nR ψ
  | .or φ ψ => nR φ + nR ψ
  | .ex _ φ => nR φ
  | .all _ φ => nR φ

/-- Every occurrence of `R` replaced by `D`. -/
def fill (D : Fml τ) : Fml (withR τ) → Fml τ
  | .rel none _ => D
  | .rel (some R) xs => .rel R xs
  | .nrel none _ => D
  | .nrel (some R) xs => .nrel R xs
  | .eq x y => .eq x y
  | .neq x y => .neq x y
  | .and φ ψ => .and (fill D φ) (fill D ψ)
  | .or φ ψ => .or (fill D φ) (fill D ψ)
  | .ex x φ => .ex x (fill D φ)
  | .all x φ => .all x (fill D φ)

/-- The positive occurrences `R(s, t)`, as the list of argument pairs, from left to right. -/
def occR : Fml (withR τ) → List (ℕ × ℕ)
  | .rel none xs => [(xs i0, xs i1)]
  | .rel (some _) _ => []
  | .nrel _ _ => []
  | .eq _ _ => []
  | .neq _ _ => []
  | .and φ ψ => occR φ ++ occR ψ
  | .or φ ψ => occR φ ++ occR ψ
  | .ex _ φ => occR φ
  | .all _ φ => occR φ

/-! ## Lifting -/

section Lift

variable {A : Type*} (I : τ.Interp A) (Rel : A → A → Prop)

theorem holds_lift (φ : Fml τ) : ∀ s, (lift φ).Holds (expand I Rel) s ↔ φ.Holds I s := by
  induction φ with
  | rel R xs => intro s; exact Iff.rfl
  | nrel R xs => intro s; exact Iff.rfl
  | eq x y => intro s; exact Iff.rfl
  | neq x y => intro s; exact Iff.rfl
  | and φ ψ ihφ ihψ => intro s; simp only [lift, Fml.Holds, ihφ, ihψ]
  | or φ ψ ihφ ihψ => intro s; simp only [lift, Fml.Holds, ihφ, ihψ]
  | ex x φ ih => intro s; simp only [lift, Fml.Holds, ih]
  | all x φ ih => intro s; simp only [lift, Fml.Holds, ih]

theorem size_lift (φ : Fml τ) : (lift φ).size = φ.size := by
  induction φ with
  | rel R xs => rfl
  | nrel R xs => rfl
  | eq x y => rfl
  | neq x y => rfl
  | and φ ψ ihφ ihψ => simp only [lift, Fml.size, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [lift, Fml.size, ihφ, ihψ]
  | ex x φ ih => simp only [lift, Fml.size, ih]
  | all x φ ih => simp only [lift, Fml.size, ih]

theorem free_lift (φ : Fml τ) (z : ℕ) : (lift φ).Free z ↔ φ.Free z := by
  induction φ with
  | rel R xs => exact Iff.rfl
  | nrel R xs => exact Iff.rfl
  | eq x y => exact Iff.rfl
  | neq x y => exact Iff.rfl
  | and φ ψ ihφ ihψ => simp only [lift, Fml.Free, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [lift, Fml.Free, ihφ, ihψ]
  | ex x φ ih => simp only [lift, Fml.Free, ih]
  | all x φ ih => simp only [lift, Fml.Free, ih]

theorem posR_lift (φ : Fml τ) : PosR (lift φ) := by
  induction φ with
  | rel R xs => trivial
  | nrel R xs => trivial
  | eq x y => trivial
  | neq x y => trivial
  | and φ ψ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | or φ ψ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | ex x φ ih => exact ih
  | all x φ ih => exact ih

theorem nR_lift (φ : Fml τ) : nR (lift φ) = 0 := by
  induction φ with
  | rel R xs => rfl
  | nrel R xs => rfl
  | eq x y => rfl
  | neq x y => rfl
  | and φ ψ ihφ ihψ => simp only [lift, nR, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [lift, nR, ihφ, ihψ]
  | ex x φ ih => simp only [lift, nR, ih]
  | all x φ ih => simp only [lift, nR, ih]

theorem fill_lift (D : Fml τ) (φ : Fml τ) : fill D (lift φ) = φ := by
  induction φ with
  | rel R xs => rfl
  | nrel R xs => rfl
  | eq x y => rfl
  | neq x y => rfl
  | and φ ψ ihφ ihψ => simp only [lift, fill, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [lift, fill, ihφ, ihψ]
  | ex x φ ih => simp only [lift, fill, ih]
  | all x φ ih => simp only [lift, fill, ih]

end Lift

/-! ## Filling formulas without `R` -/

section Fill

variable {A : Type*} (I : τ.Interp A) (Rel : A → A → Prop) (D : Fml τ)

theorem holds_fill_noR (θ : Fml (withR τ)) :
    nR θ = 0 → ∀ s, ((fill D θ).Holds I s ↔ θ.Holds (expand I Rel) s) := by
  induction θ with
  | rel R xs =>
    cases R with
    | none => intro h; simp [nR] at h
    | some R => intro _ s; exact Iff.rfl
  | nrel R xs =>
    cases R with
    | none => intro h; simp [nR] at h
    | some R => intro _ s; exact Iff.rfl
  | eq x y => intro _ s; exact Iff.rfl
  | neq x y => intro _ s; exact Iff.rfl
  | and φ ψ ihφ ihψ =>
    intro h s
    simp only [nR] at h
    simp only [fill, Fml.Holds, ihφ (by omega) s, ihψ (by omega) s]
  | or φ ψ ihφ ihψ =>
    intro h s
    simp only [nR] at h
    simp only [fill, Fml.Holds, ihφ (by omega) s, ihψ (by omega) s]
  | ex x φ ih =>
    intro h s
    exact exists_congr fun a => ih h _
  | all x φ ih =>
    intro h s
    exact forall_congr' fun a => ih h _

theorem size_fill_noR (θ : Fml (withR τ)) : nR θ = 0 → (fill D θ).size = θ.size := by
  induction θ with
  | rel R xs =>
    cases R with
    | none => intro h; simp [nR] at h
    | some R => intro _; rfl
  | nrel R xs =>
    cases R with
    | none => intro h; simp [nR] at h
    | some R => intro _; rfl
  | eq x y => intro _; rfl
  | neq x y => intro _; rfl
  | and φ ψ ihφ ihψ =>
    intro h
    simp only [nR] at h
    simp only [fill, Fml.size, ihφ (by omega), ihψ (by omega)]
  | or φ ψ ihφ ihψ =>
    intro h
    simp only [nR] at h
    simp only [fill, Fml.size, ihφ (by omega), ihψ (by omega)]
  | ex x φ ih => intro h; simp only [fill, Fml.size, ih h]
  | all x φ ih => intro h; simp only [fill, Fml.size, ih h]

theorem free_fill_noR (θ : Fml (withR τ)) (z : ℕ) :
    nR θ = 0 → ((fill D θ).Free z ↔ θ.Free z) := by
  induction θ with
  | rel R xs =>
    cases R with
    | none => intro h; simp [nR] at h
    | some R => intro _; exact Iff.rfl
  | nrel R xs =>
    cases R with
    | none => intro h; simp [nR] at h
    | some R => intro _; exact Iff.rfl
  | eq x y => intro _; exact Iff.rfl
  | neq x y => intro _; exact Iff.rfl
  | and φ ψ ihφ ihψ =>
    intro h
    simp only [nR] at h
    simp only [fill, Fml.Free, ihφ (by omega), ihψ (by omega)]
  | or φ ψ ihφ ihψ =>
    intro h
    simp only [nR] at h
    simp only [fill, Fml.Free, ihφ (by omega), ihψ (by omega)]
  | ex x φ ih => intro h; simp only [fill, Fml.Free, ih h]
  | all x φ ih => intro h; simp only [fill, Fml.Free, ih h]

theorem fill_toFml (p : List (Bool × ℕ)) (θ : Fml (withR τ)) :
    fill D (toFml p θ) = toFml p (fill D θ) := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    obtain ⟨b, x⟩ := q
    cases b <;> simp only [toFml, fill, ih]

theorem fill_exL (xs : List ℕ) (θ : Fml (withR τ)) : fill D (exL xs θ) = exL xs (fill D θ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [exL, fill, ih]

theorem fill_andC (l : List (Fml (withR τ))) :
    ∀ φ, fill D (andC φ l) = andC (fill D φ) (l.map (fill D)) := by
  induction l with
  | nil => intro φ; rfl
  | cons ψ l ih => intro φ; simp only [andC, fill, ih, List.map_cons]

theorem fill_bigAnd (l : List (Fml (withR τ))) :
    fill D (bigAnd l) = bigAnd (l.map (fill D)) := by
  cases l with
  | nil => rfl
  | cons φ l => simp only [bigAnd, fill_andC, List.map_cons]

theorem nR_andC (l : List (Fml (withR τ))) (hl : ∀ θ ∈ l, nR θ = 0) :
    ∀ φ, nR φ = 0 → nR (andC φ l) = 0 := by
  induction l with
  | nil => intro φ h; exact h
  | cons ψ l ih =>
    intro φ h
    simp only [andC, nR, h, Nat.zero_add]
    exact ih (fun θ hθ => hl θ (List.mem_cons_of_mem _ hθ)) ψ (hl ψ List.mem_cons_self)

theorem nR_bigAnd (l : List (Fml (withR τ))) (hl : ∀ θ ∈ l, nR θ = 0) : nR (bigAnd l) = 0 := by
  cases l with
  | nil => rfl
  | cons φ l =>
    exact nR_andC l (fun θ hθ => hl θ (List.mem_cons_of_mem _ hθ)) φ (hl φ List.mem_cons_self)

theorem nR_toFml (p : List (Bool × ℕ)) (θ : Fml (withR τ)) : nR (toFml p θ) = nR θ := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    obtain ⟨b, x⟩ := q
    cases b <;> simp only [toFml, nR, ih]

theorem nR_exL (xs : List ℕ) (θ : Fml (withR τ)) : nR (exL xs θ) = nR θ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [exL, nR, ih]

end Fill

/-! ## Occurrences of `R` -/

theorem length_occR_le (θ : Fml (withR τ)) : (occR θ).length ≤ θ.size := by
  induction θ with
  | rel R xs => cases R <;> simp [occR, Fml.size]
  | nrel R xs => simp [occR]
  | eq x y => simp [occR]
  | neq x y => simp [occR]
  | and φ ψ ihφ ihψ => simp only [occR, List.length_append, Fml.size]; omega
  | or φ ψ ihφ ihψ => simp only [occR, List.length_append, Fml.size]; omega
  | ex x φ ih => simp only [occR, Fml.size]; omega
  | all x φ ih => simp only [occR, Fml.size]; omega

/-- The arguments of an occurrence of `R` in a quantifier-free formula are free in it. -/
theorem free_of_mem_occR (θ : Fml (withR τ)) : QF θ → ∀ p ∈ occR θ, θ.Free p.1 ∧ θ.Free p.2 := by
  induction θ with
  | rel R xs =>
    cases R with
    | none =>
      intro _ p hp
      simp only [occR, List.mem_singleton] at hp
      subst hp
      exact ⟨⟨i0, rfl⟩, ⟨i1, rfl⟩⟩
    | some R => intro _ p hp; simp [occR] at hp
  | nrel R xs => intro _ p hp; simp [occR] at hp
  | eq x y => intro _ p hp; simp [occR] at hp
  | neq x y => intro _ p hp; simp [occR] at hp
  | and φ ψ ihφ ihψ =>
    intro hθ p hp
    simp only [occR, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ⟨Or.inl (ihφ hθ.1 p hp).1, Or.inl (ihφ hθ.1 p hp).2⟩
    · exact ⟨Or.inr (ihψ hθ.2 p hp).1, Or.inr (ihψ hθ.2 p hp).2⟩
  | or φ ψ ihφ ihψ =>
    intro hθ p hp
    simp only [occR, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ⟨Or.inl (ihφ hθ.1 p hp).1, Or.inl (ihφ hθ.1 p hp).2⟩
    · exact ⟨Or.inr (ihψ hθ.2 p hp).1, Or.inr (ihψ hθ.2 p hp).2⟩
  | ex x φ _ => intro hθ; exact hθ.elim
  | all x φ _ => intro hθ; exact hθ.elim

theorem posR_pnx (φ : Fml (withR τ)) : PosR φ → ∀ ρ n, PosR (pnx φ ρ n).2.1 := by
  induction φ with
  | rel R xs => intro _ ρ n; trivial
  | nrel R xs =>
    cases R with
    | none => intro h; exact h.elim
    | some R => intro _ ρ n; trivial
  | eq x y => intro _ ρ n; trivial
  | neq x y => intro _ ρ n; trivial
  | and φ ψ ihφ ihψ => intro h ρ n; exact ⟨ihφ h.1 ρ n, ihψ h.2 ρ _⟩
  | or φ ψ ihφ ihψ => intro h ρ n; exact ⟨ihφ h.1 ρ n, ihψ h.2 ρ _⟩
  | ex x φ ih => intro h ρ n; exact ih h _ _
  | all x φ ih => intro h ρ n; exact ih h _ _

/-! ## Marking the occurrences of `R` -/

/-- The `i`-th occurrence of `R` (counting from `k`) replaced by `b + i = c`. -/
def markR (c b : ℕ) : Fml (withR τ) → ℕ → Fml (withR τ)
  | .rel none _, k => .eq (b + k) c
  | .rel (some R) xs, _ => .rel (some R) xs
  | .nrel R xs, _ => .nrel R xs
  | .eq x y, _ => .eq x y
  | .neq x y, _ => .neq x y
  | .and φ ψ, k => .and (markR c b φ k) (markR c b ψ (k + (occR φ).length))
  | .or φ ψ, k => .or (markR c b φ k) (markR c b ψ (k + (occR φ).length))
  | .ex x φ, k => .ex x (markR c b φ k)
  | .all x φ, k => .all x (markR c b φ k)

theorem size_markR (c b : ℕ) (θ : Fml (withR τ)) : ∀ k, (markR c b θ k).size = θ.size := by
  induction θ with
  | rel R xs => cases R <;> intro k <;> rfl
  | nrel R xs => intro k; rfl
  | eq x y => intro k; rfl
  | neq x y => intro k; rfl
  | and φ ψ ihφ ihψ => intro k; simp only [markR, Fml.size, ihφ, ihψ]
  | or φ ψ ihφ ihψ => intro k; simp only [markR, Fml.size, ihφ, ihψ]
  | ex x φ ih => intro k; simp only [markR, Fml.size, ih]
  | all x φ ih => intro k; simp only [markR, Fml.size, ih]

theorem nR_markR (c b : ℕ) (θ : Fml (withR τ)) : PosR θ → ∀ k, nR (markR c b θ k) = 0 := by
  induction θ with
  | rel R xs => cases R <;> intro _ k <;> rfl
  | nrel R xs =>
    cases R with
    | none => intro h; exact h.elim
    | some R => intro _ k; rfl
  | eq x y => intro _ k; rfl
  | neq x y => intro _ k; rfl
  | and φ ψ ihφ ihψ => intro h k; simp only [markR, nR, ihφ h.1, ihψ h.2]
  | or φ ψ ihφ ihψ => intro h k; simp only [markR, nR, ihφ h.1, ihψ h.2]
  | ex x φ ih => intro h k; simp only [markR, nR, ih h]
  | all x φ ih => intro h k; simp only [markR, nR, ih h]

theorem free_markR (c b : ℕ) (θ : Fml (withR τ)) : ∀ k z, (markR c b θ k).Free z →
    θ.Free z ∨ z = c ∨ (b + k ≤ z ∧ z < b + k + (occR θ).length) := by
  induction θ with
  | rel R xs =>
    cases R with
    | none =>
      intro k z hz
      rcases hz with hz | hz
      · right; right; simp only [occR, List.length_singleton]; omega
      · right; left; exact hz.symm
    | some R => intro k z hz; exact Or.inl hz
  | nrel R xs => intro k z hz; exact Or.inl hz
  | eq x y => intro k z hz; exact Or.inl hz
  | neq x y => intro k z hz; exact Or.inl hz
  | and φ ψ ihφ ihψ =>
    intro k z hz
    simp only [occR, List.length_append]
    rcases hz with hz | hz
    · rcases ihφ k z hz with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · right; right; omega
    · rcases ihψ _ z hz with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · right; right; omega
  | or φ ψ ihφ ihψ =>
    intro k z hz
    simp only [occR, List.length_append]
    rcases hz with hz | hz
    · rcases ihφ k z hz with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · right; right; omega
    · rcases ihψ _ z hz with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · right; right; omega
  | ex x φ ih =>
    intro k z hz
    rcases ih k z hz.2 with h | h | h
    · exact Or.inl ⟨hz.1, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  | all x φ ih =>
    intro k z hz
    rcases ih k z hz.2 with h | h | h
    · exact Or.inl ⟨hz.1, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

section Marks

variable {A : Type*} (I : τ.Interp A) (Rel : A → A → Prop)

/-- If the marks are the truth values of the occurrences, marking does not change the meaning. -/
theorem holds_markR_iff (c b : ℕ) (θ : Fml (withR τ)) :
    QF θ → ∀ (k : ℕ) (s : ℕ → A), (∀ i < (occR θ).length,
      (s (b + (k + i)) = s c ↔
        Rel (s ((occR θ).getD i (0, 0)).1) (s ((occR θ).getD i (0, 0)).2))) →
      ((markR c b θ k).Holds (expand I Rel) s ↔ θ.Holds (expand I Rel) s) := by
  induction θ with
  | rel R xs =>
    cases R with
    | none =>
      intro _ k s h
      have := h 0 (by simp [occR])
      simp only [occR, List.getD_cons_zero, Nat.add_zero] at this
      exact this
    | some R => intro _ k s _; exact Iff.rfl
  | nrel R xs => intro _ k s _; exact Iff.rfl
  | eq x y => intro _ k s _; exact Iff.rfl
  | neq x y => intro _ k s _; exact Iff.rfl
  | and φ ψ ihφ ihψ =>
    intro hθ k s h
    have h1 := ihφ hθ.1 k s (fun i hi => by
      have := h i (by simp only [occR, List.length_append]; omega)
      simpa only [occR, List.getD_append _ _ _ _ hi] using this)
    have h2 := ihψ hθ.2 (k + (occR φ).length) s (fun i hi => by
      have := h ((occR φ).length + i) (by simp only [occR, List.length_append]; omega)
      rw [show b + (k + ((occR φ).length + i)) = b + (k + (occR φ).length + i) by omega] at this
      simpa only [occR, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] using this)
    simp only [markR, Fml.Holds, h1, h2]
  | or φ ψ ihφ ihψ =>
    intro hθ k s h
    have h1 := ihφ hθ.1 k s (fun i hi => by
      have := h i (by simp only [occR, List.length_append]; omega)
      simpa only [occR, List.getD_append _ _ _ _ hi] using this)
    have h2 := ihψ hθ.2 (k + (occR φ).length) s (fun i hi => by
      have := h ((occR φ).length + i) (by simp only [occR, List.length_append]; omega)
      rw [show b + (k + ((occR φ).length + i)) = b + (k + (occR φ).length + i) by omega] at this
      simpa only [occR, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] using this)
    simp only [markR, Fml.Holds, h1, h2]
  | ex x φ _ => intro hθ; exact hθ.elim
  | all x φ _ => intro hθ; exact hθ.elim

/-- If every occurrence marked true holds, the marked formula implies the original one
(`R` occurs only positively). -/
theorem holds_of_markR (c b : ℕ) (θ : Fml (withR τ)) :
    QF θ → PosR θ → ∀ (k : ℕ) (s : ℕ → A), (∀ i < (occR θ).length,
      s (b + (k + i)) = s c →
        Rel (s ((occR θ).getD i (0, 0)).1) (s ((occR θ).getD i (0, 0)).2)) →
      (markR c b θ k).Holds (expand I Rel) s → θ.Holds (expand I Rel) s := by
  induction θ with
  | rel R xs =>
    cases R with
    | none =>
      intro _ _ k s h hm
      have := h 0 (by simp [occR])
      simp only [occR, List.getD_cons_zero, Nat.add_zero] at this
      exact this hm
    | some R => intro _ _ k s _ hm; exact hm
  | nrel R xs =>
    cases R with
    | none => intro _ hpos; exact hpos.elim
    | some R => intro _ _ k s _ hm; exact hm
  | eq x y => intro _ _ k s _ hm; exact hm
  | neq x y => intro _ _ k s _ hm; exact hm
  | and φ ψ ihφ ihψ =>
    intro hθ hpos k s h hm
    have h1 := ihφ hθ.1 hpos.1 k s (fun i hi => by
      have := h i (by simp only [occR, List.length_append]; omega)
      simpa only [occR, List.getD_append _ _ _ _ hi] using this)
    have h2 := ihψ hθ.2 hpos.2 (k + (occR φ).length) s (fun i hi => by
      have := h ((occR φ).length + i) (by simp only [occR, List.length_append]; omega)
      rw [show b + (k + ((occR φ).length + i)) = b + (k + (occR φ).length + i) by omega] at this
      simpa only [occR, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] using this)
    exact ⟨h1 hm.1, h2 hm.2⟩
  | or φ ψ ihφ ihψ =>
    intro hθ hpos k s h hm
    have h1 := ihφ hθ.1 hpos.1 k s (fun i hi => by
      have := h i (by simp only [occR, List.length_append]; omega)
      simpa only [occR, List.getD_append _ _ _ _ hi] using this)
    have h2 := ihψ hθ.2 hpos.2 (k + (occR φ).length) s (fun i hi => by
      have := h ((occR φ).length + i) (by simp only [occR, List.length_append]; omega)
      rw [show b + (k + ((occR φ).length + i)) = b + (k + (occR φ).length + i) by omega] at this
      simpa only [occR, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] using this)
    rcases hm with hm | hm
    · exact Or.inl (h1 hm)
    · exact Or.inr (h2 hm)
  | ex x φ _ => intro hθ; exact hθ.elim
  | all x φ _ => intro hθ; exact hθ.elim

end Marks

/-! ## The checks `vᵢ ≠ c ∨ u ≠ sᵢ ∨ v ≠ tᵢ` -/

/-- The clauses `v_{k+i} ≠ c ∨ u ≠ sᵢ ∨ v ≠ tᵢ` for the pairs `(sᵢ, tᵢ)` of `l`, where
`v_j = b + j`. -/
def clauses {σ : Vocab} (b c u v : ℕ) : List (ℕ × ℕ) → ℕ → List (Fml σ)
  | [], _ => []
  | p :: l, k => .or (.neq (b + k) c) (.or (.neq u p.1) (.neq v p.2)) :: clauses b c u v l (k + 1)

theorem holds_clauses {σ : Vocab} {A : Type*} (J : σ.Interp A) (b c u v : ℕ) (s : ℕ → A)
    (l : List (ℕ × ℕ)) : ∀ k, (∀ θ ∈ (clauses b c u v l k : List (Fml σ)), θ.Holds J s) ↔
      ∀ i < l.length, s (b + (k + i)) ≠ s c ∨ s u ≠ s (l.getD i (0, 0)).1 ∨
        s v ≠ s (l.getD i (0, 0)).2 := by
  induction l with
  | nil => intro k; simp [clauses]
  | cons p l ih =>
    intro k
    simp only [clauses, List.mem_cons, forall_eq_or_imp, ih (k + 1)]
    constructor
    · rintro ⟨h0, hl⟩ i hi
      cases i with
      | zero => simpa [List.getD_cons_zero, Fml.Holds] using h0
      | succ j =>
        have := hl j (by simp only [List.length_cons] at hi; omega)
        rw [show k + 1 + j = k + (j + 1) by omega] at this
        simpa only [List.getD_cons_succ] using this
    · intro H
      refine ⟨?_, fun j hj => ?_⟩
      · simpa [List.getD_cons_zero, Fml.Holds] using H 0 (by simp)
      · have := H (j + 1) (by simp only [List.length_cons]; omega)
        rw [show k + (j + 1) = k + 1 + j by omega] at this
        simpa only [List.getD_cons_succ] using this

theorem length_clauses {σ : Vocab} (b c u v : ℕ) (l : List (ℕ × ℕ)) :
    ∀ k, (clauses b c u v l k : List (Fml σ)).length = l.length := by
  induction l with
  | nil => intro k; rfl
  | cons p l ih => intro k; simp only [clauses, List.length_cons, ih]

theorem sum_size_clauses {σ : Vocab} (b c u v : ℕ) (l : List (ℕ × ℕ)) :
    ∀ k, ((clauses b c u v l k : List (Fml σ)).map Fml.size).sum = 5 * l.length := by
  induction l with
  | nil => intro k; rfl
  | cons p l ih =>
    intro k
    simp only [clauses, List.map_cons, List.sum_cons, ih, List.length_cons, Fml.size]
    omega

theorem free_clauses {σ : Vocab} (b c u v : ℕ) (l : List (ℕ × ℕ)) :
    ∀ k z, (∃ θ ∈ (clauses b c u v l k : List (Fml σ)), θ.Free z) →
      z = c ∨ z = u ∨ z = v ∨ (b + k ≤ z ∧ z < b + k + l.length) ∨
        ∃ p ∈ l, z = p.1 ∨ z = p.2 := by
  induction l with
  | nil => intro k z h; simp [clauses] at h
  | cons p l ih =>
    intro k z h
    simp only [clauses, List.mem_cons, exists_eq_or_imp] at h
    rcases h with h | h
    · simp only [Fml.Free] at h
      rcases h with (h | h) | (h | h) | (h | h)
      · right; right; right; left; simp only [List.length_cons]; omega
      · left; exact h.symm
      · right; left; exact h.symm
      · right; right; right; right; exact ⟨p, List.mem_cons_self, Or.inl h.symm⟩
      · right; right; left; exact h.symm
      · right; right; right; right; exact ⟨p, List.mem_cons_self, Or.inr h.symm⟩
    · rcases ih (k + 1) z h with h | h | h | h | ⟨q, hq, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · right; right; right; left; simp only [List.length_cons]; omega
      · right; right; right; right; exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

theorem fill_clauses (D : Fml τ) (b c u v : ℕ) (l : List (ℕ × ℕ)) :
    ∀ k, (clauses b c u v l k : List (Fml (withR τ))).map (fill D) = clauses b c u v l k := by
  induction l with
  | nil => intro k; rfl
  | cons p l ih => intro k; simp only [clauses, List.map_cons, fill, ih]

theorem nR_clauses (b c u v : ℕ) (l : List (ℕ × ℕ)) :
    ∀ k, ∀ θ ∈ (clauses b c u v l k : List (Fml (withR τ))), nR θ = 0 := by
  induction l with
  | nil => intro k θ hθ; simp [clauses] at hθ
  | cons p l ih =>
    intro k θ hθ
    simp only [clauses, List.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · rfl
    · exact ih (k + 1) θ hθ

/-! ## The construction -/

/-- After the prefix: `∃v₁ ⋯ ∃vₑ (θ̂ ∧ ∀u ∀v [⋀ᵢ (vᵢ ≠ c ∨ u ≠ sᵢ ∨ v ≠ tᵢ) ∨ R(u, v)])`,
with `vᵢ = b + i`. -/
def shareBody (c b u v : ℕ) (M : Fml (withR τ)) : Fml (withR τ) :=
  exL (List.range' b (occR M).length) (.and (markR c b M 0)
    (.all u (.all v (.or (bigAnd (clauses b c u v (occR M) 0)) (rAtom u v)))))

/-- A bound for all variables of `Φ` and `D` and for `u`, `v`. -/
def shN (Φ : Fml (withR τ)) (D : Fml τ) (u v : ℕ) : ℕ := max (vb Φ) (max (vb D) (max (u + 1) (v + 1)))

/-- The formula `Θ` of the proof of Lemma `una:lem:share`: `∃c Q z̄ (shareBody)` with
`c = shN Φ D u v` and `Q z̄ θ` the prenex form of `Φ` with bound variables above `c`. -/
def shareΘ (Φ : Fml (withR τ)) (D : Fml τ) (u v : ℕ) : Fml (withR τ) :=
  .ex (shN Φ D u v) (toFml (pnx Φ id (shN Φ D u v + 1)).1
    (shareBody (shN Φ D u v) (pnx Φ id (shN Φ D u v + 1)).2.2 u v
      (pnx Φ id (shN Φ D u v + 1)).2.1))

theorem fill_shareBody (D : Fml τ) (c b u v : ℕ) (M : Fml (withR τ)) :
    fill D (shareBody c b u v M) = exL (List.range' b (occR M).length) (.and (fill D (markR c b M 0))
      (.all u (.all v (.or (bigAnd (clauses b c u v (occR M) 0)) D)))) := by
  simp only [shareBody, fill_exL, fill, fill_bigAnd, fill_clauses, rAtom]

theorem nR_shareBody (c b u v : ℕ) (M : Fml (withR τ)) (hpos : PosR M) :
    nR (shareBody c b u v M) = 1 := by
  simp only [shareBody, nR_exL, nR, nR_markR c b M hpos 0,
    nR_bigAnd _ (nR_clauses b c u v (occR M) 0), rAtom]

theorem size_shareBody (D : Fml τ) (c b u v : ℕ) (M : Fml (withR τ)) (hpos : PosR M) :
    (fill D (shareBody c b u v M)).size ≤ D.size + M.size + 7 * (occR M).length + 6 := by
  rw [fill_shareBody]
  simp only [size_exL, Fml.size, List.length_range']
  rw [size_fill_noR D _ (nR_markR c b M hpos 0), size_markR]
  have h1 := size_bigAnd_le (clauses b c u v (occR M) 0 : List (Fml τ))
  rw [sum_size_clauses, length_clauses] at h1
  omega

section Semantics

variable {A : Type*} [Nontrivial A] (I : τ.Interp A) (Rel : A → A → Prop) (D : Fml τ)

/-- The body of the construction means the matrix `M` with `R` interpreted by `Rel`, as long as
`D` means `Rel`. -/
theorem holds_shareBody (c b u v : ℕ) (M : Fml (withR τ)) (hQF : QF M) (hpos : PosR M)
    (huv : u ≠ v) (hcb : c < b) (hub : u < b) (hvb : v < b) (hcu : c ≠ u) (hcv : c ≠ v)
    (hMb : ∀ z, M.Free z → z < b ∧ z ≠ c ∧ z ≠ u ∧ z ≠ v)
    (hDb : ∀ z, D.Free z → z < b) (g : ℕ → A)
    (hD : ∀ h : ℕ → A, (∀ z, D.Free z → z ≠ u → z ≠ v → h z = g z) →
      (D.Holds I h ↔ Rel (h u) (h v))) :
    (fill D (shareBody c b u v M)).Holds I g ↔ M.Holds (expand I Rel) g := by
  set occ := occR M with hocc
  set e := occ.length with he
  have hocc_mem : ∀ i < e, occ.getD i (0, 0) ∈ occ := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hoccb : ∀ i < e, (occ.getD i (0, 0)).1 < b ∧ (occ.getD i (0, 0)).1 ≠ c ∧
      (occ.getD i (0, 0)).1 ≠ u ∧ (occ.getD i (0, 0)).1 ≠ v ∧
      (occ.getD i (0, 0)).2 < b ∧ (occ.getD i (0, 0)).2 ≠ c ∧
      (occ.getD i (0, 0)).2 ≠ u ∧ (occ.getD i (0, 0)).2 ≠ v := by
    intro i hi
    have h := free_of_mem_occR M hQF _ (hocc_mem i hi)
    have h1 := hMb _ h.1
    have h2 := hMb _ h.2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  -- assignments that only change the marks do not change `M`
  have hMcongr : ∀ h : ℕ → A, (∀ w, w < b → h w = g w) →
      (M.Holds (expand I Rel) h ↔ M.Holds (expand I Rel) g) := by
    intro h hh
    apply holds_congr
    intro z hz
    exact hh z (hMb z hz).1
  have hupd : ∀ (h : ℕ → A) (a a' : A) (w : ℕ), w ≠ u → w ≠ v →
      Function.update (Function.update h u a) v a' w = h w := by
    intro h a a' w hwu hwv
    rw [Function.update_of_ne hwv, Function.update_of_ne hwu]
  have hupd_u : ∀ (h : ℕ → A) (a a' : A), Function.update (Function.update h u a) v a' u = a := by
    intro h a a'
    rw [Function.update_of_ne huv, Function.update_self]
  have hupd_v : ∀ (h : ℕ → A) (a a' : A), Function.update (Function.update h u a) v a' v = a' := by
    intro h a a'
    rw [Function.update_self]
  -- `D` at an assignment that agrees with `g` below `b`
  have hDh : ∀ h : ℕ → A, (∀ w, w < b → h w = g w) → ∀ a a' : A,
      (D.Holds I (Function.update (Function.update h u a) v a') ↔ Rel a a') := by
    intro h hh a a'
    rw [hD _ (fun z hz hzu hzv => by rw [hupd h a a' z hzu hzv]; exact hh z (hDb z hz)),
      hupd_u, hupd_v]
  rw [fill_shareBody, holds_exL]
  constructor
  · rintro ⟨h, hh, hθ, hcl⟩
    have hhb : ∀ w, w < b → h w = g w := by
      intro w hw
      apply hh
      rw [List.mem_range'_1]
      omega
    rw [holds_fill_noR I Rel D _ (nR_markR c b M hpos 0)] at hθ
    rw [← hMcongr h hhb]
    refine holds_of_markR I Rel c b M hQF hpos 0 h ?_ hθ
    intro i hi hmark
    have hcl' := hcl (h (occ.getD i (0, 0)).1) (h (occ.getD i (0, 0)).2)
    rcases hcl' with hcl' | hcl'
    · rw [holds_bigAnd, holds_clauses] at hcl'
      have hb' := hoccb i hi
      rcases hcl' i hi with hx | hx | hx
      · apply absurd _ hx
        rw [hupd h _ _ _ (by omega) (by omega), hupd h _ _ _ hcu hcv, Nat.zero_add]
        rw [Nat.zero_add] at hmark
        exact hmark
      · apply absurd _ hx
        rw [hupd_u, hupd h _ _ _ hb'.2.2.1 hb'.2.2.2.1]
      · apply absurd _ hx
        rw [hupd_v, hupd h _ _ _ hb'.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2]
    · exact (hDh h hhb _ _).mp hcl'
  · intro hM
    obtain ⟨o, ho⟩ := exists_ne (g c)
    classical
    let h : ℕ → A := fun w =>
      if b ≤ w ∧ w < b + e then
        (if Rel (g (occ.getD (w - b) (0, 0)).1) (g (occ.getD (w - b) (0, 0)).2) then g c else o)
      else g w
    have hhb : ∀ w, w < b → h w = g w := by
      intro w hw
      simp only [h]
      rw [ite_eq_right (by omega)]
    have hmark : ∀ i < e, (h (b + i) = h c ↔
        Rel (h (occ.getD i (0, 0)).1) (h (occ.getD i (0, 0)).2)) := by
      intro i hi
      have hb' := hoccb i hi
      rw [hhb c hcb, hhb _ hb'.1, hhb _ hb'.2.2.2.2.1]
      simp only [h]
      rw [ite_eq_left (show b ≤ b + i ∧ b + i < b + e by omega), Nat.add_sub_cancel_left]
      by_cases hR : Rel (g (occ.getD i (0, 0)).1) (g (occ.getD i (0, 0)).2)
      · rw [ite_eq_left hR]; exact ⟨fun _ => hR, fun _ => rfl⟩
      · rw [ite_eq_right hR]; exact ⟨fun h' => absurd h' ho, fun h' => absurd h' hR⟩
    refine ⟨h, ?_, ?_, ?_⟩
    · intro w hw
      rw [List.mem_range'_1] at hw
      simp only [h]
      rw [ite_eq_right hw]
    · rw [holds_fill_noR I Rel D _ (nR_markR c b M hpos 0),
        holds_markR_iff I Rel c b M hQF 0 h (fun i hi => by rw [Nat.zero_add]; exact hmark i hi),
        hMcongr h hhb]
      exact hM
    · intro a a'
      by_cases hR : Rel a a'
      · right
        exact (hDh h hhb a a').mpr hR
      · left
        rw [holds_bigAnd, holds_clauses]
        intro i hi
        have hb' := hoccb i hi
        rw [hupd h _ _ _ (by omega) (by omega), hupd h _ _ _ hcu hcv, hupd_u, hupd_v,
          hupd h _ _ _ hb'.2.2.1 hb'.2.2.2.1, hupd h _ _ _ hb'.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2,
          Nat.zero_add]
        by_cases hm : h (b + i) = h c
        · right
          by_contra hx
          push Not at hx
          apply hR
          rw [hx.1, hx.2]
          exact (hmark i hi).mp hm
        · left; exact hm

end Semantics

/-! ## Lemma `una:lem:share` -/

/-- The construction for a given prefix form `P = (prefix, matrix, next)` of `Φ`. -/
theorem share_aux (Φ : Fml (withR τ)) (D : Fml τ) {u v : ℕ} (huv : u ≠ v)
    (hu : ¬ Φ.Free u) (hv : ¬ Φ.Free v) (N : ℕ) (P : List (Bool × ℕ) × Fml (withR τ) × ℕ)
    (hΦN : ∀ z, Φ.Free z → z < N) (hDN : ∀ z, D.Free z → z < N) (huN : u < N) (hvN : v < N)
    (hpre : ∀ q ∈ P.1, N + 1 ≤ q.2 ∧ q.2 < P.2.2) (hle : N + 1 ≤ P.2.2)
    (hMfree : ∀ z, P.2.1.Free z → z ∈ P.1.map Prod.snd ∨ ∃ w, Φ.Free w ∧ id w = z)
    (hQF : QF P.2.1) (hposM : PosR P.2.1) (hsize : P.1.length + P.2.1.size = Φ.size)
    (hsem : ∀ {A : Type w} [Nonempty A] (J : (withR τ).Interp A) (r : ℕ → A),
      QPre P.1 (P.2.1.Holds J) r ↔ Φ.Holds J r) :
    nR (Fml.ex N (toFml P.1 (shareBody N P.2.2 u v P.2.1))) = 1 ∧
      (fill D (Fml.ex N (toFml P.1 (shareBody N P.2.2 u v P.2.1)))).size ≤
        D.size + 8 * Φ.size + 7 ∧
      (∀ z, (fill D (Fml.ex N (toFml P.1 (shareBody N P.2.2 u v P.2.1)))).Free z →
        Φ.Free z ∨ (D.Free z ∧ z ≠ u ∧ z ≠ v)) ∧
      ∀ {A : Type w} [Nontrivial A] (I : τ.Interp A) (r : ℕ → A),
        ((fill D (Fml.ex N (toFml P.1 (shareBody N P.2.2 u v P.2.1)))).Holds I r ↔
          Φ.Holds (expand I fun a b => D.Holds I (Function.update (Function.update r u a) v b))
            r) := by
  have hMb : ∀ z, P.2.1.Free z → z < P.2.2 ∧ z ≠ N ∧ z ≠ u ∧ z ≠ v := by
    intro z hz
    rcases hMfree z hz with h | ⟨w, hw, hwz⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      have := hpre q hq
      exact ⟨by omega, by omega, by omega, by omega⟩
    · change w = z at hwz
      subst hwz
      have := hΦN w hw
      exact ⟨by omega, by omega, fun h' => hu (h' ▸ hw), fun h' => hv (h' ▸ hw)⟩
  have hMΦ : ∀ z, P.2.1.Free z → z ∉ P.1.map Prod.snd → Φ.Free z := by
    intro z hz hz'
    rcases hMfree z hz with h | ⟨w, hw, hwz⟩
    · exact absurd h hz'
    · change w = z at hwz
      exact hwz ▸ hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · show nR (toFml P.1 (shareBody N P.2.2 u v P.2.1)) = 1
    rw [nR_toFml, nR_shareBody _ _ _ _ _ hposM]
  · show (fill D (toFml P.1 (shareBody N P.2.2 u v P.2.1))).size + 1 ≤ _
    rw [fill_toFml, size_toFml]
    have h1 := size_shareBody D N P.2.2 u v P.2.1 hposM
    have h2 := length_occR_le P.2.1
    omega
  · intro z hz
    change z ≠ N ∧ (fill D (toFml P.1 (shareBody N P.2.2 u v P.2.1))).Free z at hz
    rw [fill_toFml, free_toFml, fill_shareBody, free_exL, List.mem_range'_1] at hz
    obtain ⟨hzN, ⟨hbody, hzr⟩, hzpre⟩ := hz
    rcases hbody with hθ | hrest
    · rw [free_fill_noR D _ z (nR_markR N P.2.2 P.2.1 hposM 0)] at hθ
      rcases free_markR N P.2.2 P.2.1 0 z hθ with h | h | h
      · exact Or.inl (hMΦ z h hzpre)
      · exact absurd h hzN
      · exact absurd (by omega) hzr
    · obtain ⟨hzu, hzv, hrest⟩ := hrest
      rcases hrest with hcl | hD
      · rcases free_clauses P.2.2 N u v (occR P.2.1) 0 z (free_bigAnd hcl) with
          h | h | h | h | ⟨p, hp, h⟩
        · exact absurd h hzN
        · exact absurd h hzu
        · exact absurd h hzv
        · exact absurd (by omega) hzr
        · have hpf := free_of_mem_occR P.2.1 hQF p hp
          rcases h with h | h
          · exact Or.inl (hMΦ z (h ▸ hpf.1) hzpre)
          · exact Or.inl (hMΦ z (h ▸ hpf.2) hzpre)
      · exact Or.inr ⟨hD, hzu, hzv⟩
  · intro A _ I r
    show (∃ a, (fill D (toFml P.1 (shareBody N P.2.2 u v P.2.1))).Holds I
      (Function.update r N a)) ↔ _
    rw [fill_toFml]
    have key : ∀ a, (toFml P.1 (fill D (shareBody N P.2.2 u v P.2.1))).Holds I
        (Function.update r N a) ↔
        Φ.Holds (expand I fun a b => D.Holds I (Function.update (Function.update r u a) v b)) r := by
      intro a
      rw [holds_toFml, QPre_congr P.1 _
        (P.2.1.Holds (expand I fun a b => D.Holds I (Function.update (Function.update r u a) v b)))
        _ ?_, hsem]
      · apply holds_congr
        intro z hz
        have := hΦN z hz
        rw [Function.update_of_ne (by omega)]
      · intro g hg
        apply holds_shareBody I _ D N P.2.2 u v P.2.1 hQF hposM huv (by omega) (by omega)
          (by omega) (by omega) (by omega) hMb (fun z hz => by have := hDN z hz; omega) g
        intro h hh
        show D.Holds I h ↔ D.Holds I (Function.update (Function.update r u (h u)) v (h v))
        apply holds_congr
        intro z hz
        by_cases hzv : z = v
        · rw [hzv, Function.update_self]
        · by_cases hzu : z = u
          · rw [hzu, Function.update_of_ne huv, Function.update_self]
          · have hzN := hDN z hz
            have hzpre : z ∉ P.1.map Prod.snd := by
              intro hm
              obtain ⟨q, hq, hqz⟩ := List.mem_map.mp hm
              have := hpre q hq
              omega
            rw [Function.update_of_ne hzv, Function.update_of_ne hzu, hh z hz hzu hzv, hg z hzpre,
              Function.update_of_ne (by omega)]
    constructor
    · rintro ⟨a, ha⟩
      exact (key a).mp ha
    · intro hΦ'
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨a, (key a).mpr hΦ'⟩

/-- **Lemma `una:lem:share`.** Let `Φ` be a formula over `τ` and a binary symbol `R` in which `R`
occurs only positively, and let `D` be a `τ`-formula with argument variables `u ≠ v` that do not
occur free in `Φ`. There is a formula `Θ` with exactly one occurrence of `R` such that `fill D Θ`
(that occurrence replaced by `D`) has size at most `|D| + 8|Φ| + 7`, has no free variables besides
those of `Φ` and the parameters of `D`, and on every domain with at least two elements expresses
`Φ` with `R(a, b)` read as `D` at `u ↦ a`, `v ↦ b`. -/
theorem share (Φ : Fml (withR τ)) (hΦ : PosR Φ) (D : Fml τ) {u v : ℕ} (huv : u ≠ v)
    (hu : ¬ Φ.Free u) (hv : ¬ Φ.Free v) :
    ∃ Θ : Fml (withR τ), nR Θ = 1 ∧ (fill D Θ).size ≤ D.size + 8 * Φ.size + 7 ∧
      (∀ z, (fill D Θ).Free z → Φ.Free z ∨ (D.Free z ∧ z ≠ u ∧ z ≠ v)) ∧
      ∀ {A : Type w} [Nontrivial A] (I : τ.Interp A) (r : ℕ → A),
        ((fill D Θ).Holds I r ↔
          Φ.Holds (expand I fun a b => D.Holds I (Function.update (Function.update r u a) v b))
            r) := by
  have hΦN : ∀ z, Φ.Free z → z < shN Φ D u v := fun z hz =>
    lt_of_lt_of_le (lt_vb_of_free hz) (le_max_left _ _)
  have hDN : ∀ z, D.Free z → z < shN Φ D u v := fun z hz =>
    lt_of_lt_of_le (lt_vb_of_free hz) (le_trans (le_max_left _ _) (le_max_right _ _))
  have huN : u < shN Φ D u v := by
    have : u + 1 ≤ shN Φ D u v :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  have hvN : v < shN Φ D u v := by
    have : v + 1 ≤ shN Φ D u v :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  refine ⟨shareΘ Φ D u v, share_aux Φ D huv hu hv (shN Φ D u v) (pnx Φ id (shN Φ D u v + 1))
    hΦN hDN huN hvN (mem_pnx Φ id _) (le_pnx Φ id _) (free_pnx Φ id _) (qf_pnx Φ id _)
    (posR_pnx Φ hΦ id _) (size_pnx Φ id _) ?_⟩
  intro A _ J r
  rw [holds_pnx J Φ id (shN Φ D u v + 1) (fun w hw => by have := hΦN w hw; simp only [id]; omega)]
  rfl

end DescUnary

end OpenProblems