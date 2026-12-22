import OpenProblems.DescUnary.Syntax
import Mathlib.Data.Finset.Lattice.Fold

/-!
# 015: prenex form with renamed bound variables

The proof of Lemma `una:lem:share` begins: *rename variables to avoid capture and pull the
quantifiers of `Φ` to the front; this preserves size on non-empty domains.* This file does that.

`pnx φ ρ n = (prefix, matrix, n')` renames the free variables of `φ` by `ρ` and the bound
variables, in order, to `n, n + 1, …, n' − 1`, and pulls all quantifiers to the front. The
prefix is a list of pairs `(b, x)`, `b = true` for `∃x` and `b = false` for `∀x`; `toFml` turns a
prefix and a matrix back into a formula.

* The matrix is quantifier-free (`qf_pnx`), the prefix length plus the size of the matrix is the
  size of `φ` (`size_pnx`), and the matrix has the literals of `φ` up to renaming.
* On non-empty domains the prefix applied to the matrix holds under `r` exactly when `φ` holds
  under `r ∘ ρ`, provided `ρ` maps the free variables of `φ` below `n` (`holds_pnx`).
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

variable {σ : Vocab}

/-! ## Quantifier-free formulas and a bound on the variables -/

/-- Quantifier-free formulas. -/
def QF : Fml σ → Prop
  | .rel _ _ => True
  | .nrel _ _ => True
  | .eq _ _ => True
  | .neq _ _ => True
  | .and φ ψ => QF φ ∧ QF ψ
  | .or φ ψ => QF φ ∧ QF ψ
  | .ex _ _ => False
  | .all _ _ => False

/-- One more than the largest variable occurring in `φ` (free or bound). -/
def vb : Fml σ → ℕ
  | .rel _ xs => Finset.univ.sup fun i => xs i + 1
  | .nrel _ xs => Finset.univ.sup fun i => xs i + 1
  | .eq x y => max x y + 1
  | .neq x y => max x y + 1
  | .and φ ψ => max (vb φ) (vb ψ)
  | .or φ ψ => max (vb φ) (vb ψ)
  | .ex x φ => max (x + 1) (vb φ)
  | .all x φ => max (x + 1) (vb φ)

theorem lt_vb_of_free {φ : Fml σ} {z : ℕ} (h : φ.Free z) : z < vb φ := by
  induction φ with
  | rel R xs =>
    obtain ⟨i, rfl⟩ := h
    have := Finset.le_sup (f := fun i => xs i + 1) (Finset.mem_univ i)
    simp only [vb]; omega
  | nrel R xs =>
    obtain ⟨i, rfl⟩ := h
    have := Finset.le_sup (f := fun i => xs i + 1) (Finset.mem_univ i)
    simp only [vb]; omega
  | eq x y => simp only [Fml.Free] at h; simp only [vb]; omega
  | neq x y => simp only [Fml.Free] at h; simp only [vb]; omega
  | and φ ψ ihφ ihψ =>
    simp only [vb]
    rcases h with h | h
    · exact lt_max_of_lt_left (ihφ h)
    · exact lt_max_of_lt_right (ihψ h)
  | or φ ψ ihφ ihψ =>
    simp only [vb]
    rcases h with h | h
    · exact lt_max_of_lt_left (ihφ h)
    · exact lt_max_of_lt_right (ihψ h)
  | ex x φ ih => simp only [vb]; exact lt_max_of_lt_right (ih h.2)
  | all x φ ih => simp only [vb]; exact lt_max_of_lt_right (ih h.2)

/-! ## Prefixes -/

/-- The semantics of a quantifier prefix applied to a property of assignments. -/
def QPre {A : Type*} : List (Bool × ℕ) → ((ℕ → A) → Prop) → (ℕ → A) → Prop
  | [], P, r => P r
  | (true, x) :: p, P, r => ∃ a, QPre p P (Function.update r x a)
  | (false, x) :: p, P, r => ∀ a, QPre p P (Function.update r x a)

/-- A prefix in front of a matrix. -/
def toFml : List (Bool × ℕ) → Fml σ → Fml σ
  | [], θ => θ
  | (true, x) :: p, θ => .ex x (toFml p θ)
  | (false, x) :: p, θ => .all x (toFml p θ)

theorem holds_toFml {A : Type*} (I : σ.Interp A) (p : List (Bool × ℕ)) (θ : Fml σ) :
    ∀ r, (toFml p θ).Holds I r ↔ QPre p (θ.Holds I) r := by
  induction p with
  | nil => intro r; rfl
  | cons q p ih =>
    obtain ⟨b, x⟩ := q
    intro r
    cases b
    · simp only [toFml, QPre, Fml.Holds, ih]
    · simp only [toFml, QPre, Fml.Holds, ih]

theorem size_toFml (p : List (Bool × ℕ)) (θ : Fml σ) : (toFml p θ).size = θ.size + p.length := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    obtain ⟨b, x⟩ := q
    cases b <;> simp only [toFml, Fml.size, ih, List.length_cons] <;> omega

theorem free_toFml (p : List (Bool × ℕ)) (θ : Fml σ) (z : ℕ) :
    (toFml p θ).Free z ↔ θ.Free z ∧ z ∉ p.map Prod.snd := by
  induction p with
  | nil => simp [toFml]
  | cons q p ih =>
    obtain ⟨b, x⟩ := q
    cases b <;> simp only [toFml, Fml.Free, ih, List.map_cons, List.mem_cons, not_or] <;> tauto

section QPre

variable {A : Type*}

/-- If `P` does not depend on the variables in `X`, neither does `QPre p P`. -/
theorem QPre_indep (p : List (Bool × ℕ)) (P : (ℕ → A) → Prop) (X : List ℕ)
    (hP : ∀ r r', (∀ w, w ∉ X → r w = r' w) → (P r ↔ P r')) :
    ∀ r r', (∀ w, w ∉ X → r w = r' w) → (QPre p P r ↔ QPre p P r') := by
  induction p with
  | nil => exact hP
  | cons q p ih =>
    obtain ⟨b, x⟩ := q
    intro r r' h
    have h' : ∀ a, ∀ w, w ∉ X → Function.update r x a w = Function.update r' x a w := by
      intro a w hw
      by_cases hwx : w = x
      · subst hwx; simp
      · rw [Function.update_of_ne hwx, Function.update_of_ne hwx]; exact h w hw
    cases b
    · exact forall_congr' fun a => ih _ _ (h' a)
    · exact exists_congr fun a => ih _ _ (h' a)

/-- Congruence in the matrix: only assignments that agree with `r₀` off the prefix matter. -/
theorem QPre_congr (p : List (Bool × ℕ)) (P Q : (ℕ → A) → Prop) :
    ∀ r₀, (∀ r, (∀ w, w ∉ p.map Prod.snd → r w = r₀ w) → (P r ↔ Q r)) →
      (QPre p P r₀ ↔ QPre p Q r₀) := by
  induction p with
  | nil => intro r₀ h; exact h r₀ fun _ _ => rfl
  | cons q p ih =>
    obtain ⟨b, x⟩ := q
    intro r₀ h
    have h' : ∀ a, ∀ r, (∀ w, w ∉ p.map Prod.snd → r w = Function.update r₀ x a w) →
        (P r ↔ Q r) := by
      intro a r hr
      apply h
      intro w hw
      simp only [List.map_cons, List.mem_cons, not_or] at hw
      rw [hr w hw.2, Function.update_of_ne hw.1]
    cases b
    · exact forall_congr' fun a => ih _ (h' a)
    · exact exists_congr fun a => ih _ (h' a)

/-- A prefix in front of a property that does not depend on its variables changes nothing. -/
theorem QPre_const [Nonempty A] (p : List (Bool × ℕ)) (P : (ℕ → A) → Prop)
    (hP : ∀ r r', (∀ w, w ∉ p.map Prod.snd → r w = r' w) → (P r ↔ P r')) :
    ∀ r, QPre p P r ↔ P r := by
  induction p with
  | nil => intro r; rfl
  | cons q p ih =>
    obtain ⟨b, x⟩ := q
    have hP' : ∀ r r', (∀ w, w ∉ p.map Prod.snd → r w = r' w) → (P r ↔ P r') := by
      intro r r' h
      exact hP r r' fun w hw => h w (fun hw' => hw (List.mem_cons_of_mem _ hw'))
    have hx : ∀ r a, P (Function.update r x a) ↔ P r := by
      intro r a
      apply hP
      intro w hw
      have hwx : w ≠ x := fun h => hw (by simp [h])
      rw [Function.update_of_ne hwx]
    intro r
    obtain ⟨a₀⟩ := ‹Nonempty A›
    cases b
    · simp only [QPre, ih hP', hx]
      exact ⟨fun h => h a₀, fun h _ => h⟩
    · simp only [QPre, ih hP', hx]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨a₀, h⟩⟩

/-- A prefix applied to a concatenation of prefixes. -/
theorem QPre_append (p1 p2 : List (Bool × ℕ)) (P : (ℕ → A) → Prop) :
    ∀ r, QPre (p1 ++ p2) P r ↔ QPre p1 (QPre p2 P) r := by
  induction p1 with
  | nil => intro r; rfl
  | cons q p1 ih =>
    obtain ⟨b, x⟩ := q
    intro r
    cases b
    · simp only [List.cons_append, QPre, ih]
    · simp only [List.cons_append, QPre, ih]

/-- A conjunct that does not depend on the prefix variables can be pulled out (left). -/
theorem QPre_and_left [Nonempty A] (p : List (Bool × ℕ)) (P Q : (ℕ → A) → Prop)
    (hP : ∀ r r', (∀ w, w ∉ p.map Prod.snd → r w = r' w) → (P r ↔ P r')) :
    ∀ r, QPre p (fun r => P r ∧ Q r) r ↔ P r ∧ QPre p Q r := by
  induction p with
  | nil => intro r; rfl
  | cons q p ih =>
    obtain ⟨b, x⟩ := q
    have hP' : ∀ r r', (∀ w, w ∉ p.map Prod.snd → r w = r' w) → (P r ↔ P r') := by
      intro r r' h
      exact hP r r' fun w hw => h w (fun hw' => hw (List.mem_cons_of_mem _ hw'))
    have hx : ∀ r a, P (Function.update r x a) ↔ P r := by
      intro r a
      apply hP
      intro w hw
      have hwx : w ≠ x := fun h => hw (by simp [h])
      rw [Function.update_of_ne hwx]
    intro r
    obtain ⟨a₀⟩ := ‹Nonempty A›
    cases b
    · simp only [QPre, ih hP', hx]
      exact ⟨fun h => ⟨(h a₀).1, fun a => (h a).2⟩, fun h a => ⟨h.1, h.2 a⟩⟩
    · simp only [QPre, ih hP', hx]
      exact ⟨fun ⟨a, h1, h2⟩ => ⟨h1, a, h2⟩, fun ⟨h1, a, h2⟩ => ⟨a, h1, h2⟩⟩

/-- A conjunct that does not depend on the prefix variables can be pulled out (right). -/
theorem QPre_and_right [Nonempty A] (p : List (Bool × ℕ)) (P Q : (ℕ → A) → Prop)
    (hQ : ∀ r r', (∀ w, w ∉ p.map Prod.snd → r w = r' w) → (Q r ↔ Q r')) :
    ∀ r, QPre p (fun r => P r ∧ Q r) r ↔ QPre p P r ∧ Q r := by
  intro r
  have h1 : (fun r => P r ∧ Q r) = fun r => Q r ∧ P r := funext fun r => propext and_comm
  rw [h1, QPre_and_left p Q P hQ r, and_comm]

/-- A disjunct that does not depend on the prefix variables can be pulled out (left). -/
theorem QPre_or_left [Nonempty A] (p : List (Bool × ℕ)) (P Q : (ℕ → A) → Prop)
    (hP : ∀ r r', (∀ w, w ∉ p.map Prod.snd → r w = r' w) → (P r ↔ P r')) :
    ∀ r, QPre p (fun r => P r ∨ Q r) r ↔ P r ∨ QPre p Q r := by
  induction p with
  | nil => intro r; rfl
  | cons q p ih =>
    obtain ⟨b, x⟩ := q
    have hP' : ∀ r r', (∀ w, w ∉ p.map Prod.snd → r w = r' w) → (P r ↔ P r') := by
      intro r r' h
      exact hP r r' fun w hw => h w (fun hw' => hw (List.mem_cons_of_mem _ hw'))
    have hx : ∀ r a, P (Function.update r x a) ↔ P r := by
      intro r a
      apply hP
      intro w hw
      have hwx : w ≠ x := fun h => hw (by simp [h])
      rw [Function.update_of_ne hwx]
    intro r
    obtain ⟨a₀⟩ := ‹Nonempty A›
    cases b
    · simp only [QPre, ih hP', hx]
      constructor
      · intro h
        by_cases hPr : P r
        · exact Or.inl hPr
        · exact Or.inr fun a => (h a).resolve_left hPr
      · rintro (h | h) a
        · exact Or.inl h
        · exact Or.inr (h a)
    · simp only [QPre, ih hP', hx]
      constructor
      · rintro ⟨a, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, h⟩
      · rintro (h | ⟨a, h⟩)
        · exact ⟨a₀, Or.inl h⟩
        · exact ⟨a, Or.inr h⟩

/-- A disjunct that does not depend on the prefix variables can be pulled out (right). -/
theorem QPre_or_right [Nonempty A] (p : List (Bool × ℕ)) (P Q : (ℕ → A) → Prop)
    (hQ : ∀ r r', (∀ w, w ∉ p.map Prod.snd → r w = r' w) → (Q r ↔ Q r')) :
    ∀ r, QPre p (fun r => P r ∨ Q r) r ↔ QPre p P r ∨ Q r := by
  intro r
  have h1 : (fun r => P r ∨ Q r) = fun r => Q r ∨ P r := funext fun r => propext or_comm
  rw [h1, QPre_or_left p Q P hQ r, or_comm]

/-- Pulling a prefix out of a conjunction. -/
theorem QPre_and [Nonempty A] (p1 p2 : List (Bool × ℕ)) (P Q : (ℕ → A) → Prop)
    (hP : ∀ r r', (∀ w, w ∉ p2.map Prod.snd → r w = r' w) → (P r ↔ P r'))
    (hQ : ∀ r r', (∀ w, w ∉ p1.map Prod.snd → r w = r' w) → (Q r ↔ Q r')) (r : ℕ → A) :
    QPre (p1 ++ p2) (fun r => P r ∧ Q r) r ↔ QPre p1 P r ∧ QPre p2 Q r := by
  rw [QPre_append]
  have h1 : QPre p2 (fun r => P r ∧ Q r) = fun r => P r ∧ QPre p2 Q r :=
    funext fun r => propext (QPre_and_left p2 P Q hP r)
  rw [h1]
  exact QPre_and_right p1 P (QPre p2 Q) (QPre_indep p2 Q _ hQ) r

/-- Pulling a prefix out of a disjunction. -/
theorem QPre_or [Nonempty A] (p1 p2 : List (Bool × ℕ)) (P Q : (ℕ → A) → Prop)
    (hP : ∀ r r', (∀ w, w ∉ p2.map Prod.snd → r w = r' w) → (P r ↔ P r'))
    (hQ : ∀ r r', (∀ w, w ∉ p1.map Prod.snd → r w = r' w) → (Q r ↔ Q r')) (r : ℕ → A) :
    QPre (p1 ++ p2) (fun r => P r ∨ Q r) r ↔ QPre p1 P r ∨ QPre p2 Q r := by
  rw [QPre_append]
  have h1 : QPre p2 (fun r => P r ∨ Q r) = fun r => P r ∨ QPre p2 Q r :=
    funext fun r => propext (QPre_or_left p2 P Q hP r)
  rw [h1]
  exact QPre_or_right p1 P (QPre p2 Q) (QPre_indep p2 Q _ hQ) r
end QPre

/-! ## Prenex form with renaming -/

/-- `pnx φ ρ n = (prefix, matrix, n')`: free variables renamed by `ρ`, bound variables renamed to
`n, n + 1, …, n' − 1`, quantifiers pulled to the front. -/
def pnx : Fml σ → (ℕ → ℕ) → ℕ → List (Bool × ℕ) × Fml σ × ℕ
  | .rel R xs, ρ, n => ([], .rel R (ρ ∘ xs), n)
  | .nrel R xs, ρ, n => ([], .nrel R (ρ ∘ xs), n)
  | .eq x y, ρ, n => ([], .eq (ρ x) (ρ y), n)
  | .neq x y, ρ, n => ([], .neq (ρ x) (ρ y), n)
  | .and φ ψ, ρ, n =>
    ((pnx φ ρ n).1 ++ (pnx ψ ρ (pnx φ ρ n).2.2).1,
      .and (pnx φ ρ n).2.1 (pnx ψ ρ (pnx φ ρ n).2.2).2.1, (pnx ψ ρ (pnx φ ρ n).2.2).2.2)
  | .or φ ψ, ρ, n =>
    ((pnx φ ρ n).1 ++ (pnx ψ ρ (pnx φ ρ n).2.2).1,
      .or (pnx φ ρ n).2.1 (pnx ψ ρ (pnx φ ρ n).2.2).2.1, (pnx ψ ρ (pnx φ ρ n).2.2).2.2)
  | .ex x φ, ρ, n =>
    ((true, n) :: (pnx φ (Function.update ρ x n) (n + 1)).1,
      (pnx φ (Function.update ρ x n) (n + 1)).2.1, (pnx φ (Function.update ρ x n) (n + 1)).2.2)
  | .all x φ, ρ, n =>
    ((false, n) :: (pnx φ (Function.update ρ x n) (n + 1)).1,
      (pnx φ (Function.update ρ x n) (n + 1)).2.1, (pnx φ (Function.update ρ x n) (n + 1)).2.2)

theorem le_pnx (φ : Fml σ) : ∀ ρ n, n ≤ (pnx φ ρ n).2.2 := by
  induction φ with
  | rel => intro ρ n; exact le_rfl
  | nrel => intro ρ n; exact le_rfl
  | eq => intro ρ n; exact le_rfl
  | neq => intro ρ n; exact le_rfl
  | and φ ψ ihφ ihψ => intro ρ n; exact (ihφ ρ n).trans (ihψ ρ _)
  | or φ ψ ihφ ihψ => intro ρ n; exact (ihφ ρ n).trans (ihψ ρ _)
  | ex x φ ih => intro ρ n; exact (Nat.le_succ n).trans (ih _ _)
  | all x φ ih => intro ρ n; exact (Nat.le_succ n).trans (ih _ _)

/-- The prefix variables lie in `[n, n')`. -/
theorem mem_pnx (φ : Fml σ) : ∀ ρ n, ∀ q ∈ (pnx φ ρ n).1, n ≤ q.2 ∧ q.2 < (pnx φ ρ n).2.2 := by
  induction φ with
  | rel => intro ρ n q hq; simp [pnx] at hq
  | nrel => intro ρ n q hq; simp [pnx] at hq
  | eq => intro ρ n q hq; simp [pnx] at hq
  | neq => intro ρ n q hq; simp [pnx] at hq
  | and φ ψ ihφ ihψ =>
    intro ρ n q hq
    simp only [pnx, List.mem_append] at hq ⊢
    rcases hq with hq | hq
    · have := ihφ ρ n q hq
      exact ⟨this.1, lt_of_lt_of_le this.2 (le_pnx ψ ρ _)⟩
    · have := ihψ ρ _ q hq
      exact ⟨(le_pnx φ ρ n).trans this.1, this.2⟩
  | or φ ψ ihφ ihψ =>
    intro ρ n q hq
    simp only [pnx, List.mem_append] at hq ⊢
    rcases hq with hq | hq
    · have := ihφ ρ n q hq
      exact ⟨this.1, lt_of_lt_of_le this.2 (le_pnx ψ ρ _)⟩
    · have := ihψ ρ _ q hq
      exact ⟨(le_pnx φ ρ n).trans this.1, this.2⟩
  | ex x φ ih =>
    intro ρ n q hq
    simp only [pnx, List.mem_cons] at hq ⊢
    rcases hq with rfl | hq
    · exact ⟨le_rfl, Nat.lt_of_succ_le (le_pnx φ _ _)⟩
    · have := ih _ _ q hq
      exact ⟨(Nat.le_succ n).trans this.1, this.2⟩
  | all x φ ih =>
    intro ρ n q hq
    simp only [pnx, List.mem_cons] at hq ⊢
    rcases hq with rfl | hq
    · exact ⟨le_rfl, Nat.lt_of_succ_le (le_pnx φ _ _)⟩
    · have := ih _ _ q hq
      exact ⟨(Nat.le_succ n).trans this.1, this.2⟩

theorem qf_pnx (φ : Fml σ) : ∀ ρ n, QF (pnx φ ρ n).2.1 := by
  induction φ with
  | rel => intro ρ n; trivial
  | nrel => intro ρ n; trivial
  | eq => intro ρ n; trivial
  | neq => intro ρ n; trivial
  | and φ ψ ihφ ihψ => intro ρ n; exact ⟨ihφ ρ n, ihψ ρ _⟩
  | or φ ψ ihφ ihψ => intro ρ n; exact ⟨ihφ ρ n, ihψ ρ _⟩
  | ex x φ ih => intro ρ n; exact ih _ _
  | all x φ ih => intro ρ n; exact ih _ _

/-- The prenex form has the size of the original formula. -/
theorem size_pnx (φ : Fml σ) : ∀ ρ n, (pnx φ ρ n).1.length + (pnx φ ρ n).2.1.size = φ.size := by
  induction φ with
  | rel => intro ρ n; rfl
  | nrel => intro ρ n; rfl
  | eq => intro ρ n; rfl
  | neq => intro ρ n; rfl
  | and φ ψ ihφ ihψ =>
    intro ρ n
    simp only [pnx, List.length_append, Fml.size]
    have := ihφ ρ n; have := ihψ ρ (pnx φ ρ n).2.2
    omega
  | or φ ψ ihφ ihψ =>
    intro ρ n
    simp only [pnx, List.length_append, Fml.size]
    have := ihφ ρ n; have := ihψ ρ (pnx φ ρ n).2.2
    omega
  | ex x φ ih =>
    intro ρ n
    simp only [pnx, List.length_cons, Fml.size]
    have := ih (Function.update ρ x n) (n + 1)
    omega
  | all x φ ih =>
    intro ρ n
    simp only [pnx, List.length_cons, Fml.size]
    have := ih (Function.update ρ x n) (n + 1)
    omega

/-- The free variables of the matrix are prefix variables or renamed free variables. -/
theorem free_pnx (φ : Fml σ) : ∀ ρ n z, (pnx φ ρ n).2.1.Free z →
    z ∈ (pnx φ ρ n).1.map Prod.snd ∨ ∃ w, φ.Free w ∧ ρ w = z := by
  induction φ with
  | rel R xs =>
    intro ρ n z hz
    obtain ⟨i, hi⟩ := hz
    exact Or.inr ⟨xs i, ⟨i, rfl⟩, hi⟩
  | nrel R xs =>
    intro ρ n z hz
    obtain ⟨i, hi⟩ := hz
    exact Or.inr ⟨xs i, ⟨i, rfl⟩, hi⟩
  | eq x y =>
    intro ρ n z hz
    rcases hz with hz | hz
    · exact Or.inr ⟨x, Or.inl rfl, hz⟩
    · exact Or.inr ⟨y, Or.inr rfl, hz⟩
  | neq x y =>
    intro ρ n z hz
    rcases hz with hz | hz
    · exact Or.inr ⟨x, Or.inl rfl, hz⟩
    · exact Or.inr ⟨y, Or.inr rfl, hz⟩
  | and φ ψ ihφ ihψ =>
    intro ρ n z hz
    simp only [pnx, List.map_append, List.mem_append] at hz ⊢
    rcases hz with hz | hz
    · rcases ihφ ρ n z hz with h | ⟨w, hw, rfl⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨w, Or.inl hw, rfl⟩
    · rcases ihψ ρ _ z hz with h | ⟨w, hw, rfl⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨w, Or.inr hw, rfl⟩
  | or φ ψ ihφ ihψ =>
    intro ρ n z hz
    simp only [pnx, List.map_append, List.mem_append] at hz ⊢
    rcases hz with hz | hz
    · rcases ihφ ρ n z hz with h | ⟨w, hw, rfl⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨w, Or.inl hw, rfl⟩
    · rcases ihψ ρ _ z hz with h | ⟨w, hw, rfl⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨w, Or.inr hw, rfl⟩
  | ex x φ ih =>
    intro ρ n z hz
    simp only [pnx, List.map_cons, List.mem_cons] at hz ⊢
    rcases ih _ _ z hz with h | ⟨w, hw, rfl⟩
    · exact Or.inl (Or.inr h)
    · by_cases hwx : w = x
      · subst hwx; simp
      · rw [Function.update_of_ne hwx]
        exact Or.inr ⟨w, ⟨hwx, hw⟩, rfl⟩
  | all x φ ih =>
    intro ρ n z hz
    simp only [pnx, List.map_cons, List.mem_cons] at hz ⊢
    rcases ih _ _ z hz with h | ⟨w, hw, rfl⟩
    · exact Or.inl (Or.inr h)
    · by_cases hwx : w = x
      · subst hwx; simp
      · rw [Function.update_of_ne hwx]
        exact Or.inr ⟨w, ⟨hwx, hw⟩, rfl⟩

/-- **Prenex form.** On non-empty domains the prenex form holds under `r` exactly when `φ` holds
under `r ∘ ρ`, provided `ρ` maps the free variables of `φ` below `n`. -/
theorem holds_pnx {A : Type*} [Nonempty A] (I : σ.Interp A) (φ : Fml σ) :
    ∀ (ρ : ℕ → ℕ) (n : ℕ), (∀ w, φ.Free w → ρ w < n) →
      ∀ r, QPre (pnx φ ρ n).1 ((pnx φ ρ n).2.1.Holds I) r ↔ φ.Holds I (r ∘ ρ) := by
  induction φ with
  | rel R xs => intro ρ n _ r; rfl
  | nrel R xs => intro ρ n _ r; rfl
  | eq x y => intro ρ n _ r; rfl
  | neq x y => intro ρ n _ r; rfl
  | and φ ψ ihφ ihψ =>
    intro ρ n hρ r
    have hρφ : ∀ w, φ.Free w → ρ w < n := fun w hw => hρ w (Or.inl hw)
    have hρψ : ∀ w, ψ.Free w → ρ w < (pnx φ ρ n).2.2 :=
      fun w hw => lt_of_lt_of_le (hρ w (Or.inr hw)) (le_pnx φ ρ n)
    have hP : ∀ r r' : ℕ → A,
        (∀ w, w ∉ (pnx ψ ρ (pnx φ ρ n).2.2).1.map Prod.snd → r w = r' w) →
        ((pnx φ ρ n).2.1.Holds I r ↔ (pnx φ ρ n).2.1.Holds I r') := by
      intro r r' h
      apply holds_congr
      intro z hz
      apply h
      intro hz'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz'
      have h2 := mem_pnx ψ ρ _ q hq
      rcases free_pnx φ ρ n _ hz with h1 | ⟨w, hw, hwz⟩
      · obtain ⟨q', hq', hq'z⟩ := List.mem_map.mp h1
        have := mem_pnx φ ρ n q' hq'
        omega
      · have := hρφ w hw
        have := le_pnx φ ρ n
        omega
    have hQ : ∀ r r' : ℕ → A, (∀ w, w ∉ (pnx φ ρ n).1.map Prod.snd → r w = r' w) →
        ((pnx ψ ρ (pnx φ ρ n).2.2).2.1.Holds I r ↔
          (pnx ψ ρ (pnx φ ρ n).2.2).2.1.Holds I r') := by
      intro r r' h
      apply holds_congr
      intro z hz
      apply h
      intro hz'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz'
      have h2 := mem_pnx φ ρ n q hq
      rcases free_pnx ψ ρ _ _ hz with h1 | ⟨w, hw, hwz⟩
      · obtain ⟨q', hq', hq'z⟩ := List.mem_map.mp h1
        have := mem_pnx ψ ρ _ q' hq'
        omega
      · have := hρ w (Or.inr hw)
        omega
    have key := QPre_and _ _ _ _ hP hQ r
    rw [ihφ ρ n hρφ, ihψ ρ _ hρψ] at key
    exact key
  | or φ ψ ihφ ihψ =>
    intro ρ n hρ r
    have hρφ : ∀ w, φ.Free w → ρ w < n := fun w hw => hρ w (Or.inl hw)
    have hρψ : ∀ w, ψ.Free w → ρ w < (pnx φ ρ n).2.2 :=
      fun w hw => lt_of_lt_of_le (hρ w (Or.inr hw)) (le_pnx φ ρ n)
    have hP : ∀ r r' : ℕ → A,
        (∀ w, w ∉ (pnx ψ ρ (pnx φ ρ n).2.2).1.map Prod.snd → r w = r' w) →
        ((pnx φ ρ n).2.1.Holds I r ↔ (pnx φ ρ n).2.1.Holds I r') := by
      intro r r' h
      apply holds_congr
      intro z hz
      apply h
      intro hz'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz'
      have h2 := mem_pnx ψ ρ _ q hq
      rcases free_pnx φ ρ n _ hz with h1 | ⟨w, hw, hwz⟩
      · obtain ⟨q', hq', hq'z⟩ := List.mem_map.mp h1
        have := mem_pnx φ ρ n q' hq'
        omega
      · have := hρφ w hw
        have := le_pnx φ ρ n
        omega
    have hQ : ∀ r r' : ℕ → A, (∀ w, w ∉ (pnx φ ρ n).1.map Prod.snd → r w = r' w) →
        ((pnx ψ ρ (pnx φ ρ n).2.2).2.1.Holds I r ↔
          (pnx ψ ρ (pnx φ ρ n).2.2).2.1.Holds I r') := by
      intro r r' h
      apply holds_congr
      intro z hz
      apply h
      intro hz'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz'
      have h2 := mem_pnx φ ρ n q hq
      rcases free_pnx ψ ρ _ _ hz with h1 | ⟨w, hw, hwz⟩
      · obtain ⟨q', hq', hq'z⟩ := List.mem_map.mp h1
        have := mem_pnx ψ ρ _ q' hq'
        omega
      · have := hρ w (Or.inr hw)
        omega
    have key := QPre_or _ _ _ _ hP hQ r
    rw [ihφ ρ n hρφ, ihψ ρ _ hρψ] at key
    exact key
  | ex x φ ih =>
    intro ρ n hρ r
    have hρ' : ∀ w, φ.Free w → Function.update ρ x n w < n + 1 := by
      intro w hw
      by_cases hwx : w = x
      · subst hwx; simp
      · rw [Function.update_of_ne hwx]; exact Nat.lt_succ_of_lt (hρ w ⟨hwx, hw⟩)
    simp only [pnx, QPre, Fml.Holds]
    refine exists_congr fun a => ?_
    rw [ih _ _ hρ']
    apply holds_congr
    intro w hw
    by_cases hwx : w = x
    · subst hwx; simp
    · simp only [Function.comp_apply, Function.update_of_ne hwx]
      have : ρ w ≠ n := Nat.ne_of_lt (hρ w ⟨hwx, hw⟩)
      rw [Function.update_of_ne this]
  | all x φ ih =>
    intro ρ n hρ r
    have hρ' : ∀ w, φ.Free w → Function.update ρ x n w < n + 1 := by
      intro w hw
      by_cases hwx : w = x
      · subst hwx; simp
      · rw [Function.update_of_ne hwx]; exact Nat.lt_succ_of_lt (hρ w ⟨hwx, hw⟩)
    simp only [pnx, QPre, Fml.Holds]
    refine forall_congr' fun a => ?_
    rw [ih _ _ hρ']
    apply holds_congr
    intro w hw
    by_cases hwx : w = x
    · subst hwx; simp
    · simp only [Function.comp_apply, Function.update_of_ne hwx]
      have : ρ w ≠ n := Nat.ne_of_lt (hρ w ⟨hwx, hw⟩)
      rw [Function.update_of_ne this]

end DescUnary

end OpenProblems
