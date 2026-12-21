import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polyadic Boolean modal logic: syntax and semantics

Dissertation §3.1 (printed pp. 63–66), restricted to the operators of Question 2 (p. 149):
cyclic permutation `p`, swap `s` and relation complement `¬`, together with the global diamond
`⟨E⟩` of `PML(p, s) + ⟨E⟩` (manuscript 003, Theorem `mod:th:pos`). Intersection and the relative
operators `\`, `∪` of p. 63 are not needed for Question 2.

* A *term* over a relation symbol `R` is a word `o₁ ⋯ oₘ` over `p, s, ¬` applied to `R`; it
  denotes `o₁(o₂(⋯ oₘ R))`. Its interpretation follows the clauses of p. 63. With `k` the arity,
  `(a₀, …, a_{k-1}) ∈ ⟦T⟧` iff `(a_{k-1}, a₀, …, a_{k-2}) ∈ ⟦pT⟧`, iff
  `(a₀, …, a_{k-3}, a_{k-1}, a_{k-2}) ∈ ⟦sT⟧`; and `⟦¬T⟧` is the complement of `⟦T⟧` in `W^k`.
  Here the clauses are stated as preimages (`b ∈ ⟦pT⟧ ↔ b ∘ finRotate k ∈ ⟦T⟧`).
  `PML/Sanity.lean` derives the set-builder form of p. 63 from them.
* Arities are at least two by construction: a symbol `R` has arity `nargs R + 2`. Terms are
  `k`-ary for `k ≥ 2` on p. 63.
* **Reading of the diamond clause (p. 66).** The dissertation writes `(w, w₀, …, w_{k-1}) ∈ ⟦ℛ⟧`
  with `𝔐, w_ℓ ⊩ ψ_ℓ` for `1 ≤ ℓ ≤ k`, an index slip. We read it as the manuscript does
  (`(w, w₁, …, w_{r-1})` with `w_i ⊩ ψ_i`): the `ℓ`-th argument is evaluated at the `ℓ`-th
  successor. For a tuple `b : Fin (m + 2) → W`, `b 0` is the current world and argument `j` is
  evaluated at `b j.succ`.
* Kripke models have non-empty domains (p. 62). `Satisfiable` is pointed satisfiability.
* Subformula *occurrences* are addressed by paths (`List ℕ`, read from the root), as for SCL.

**Not yet author-audited.**
-/

universe u v

namespace Dissertation

namespace PML

/-- A signature of accessibility relation symbols. The symbol `R` has arity `nargs R + 2`. -/
structure Sig : Type 1 where
  /-- The relation symbols. -/
  Sym : Type
  /-- The arity of `R` minus two. -/
  nargs : Sym → ℕ

/-- Relation operators: cyclic permutation `p`, swap `s`, complement `¬` (p. 63). -/
inductive Op : Type
  | p
  | s
  | neg
  deriving DecidableEq

/-- Formulas of `PML(p, s, ¬) + ⟨E⟩` over `σ`, with proposition symbols from `ℕ` (p. 65). -/
inductive Fml (σ : Sig) : Type
  | prop (P : ℕ)
  | neg (φ : Fml σ)
  | conj (φ ψ : Fml σ)
  /-- `⟨T⟩(ψ₀, …, ψ_m)` for the term `T = ws R`, of arity `m + 2`. -/
  | dia (R : σ.Sym) (ws : List Op) (args : Fin (σ.nargs R + 1) → Fml σ)
  /-- The global diamond `⟨E⟩`. -/
  | E (φ : Fml σ)

/-- A Kripke model over `σ` on the domain `W` (p. 62). Non-emptiness of `W` is required where
it is used (`Satisfiable`). -/
structure Model (σ : Sig) (W : Type u) where
  /-- The accessibility relations. -/
  rel : ∀ R : σ.Sym, Set (Fin (σ.nargs R + 2) → W)
  /-- The valuation of the proposition symbols. -/
  val : ℕ → Set W

variable {σ : Sig} {W : Type u}

/-- The swap of the last two coordinates of a `(m + 2)`-tuple. -/
def swapLast (m : ℕ) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))

/-- The interpretation of the term `ws R` (p. 63). -/
def termSem (M : Model σ W) (R : σ.Sym) : List Op → Set (Fin (σ.nargs R + 2) → W)
  | [] => M.rel R
  | .p :: ws => {b | b ∘ finRotate (σ.nargs R + 2) ∈ termSem M R ws}
  | .s :: ws => {b | b ∘ swapLast (σ.nargs R) ∈ termSem M R ws}
  | .neg :: ws => (termSem M R ws)ᶜ

namespace Fml

/-- Truth at a world (pp. 65–66). -/
def Sat (M : Model σ W) : Fml σ → W → Prop
  | prop P, w => w ∈ M.val P
  | neg φ, w => ¬ φ.Sat M w
  | conj φ ψ, w => φ.Sat M w ∧ ψ.Sat M w
  | dia R ws args, w => ∃ b ∈ termSem M R ws, b 0 = w ∧ ∀ j, (args j).Sat M (b j.succ)
  | E φ, _ => ∃ v, φ.Sat M v

/-- The length of a formula. Every symbol, every operator of a term and every argument position
counts, so the arity of every relation symbol used in `φ` is at most `φ.size`. -/
def size : Fml σ → ℕ
  | prop _ => 1
  | neg φ => φ.size + 1
  | conj φ ψ => φ.size + ψ.size + 1
  | dia _ ws args => ws.length + 1 + ∑ j, (args j).size
  | E φ => φ.size + 1

/-- `φ` is a formula of `PML(p, s) + ⟨E⟩`: no term uses complement. -/
def CompFree : Fml σ → Prop
  | prop _ => True
  | neg φ => φ.CompFree
  | conj φ ψ => φ.CompFree ∧ ψ.CompFree
  | dia _ ws args => Op.neg ∉ ws ∧ ∀ j, (args j).CompFree
  | E φ => φ.CompFree

/-- `φ` is a formula of `PML(p, s, ¬)`: no global diamond. -/
def EFree : Fml σ → Prop
  | prop _ => True
  | neg φ => φ.EFree
  | conj φ ψ => φ.EFree ∧ ψ.EFree
  | dia _ _ args => ∀ j, (args j).EFree
  | E _ => False

/-! ### Occurrences -/

/-- The children of a node: argument `j` of a diamond is child `j`; unary nodes have child `0`;
conjunctions have children `0` and `1`. -/
def child : Fml σ → ℕ → Option (Fml σ)
  | neg φ, 0 => some φ
  | conj φ _, 0 => some φ
  | conj _ ψ, 1 => some ψ
  | dia R _ args, j => if h : j < σ.nargs R + 1 then some (args ⟨j, h⟩) else none
  | E φ, 0 => some φ
  | _, _ => none

/-- The subformula occurrence at a path. -/
def subAt : Fml σ → List ℕ → Option (Fml σ)
  | φ, [] => some φ
  | φ, j :: q => (φ.child j).bind fun ψ => ψ.subAt q

/-- All paths of occurrences. -/
def paths : Fml σ → List (List ℕ)
  | prop _ => [[]]
  | neg φ => [] :: φ.paths.map (0 :: ·)
  | conj φ ψ => [] :: (φ.paths.map (0 :: ·) ++ ψ.paths.map (1 :: ·))
  | dia _ _ args => [] :: (List.ofFn fun j => (args j).paths.map (j.val :: ·)).flatten
  | E φ => [] :: φ.paths.map (0 :: ·)

@[simp] theorem subAt_nil (φ : Fml σ) : φ.subAt [] = some φ := rfl

theorem subAt_cons (φ : Fml σ) (j : ℕ) (q : List ℕ) :
    φ.subAt (j :: q) = (φ.child j).bind fun ψ => ψ.subAt q := rfl

theorem subAt_append (φ : Fml σ) (p q : List ℕ) :
    φ.subAt (p ++ q) = (φ.subAt p).bind fun ψ => ψ.subAt q := by
  induction p generalizing φ with
  | nil => simp [subAt]
  | cons j p ih =>
    simp only [List.cons_append, subAt]
    cases φ.child j <;> simp [ih]

theorem subAt_snoc_of_eq {φ ψ : Fml σ} {p : List ℕ} (h : φ.subAt p = some ψ) (j : ℕ) :
    φ.subAt (p ++ [j]) = ψ.child j := by
  rw [subAt_append, h, Option.bind_some]
  simp only [subAt]
  cases ψ.child j <;> rfl

@[simp] theorem child_neg (φ : Fml σ) : (neg φ).child 0 = some φ := rfl

@[simp] theorem child_conj_zero (φ ψ : Fml σ) : (conj φ ψ).child 0 = some φ := rfl

@[simp] theorem child_conj_one (φ ψ : Fml σ) : (conj φ ψ).child 1 = some ψ := rfl

@[simp] theorem child_E (φ : Fml σ) : (E φ).child 0 = some φ := rfl

@[simp] theorem child_dia (R : σ.Sym) (ws : List Op) (args : Fin (σ.nargs R + 1) → Fml σ)
    (j : Fin (σ.nargs R + 1)) : (dia R ws args).child j.val = some (args j) := by
  simp [child, j.isLt]

theorem mem_paths_iff {φ : Fml σ} {q : List ℕ} : q ∈ φ.paths ↔ (φ.subAt q).isSome := by
  induction φ generalizing q with
  | prop P => cases q <;> simp [paths, subAt, child]
  | neg φ ih =>
    rcases q with _ | ⟨j, q⟩
    · simp [paths]
    · rcases j with _ | j <;> simp [paths, subAt, child, ih]
  | conj φ ψ ihφ ihψ =>
    rcases q with _ | ⟨j, q⟩
    · simp [paths]
    · rcases j with _ | _ | j <;> simp [paths, subAt, child, ihφ, ihψ]
  | E φ ih =>
    rcases q with _ | ⟨j, q⟩
    · simp [paths]
    · rcases j with _ | j <;> simp [paths, subAt, child, ih]
  | dia R ws args ih =>
    rcases q with _ | ⟨j, q⟩
    · simp [paths]
    · simp only [paths, List.mem_cons, reduceCtorEq, false_or, List.mem_flatten, List.mem_ofFn,
        Set.mem_range, subAt, child]
      constructor
      · rintro ⟨l, ⟨i, rfl⟩, hl⟩
        obtain ⟨q', hq', hq⟩ := List.mem_map.1 hl
        simp only [List.cons.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        simp only [i.isLt, dite_true, Option.bind_some]
        exact (ih i).1 hq'
      · intro h
        by_cases hj : j < σ.nargs R + 1
        · simp only [hj, dite_true, Option.bind_some] at h
          exact ⟨_, ⟨⟨j, hj⟩, rfl⟩, List.mem_map.2 ⟨q, (ih ⟨j, hj⟩).2 h, rfl⟩⟩
        · simp [hj] at h

theorem one_le_size (φ : Fml σ) : 1 ≤ φ.size := by
  cases φ <;> simp only [size] <;> omega

theorem length_paths_le (φ : Fml σ) : φ.paths.length ≤ φ.size := by
  induction φ with
  | prop P => simp [paths, size]
  | neg φ ih => simp [paths, size]; omega
  | conj φ ψ ihφ ihψ => simp [paths, size]; omega
  | E φ ih => simp [paths, size]; omega
  | dia R ws args ih =>
    simp only [paths, List.length_cons, List.length_flatten, List.map_ofFn, size]
    have h1 : (List.ofFn ((List.length ∘ fun j => List.map (fun x => j.val :: x) (args j).paths))).sum
        = ∑ j, (args j).paths.length := by
      rw [List.sum_ofFn]; simp
    rw [h1]
    have h2 : ∑ j, (args j).paths.length ≤ ∑ j, (args j).size :=
      Finset.sum_le_sum fun j _ => ih j
    omega

theorem size_child_lt {φ ψ : Fml σ} {j : ℕ} (h : φ.child j = some ψ) : ψ.size < φ.size := by
  cases φ with
  | prop P => simp [child] at h
  | neg φ => rcases j with _ | j <;> simp [child] at h; subst h; simp [size]
  | conj φ₁ φ₂ =>
    rcases j with _ | _ | j <;> simp [child] at h <;> subst h <;> simp [size] <;> omega
  | E φ => rcases j with _ | j <;> simp [child] at h; subst h; simp [size]
  | dia R ws args =>
    simp only [child] at h
    split_ifs at h with hj
    simp only [Option.some.injEq] at h
    subst h
    simp only [size]
    have : (args ⟨j, hj⟩).size ≤ ∑ i, (args i).size :=
      Finset.single_le_sum (f := fun i => (args i).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨j, hj⟩ : Fin (σ.nargs R + 1)))
    omega

theorem size_subAt_le {φ ψ : Fml σ} {q : List ℕ} (h : φ.subAt q = some ψ) : ψ.size ≤ φ.size := by
  induction q generalizing φ with
  | nil => simp only [subAt_nil, Option.some.injEq] at h; subst h; exact le_rfl
  | cons j q ih =>
    simp only [subAt] at h
    cases hc : φ.child j with
    | none => simp [hc] at h
    | some χ =>
      simp only [hc, Option.bind_some] at h
      exact (ih h).trans (size_child_lt hc).le

/-- The arity of a relation symbol is at most the length of a diamond using it. -/
theorem nargs_add_two_le_size (R : σ.Sym) (ws : List Op) (args : Fin (σ.nargs R + 1) → Fml σ) :
    σ.nargs R + 2 ≤ (dia R ws args).size := by
  simp only [size]
  have : ∑ _j : Fin (σ.nargs R + 1), 1 ≤ ∑ j, (args j).size :=
    Finset.sum_le_sum fun j _ => one_le_size (args j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

end Fml

/-- Pointed satisfiability: true at some world of some model with a non-empty domain. -/
def Satisfiable (φ : Fml σ) : Prop :=
  ∃ (W : Type u) (_ : Nonempty W) (M : Model σ W) (w : W), φ.Sat M w

end PML

end Dissertation
