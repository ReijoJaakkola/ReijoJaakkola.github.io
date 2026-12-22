import OpenProblems.Alg.Basic
import OpenProblems.GRA.Tuples

/-!
# 001, lower bound: variable notation and its compilation into the algebra

Section "Fourfold exponential hardness of unrestricted satisfiability", subsection "Compilation into
the algebra" of the manuscript *Satisfiability of the ordered algebraic fragment* (001). The gadgets
of the lower bound are written in variable notation and compiled into terms of
`GRA(s, E, ¬, C, ∩, ∃)` (`Alg.algOps`).

**Formulas.** A formula `φ : Fm σ` is read in a context `(x₀, …, x_{k-1})` of `k` variables, a
list of length `k`. Its atoms are `b(x₀, …, x_{j-2}, x_i)` with `j` the arity of the base relation
`b`, which is a relation symbol `R`, its swap `sR`, or the equality `E⊤_j` of the last two
coordinates (`Base`). The connectives are `¬`, `∧`, the quantifier `∃x_k` that extends the context
by one variable, and `swp`, the swap of the last two variables of the context. These are the
readings available in the algebra: the first coordinate of a context is its anchor, and a binary
relation can be read between the anchor and any other variable, and also in reverse.

**Right lifts.** For a `k`-ary term `T` the right lift `T⁺` is a fresh `(k+1)`-ary predicate
constrained by `∃T⁺ = T = ∀T⁺`, so that `T⁺(ā, b) ↔ T(ā)` (`lift_iff`). Starting from a base
relation `b` of arity `j`, the terms `b, s(b⁺), s(s(b⁺)⁺), …` (`chainT`) read `b` at the variables
`x₀, …, x_{j-2}, x_{i-1}` in a context of `i` variables; right lifts of these (`liftT`) read it in
larger contexts. Each lift is a fresh symbol `lc b i n` of the extended vocabulary `ext σ`, and its
two defining equations are collected in `defs`. A unary test at coordinate `i` is the case `j = 1`.
No operator `C` and no permutation of a whole tuple is needed.

**Main results.**
* `compile_iff`: if the lift equations hold, the compiled term denotes exactly the tuples that
  satisfy the formula.
* `std`: every structure for `σ` expands to the lift symbols so that the lift equations hold.
* `out sys`, the conjunction of the compiled sentences of a system and of their lift equations,
  is satisfiable iff the system has a model (`sat_out_iff`), and likewise for finite
  satisfiability (`finSat_out_iff`).
* `uses_out`: `out sys` is a term of `GRA(s, E, ¬, C, ∩, ∃)`; `predArityLe_out`: if every context
  has at most `N` variables, every relation symbol of `out sys` has arity at most `N`;
  `size_out`: its size is linear in the size of the system.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA GRA.Term

/-! ### Base relations and formulas -/

/-- The relations at the leaves of formulas: a relation symbol, its swap, and the equality of the
last two coordinates of a `j`-ary tuple. -/
inductive Base (σ : Vocab) : Type
  | rel (R : σ.Sym)
  | srel (R : σ.Sym)
  | eqv (j : ℕ)

variable {σ : Vocab}

namespace Base

/-- The arity of a base relation. -/
def ar : Base σ → ℕ
  | rel R => σ.arity R
  | srel R => σ.arity R
  | eqv j => j

/-- Well-formed base relations: positive arity, at least two for swaps and equalities. -/
def OK : Base σ → Prop
  | rel R => 1 ≤ σ.arity R
  | srel R => 2 ≤ σ.arity R
  | eqv j => 2 ≤ j

end Base

/-- An interpretation of `σ` on `A` with relations given as predicates of lists. Only lists of
the arity of the symbol matter. -/
abbrev LInterp (σ : Vocab) (A : Type) : Type := σ.Sym → List A → Prop

/-- The relation denoted by a base relation. -/
def Base.Holds {A : Type} (J : LInterp σ A) : Base σ → List A → Prop
  | rel R, l => J R l
  | srel R, l => J R (sw l)
  | eqv _, l => sw l = l

/-- Formulas in variable notation. In a context of `k` variables, `atom b i` is
`b(x₀, …, x_{j-2}, x_i)` with `j = b.ar`, `ex φ` is `∃x_k φ`, and `swp φ` is `φ` with the last two
variables exchanged. -/
inductive Fm (σ : Vocab) : Type
  | atom (b : Base σ) (i : ℕ)
  | tt
  | neg (φ : Fm σ)
  | and (φ ψ : Fm σ)
  | ex (φ : Fm σ)
  | swp (φ : Fm σ)

namespace Fm

/-- Satisfaction of a formula by a context, a list of values of the variables. -/
def Holds {A : Type} (J : LInterp σ A) : Fm σ → List A → Prop
  | atom b i, l => ∃ a, l[i]? = some a ∧ b.Holds J (l.take (b.ar - 1) ++ [a])
  | tt, _ => True
  | neg φ, l => ¬ φ.Holds J l
  | and φ ψ, l => φ.Holds J l ∧ ψ.Holds J l
  | ex φ, l => ∃ a, φ.Holds J (l ++ [a])
  | swp φ, l => φ.Holds J (sw l)

/-- `φ` is a formula in a context of `k` variables, and no context inside it has more than `N`
variables. -/
def Scoped (N : ℕ) : ℕ → Fm σ → Prop
  | k, atom b i => b.OK ∧ b.ar ≤ i + 1 ∧ i < k ∧ k ≤ N
  | k, tt => k ≤ N
  | k, neg φ => φ.Scoped N k
  | k, and φ ψ => φ.Scoped N k ∧ ψ.Scoped N k
  | k, ex φ => φ.Scoped N (k + 1)
  | k, swp φ => 2 ≤ k ∧ φ.Scoped N k

/-- The number of nodes of a formula. -/
def size : Fm σ → ℕ
  | atom _ _ => 1
  | tt => 1
  | neg φ => φ.size + 1
  | and φ ψ => φ.size + ψ.size + 1
  | ex φ => φ.size + 1
  | swp φ => φ.size + 1

theorem one_le_size (φ : Fm σ) : 1 ≤ φ.size := by
  cases φ <;> simp [size]

/-! #### Derived connectives -/

/-- Disjunction. -/
def or (φ ψ : Fm σ) : Fm σ := neg (and (neg φ) (neg ψ))
/-- Implication. -/
def imp (φ ψ : Fm σ) : Fm σ := neg (and φ (neg ψ))
/-- Equivalence. -/
def iff (φ ψ : Fm σ) : Fm σ := and (imp φ ψ) (imp ψ φ)
/-- Universal quantification of the next variable. -/
def all (φ : Fm σ) : Fm σ := neg (ex (neg φ))
/-- Falsity. -/
def ff : Fm σ := neg tt
/-- Conjunction of a list. -/
def conj : List (Fm σ) → Fm σ
  | [] => tt
  | φ :: l => and φ (conj l)
/-- Disjunction of a list. -/
def disj : List (Fm σ) → Fm σ
  | [] => ff
  | φ :: l => or φ (disj l)

section Sem

variable {A : Type} {J : LInterp σ A}

@[simp] theorem holds_tt {l : List A} : tt.Holds J l := trivial
@[simp] theorem holds_neg {φ : Fm σ} {l : List A} : (neg φ).Holds J l ↔ ¬ φ.Holds J l := Iff.rfl
@[simp] theorem holds_and {φ ψ : Fm σ} {l : List A} :
    (and φ ψ).Holds J l ↔ φ.Holds J l ∧ ψ.Holds J l := Iff.rfl
@[simp] theorem holds_ex {φ : Fm σ} {l : List A} :
    (ex φ).Holds J l ↔ ∃ a, φ.Holds J (l ++ [a]) := Iff.rfl
@[simp] theorem holds_swp {φ : Fm σ} {l : List A} : (swp φ).Holds J l ↔ φ.Holds J (sw l) :=
  Iff.rfl
@[simp] theorem holds_or {φ ψ : Fm σ} {l : List A} :
    (or φ ψ).Holds J l ↔ φ.Holds J l ∨ ψ.Holds J l := by
  simp only [or, holds_neg, holds_and]; tauto
@[simp] theorem holds_imp {φ ψ : Fm σ} {l : List A} :
    (imp φ ψ).Holds J l ↔ (φ.Holds J l → ψ.Holds J l) := by
  simp only [imp, holds_neg, holds_and]; tauto
@[simp] theorem holds_iff {φ ψ : Fm σ} {l : List A} :
    (iff φ ψ).Holds J l ↔ (φ.Holds J l ↔ ψ.Holds J l) := by
  simp only [iff, holds_and, holds_imp]; tauto
@[simp] theorem holds_all {φ : Fm σ} {l : List A} :
    (all φ).Holds J l ↔ ∀ a, φ.Holds J (l ++ [a]) := by
  simp only [all, holds_neg, holds_ex, not_exists, not_not]
@[simp] theorem holds_ff {l : List A} : ¬ (ff : Fm σ).Holds J l := by simp [ff]
@[simp] theorem holds_conj {Φ : List (Fm σ)} {l : List A} :
    (conj Φ).Holds J l ↔ ∀ φ ∈ Φ, φ.Holds J l := by
  induction Φ with
  | nil => simp [conj]
  | cons φ Φ ih => simp [conj, ih]
@[simp] theorem holds_disj {Φ : List (Fm σ)} {l : List A} :
    (disj Φ).Holds J l ↔ ∃ φ ∈ Φ, φ.Holds J l := by
  induction Φ with
  | nil => simp [disj]
  | cons φ Φ ih => simp [disj, ih]

end Sem

end Fm

/-! ### The extended vocabulary and the compilation -/

/-- The symbols of the compiled terms: the symbols of `σ`, the lift symbols `lc b i n` (the
`n`-fold right lift of `chainT b i`, of arity `i + n`), and a symbol `dum j` of each arity `j`
from which the full relation `⊤_j` is defined. -/
inductive ESym (σ : Vocab) : Type
  | base (R : σ.Sym)
  | lc (b : Base σ) (i n : ℕ)
  | dum (j : ℕ)

/-- The arity of a symbol of the extended vocabulary. -/
@[reducible] def ESym.ar : ESym σ → ℕ
  | base R => σ.arity R
  | lc _ i n => i + n
  | dum j => j

/-- The extended vocabulary. -/
abbrev ext (σ : Vocab) : Vocab := ⟨ESym σ, ESym.ar⟩

/-- The symbol `R` as a symbol of the extended vocabulary. -/
abbrev bs (R : σ.Sym) : (ext σ).Sym := ESym.base R

/-- The term of a base relation. -/
def Base.term : Base σ → Term (ext σ)
  | .rel R => atom (ESym.base R)
  | .srel R => swap (atom (ESym.base R))
  | .eqv j => eq (Alg.top (atom (ESym.dum j)))

/-- `chainT b i` reads `b` at `x₀, …, x_{j-2}, x_{i-1}` in a context of `i ≥ j = b.ar` variables:
`b` itself for `i = j`, and `s(chainT b (i-1))⁺` after that. -/
def chainT (b : Base σ) (i : ℕ) : Term (ext σ) :=
  if i ≤ b.ar then b.term else swap (atom (ESym.lc b (i - 1) 1))

/-- The `n`-fold right lift of `chainT b i`. -/
def liftT (b : Base σ) (i : ℕ) : ℕ → Term (ext σ)
  | 0 => chainT b i
  | n + 1 => atom (ESym.lc b i (n + 1))

/-- The equations `∃P = T` and `T = ∀P` that make `P` the right lift of `T`. -/
def liftEqs (P T : Term (ext σ)) : List (Term (ext σ)) :=
  [Alg.eqn (proj P) T, Alg.eqn T (all P)]

/-- The lift equations of `lc b i' 1` for `b.ar ≤ i' < i`. -/
def chainDefs (b : Base σ) : ℕ → List (Term (ext σ))
  | 0 => []
  | i + 1 => chainDefs b i ++ if b.ar ≤ i then liftEqs (atom (ESym.lc b i 1)) (chainT b i) else []

/-- The lift equations of `lc b i n'` for `1 ≤ n' ≤ n`. -/
def towerDefs (b : Base σ) (i : ℕ) : ℕ → List (Term (ext σ))
  | 0 => []
  | n + 1 => towerDefs b i n ++ liftEqs (atom (ESym.lc b i (n + 1))) (liftT b i n)

/-- The term of the atom `b(x₀, …, x_{j-2}, x_i)` in a context of `k` variables. -/
def atomT (b : Base σ) (i k : ℕ) : Term (ext σ) := liftT b (i + 1) (k - 1 - i)

/-- The lift equations used by `atomT b i k`. -/
def atomDefs (b : Base σ) (i k : ℕ) : List (Term (ext σ)) :=
  chainDefs b (i + 1) ++ towerDefs b (i + 1) (k - 1 - i)

/-- The full `k`-ary relation `⊤_k`. -/
def topT (k : ℕ) : Term (ext σ) := Alg.top (atom (ESym.dum k))

/-- The compilation of a formula in a context of `k` variables. -/
def compile : ℕ → Fm σ → Term (ext σ)
  | k, .atom b i => atomT b i k
  | k, .tt => topT k
  | k, .neg φ => neg (compile k φ)
  | k, .and φ ψ => inter (compile k φ) (compile k ψ)
  | k, .ex φ => proj (compile (k + 1) φ)
  | k, .swp φ => swap (compile k φ)

/-- The lift equations used by the compilation of a formula. -/
def defs : ℕ → Fm σ → List (Term (ext σ))
  | k, .atom b i => atomDefs b i k
  | _, .tt => []
  | k, .neg φ => defs k φ
  | k, .and φ ψ => defs k φ ++ defs k ψ
  | k, .ex φ => defs (k + 1) φ
  | k, .swp φ => defs k φ

/-- The conjunction of nullary terms. -/
def conjT : List (Term (ext σ)) → Term (ext σ)
  | [] => topT 0
  | T :: Ts => inter T (conjT Ts)

/-- **The term of a system**: the conjunction of the compiled sentences and of their lift
equations. -/
def out (sys : List (Fm σ)) : Term (ext σ) :=
  conjT (sys.map (compile 0) ++ sys.flatMap (defs 0))

/-! ### Arities -/

theorem arity_baseTerm {b : Base σ} (hb : b.OK) : b.term.arity = b.ar := by
  cases b with
  | rel R => rfl
  | srel R => rfl
  | eqv j => show (Alg.top (atom (ESym.dum j) : Term (ext σ))).arity = j; rw [Alg.arity_top]; rfl

theorem arity_chainT {b : Base σ} (hb : b.OK) {i : ℕ} (hi : b.ar ≤ i) : (chainT b i).arity = i := by
  unfold chainT
  split_ifs with h
  · rw [arity_baseTerm hb]; omega
  · show (i - 1) + 1 = i
    have : 1 ≤ b.ar := by cases b <;> simp_all [Base.OK, Base.ar] <;> omega
    omega

theorem arity_liftT {b : Base σ} (hb : b.OK) {i : ℕ} (hi : b.ar ≤ i) (n : ℕ) :
    (liftT b i n).arity = i + n := by
  cases n with
  | zero => exact arity_chainT hb hi
  | succ n => rfl

theorem arity_topT (k : ℕ) : (topT k : Term (ext σ)).arity = k := by
  unfold topT; rw [Alg.arity_top]; rfl

theorem arity_compile {N : ℕ} : ∀ (φ : Fm σ) (k : ℕ), φ.Scoped N k → (compile k φ).arity = k
  | .atom b i, k, h => by
      obtain ⟨hb, hbi, hik, -⟩ := h
      show (liftT b (i + 1) (k - 1 - i)).arity = k
      rw [arity_liftT hb hbi]; omega
  | .tt, k, _ => arity_topT k
  | .neg φ, k, h => arity_compile φ k h
  | .and φ ψ, k, h => by
      show (if (compile k φ).arity = (compile k ψ).arity then (compile k φ).arity else 0) = k
      rw [arity_compile φ k h.1, arity_compile ψ k h.2]; simp
  | .ex φ, k, h => by
      show (compile (k + 1) φ).arity - 1 = k
      rw [arity_compile φ (k + 1) h]; omega
  | .swp φ, k, h => arity_compile φ k h.2

/-! ### Semantics of base terms and lifts -/

section Lifts

variable {A : Type}

/-- The relations of `σ` in a structure for the extended vocabulary. -/
def toL (I : (ext σ).Interp A) : LInterp σ A := fun R l => Holds I (atom (ESym.base R)) l

/-- The intended meaning of `chainT b i`. -/
def chMean (J : LInterp σ A) (b : Base σ) (i : ℕ) (l : List A) : Prop :=
  l.length = i ∧ (Fm.atom b (i - 1)).Holds J l

/-- The intended meaning of the lift symbol `lc b i n`. -/
def lcMean (J : LInterp σ A) (b : Base σ) (i n : ℕ) (l : List A) : Prop :=
  l.length = i + n ∧ chMean J b i (l.take i)

/-- **The standard expansion** of a structure for `σ`: the lift symbols get their intended
meanings. -/
def std (J : LInterp σ A) : (ext σ).Interp A
  | .base R => fun v => J R (List.ofFn v)
  | .lc b i n => fun v => lcMean J b i n (List.ofFn v)
  | .dum _ => fun _ => False

theorem one_le_ar {b : Base σ} (hb : b.OK) : 1 ≤ b.ar := by
  cases b <;> simp_all [Base.OK, Base.ar] <;> omega

theorem holds_baseTerm {I : (ext σ).Interp A} {b : Base σ} (hb : b.OK) {l : List A} :
    Holds I b.term l ↔ l.length = b.ar ∧ b.Holds (toL I) l := by
  cases b with
  | rel R =>
    show Holds I (atom (ESym.base R)) l ↔ l.length = σ.arity R ∧ Holds I (atom (ESym.base R)) l
    exact ⟨fun h => ⟨holds_length _ h, h⟩, fun h => h.2⟩
  | srel R =>
    have h2 : 2 ≤ (atom (ESym.base R) : Term (ext σ)).arity := hb
    show Holds I (swap (atom (ESym.base R))) l ↔
      l.length = σ.arity R ∧ Holds I (atom (ESym.base R)) (sw l)
    rw [holds_swap_iff, ite_eq_left h2]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨?_, h⟩
      have := holds_length _ h
      rw [length_sw] at this
      exact this
    · rintro ⟨hl, h⟩
      refine ⟨?_, h⟩
      have : 2 ≤ σ.arity R := hb
      omega
  | eqv j =>
    have hj : 2 ≤ j := hb
    show Holds I (eq (Alg.top (atom (ESym.dum j)))) l ↔ l.length = j ∧ sw l = l
    have ht : (Alg.top (atom (ESym.dum j) : Term (ext σ))).arity = j := by rw [Alg.arity_top]; rfl
    rw [holds_eq_iff, ht]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(holds_length _ h1).trans ht, (h2 hj).2⟩
    · rintro ⟨hl, hs⟩
      exact ⟨Alg.holds_top _ (by rw [hl]; rfl), fun _ => ⟨by omega, hs⟩⟩

/-- **The right lift.** If `∃P = T` and `T = ∀P` hold, then `P(ā, a) ↔ T(ā)`. -/
theorem lift_iff {I : (ext σ).Interp A} {P T : Term (ext σ)} (hP : P.arity = T.arity + 1)
    (h : ∀ E ∈ liftEqs P T, Holds I E []) {l : List A} (hl : l.length = T.arity) (a : A) :
    Holds I P (l ++ [a]) ↔ Holds I T l := by
  have h1 := h (Alg.eqn (proj P) T) (by simp [liftEqs])
  have h2 := h (Alg.eqn T (all P)) (by simp [liftEqs])
  have hP1 : 1 ≤ P.arity := by omega
  have e1 : (proj P).arity = T.arity := by show P.arity - 1 = T.arity; omega
  have e2 : T.arity = (all P).arity := by show T.arity = P.arity - 1; omega
  rw [Alg.holds_eqn e1] at h1
  rw [Alg.holds_eqn e2] at h2
  have k1 := h1 l (by rw [e1]; exact hl)
  have k2 := h2 l hl
  rw [holds_proj_of_pos hP1] at k1
  rw [GRA.Term.holds_all hP1 (by omega)] at k2
  constructor
  · intro hPa; exact k1.mp ⟨a, hPa⟩
  · intro hT; exact k2.mp hT a

/-- Conversely, the lift equations hold when `P(ā, a) ↔ T(ā)`, over a non-empty domain. -/
theorem liftEqs_hold [Nonempty A] {I : (ext σ).Interp A} {P T : Term (ext σ)}
    (hP : P.arity = T.arity + 1)
    (h : ∀ (l : List A) (a : A), l.length = T.arity → (Holds I P (l ++ [a]) ↔ Holds I T l)) :
    ∀ E ∈ liftEqs P T, Holds I E [] := by
  have hP1 : 1 ≤ P.arity := by omega
  have e1 : (proj P).arity = T.arity := by show P.arity - 1 = T.arity; omega
  have e2 : T.arity = (all P).arity := by show T.arity = P.arity - 1; omega
  intro E hE
  simp only [liftEqs, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl
  · rw [Alg.holds_eqn e1]
    intro l hl
    rw [e1] at hl
    rw [holds_proj_of_pos hP1]
    constructor
    · rintro ⟨a, ha⟩; exact (h l a hl).mp ha
    · intro hT; exact ⟨Classical.arbitrary A, (h l _ hl).mpr hT⟩
  · rw [Alg.holds_eqn e2]
    intro l hl
    rw [GRA.Term.holds_all hP1 (by omega)]
    constructor
    · intro hT a; exact (h l a hl).mpr hT
    · intro hall; exact (h l _ hl).mp (hall (Classical.arbitrary A))

/-- The atom `b(x₀, …, x_{j-2}, x_i)` with `x_i` the last variable of a context `l ++ [a]`. -/
theorem holds_atom_last {J : LInterp σ A} {b : Base σ} {l : List A} {a : A}
    (h : b.ar ≤ l.length + 1) :
    (Fm.atom b l.length).Holds J (l ++ [a]) ↔ b.Holds J (l.take (b.ar - 1) ++ [a]) := by
  simp only [Fm.Holds, List.getElem?_concat_length, Option.some.injEq, exists_eq_left']
  rw [List.take_append_of_le_length (by omega)]

/-- The context `l` of length `j` is `l.take (j - 1) ++ [last]`. -/
theorem chMean_base {J : LInterp σ A} {b : Base σ} (hb : b.OK) {l : List A} :
    chMean J b b.ar l ↔ l.length = b.ar ∧ b.Holds J l := by
  have h1 := one_le_ar hb
  unfold chMean
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, ?_⟩
    rcases eq_nil_or_snoc l with rfl | ⟨l', x, rfl⟩
    · simp at hl; omega
    · simp only [List.length_append, List.length_singleton] at hl
      have e : b.ar - 1 = l'.length := by omega
      rw [e, holds_atom_last (by omega), e, List.take_length] at h
      exact h
  · rintro ⟨hl, h⟩
    refine ⟨hl, ?_⟩
    rcases eq_nil_or_snoc l with rfl | ⟨l', x, rfl⟩
    · simp at hl; omega
    · simp only [List.length_append, List.length_singleton] at hl
      have e : b.ar - 1 = l'.length := by omega
      rw [e, holds_atom_last (by omega), e, List.take_length]
      exact h

/-- One step of the chain: `chMean b (i+1) (l₀ ++ [x, y]) ↔ chMean b i (l₀ ++ [y])`. -/
theorem chMean_succ {J : LInterp σ A} {b : Base σ} (hb : b.OK) {i : ℕ} (hi : b.ar ≤ i)
    {l₀ : List A} {x y : A} (hl : l₀.length + 1 = i) :
    chMean J b (i + 1) (l₀ ++ [x, y]) ↔ chMean J b i (l₀ ++ [y]) := by
  have h1 := one_le_ar hb
  unfold chMean
  have e1 : l₀ ++ [x, y] = (l₀ ++ [x]) ++ [y] := by simp
  have e2 : i + 1 - 1 = (l₀ ++ [x]).length := by simp; omega
  have e3 : i - 1 = l₀.length := by omega
  rw [e1, e2, holds_atom_last (by simp; omega), e3, holds_atom_last (by omega)]
  simp only [List.length_append, List.length_singleton]
  rw [List.take_append_of_le_length (by omega)]
  constructor
  · rintro ⟨-, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨-, h⟩; exact ⟨by omega, h⟩

/-- **The chain of lifts reads its base relation.** -/
theorem chain_iff {I : (ext σ).Interp A} {b : Base σ} (hb : b.OK) :
    ∀ i, b.ar ≤ i → (∀ E ∈ chainDefs b i, Holds I E []) →
      ∀ l, (Holds I (chainT b i) l ↔ chMean (toL I) b i l) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _ l
    unfold chainT
    rw [ite_eq_left (Nat.le_refl _), holds_baseTerm hb, chMean_base hb]
  | succ i hi ih =>
    intro hd l
    have hdi : ∀ E ∈ chainDefs b i, Holds I E [] := fun E hE =>
      hd E (by simp only [chainDefs, List.mem_append]; exact Or.inl hE)
    have hlift : ∀ E ∈ liftEqs (atom (ESym.lc b i 1)) (chainT b i), Holds I E [] := fun E hE =>
      hd E (by simp only [chainDefs, List.mem_append, ite_eq_left hi]; exact Or.inr hE)
    have h1 := one_le_ar hb
    have har : (atom (ESym.lc b i 1) : Term (ext σ)).arity = (chainT b i).arity + 1 := by
      rw [arity_chainT hb hi]; rfl
    have hc : chainT b (i + 1) = swap (atom (ESym.lc b i 1)) := by
      unfold chainT; rw [ite_eq_right (by omega)]; rfl
    rw [hc, holds_swap_iff, ite_eq_left (show 2 ≤ (atom (ESym.lc b i 1) : Term (ext σ)).arity
      from show 2 ≤ i + 1 by omega)]
    by_cases hl : l.length = i + 1
    · obtain ⟨l₀, x, y, rfl⟩ := exists_append_pair (show 2 ≤ l.length by omega)
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      rw [sw_append_pair, chMean_succ hb hi (by omega)]
      have e : l₀ ++ [y, x] = (l₀ ++ [y]) ++ [x] := by simp
      rw [e, lift_iff har hlift (by rw [arity_chainT hb hi]; simp; omega), ih hdi]
      simp
    · constructor
      · rintro ⟨-, h⟩
        have := holds_length _ h
        rw [length_sw] at this
        exact absurd this hl
      · rintro ⟨h, -⟩; exact absurd h hl

theorem chMean_take {J : LInterp σ A} {b : Base σ} {i : ℕ} {l : List A} (h : l.length = i) :
    chMean J b i (l.take i) ↔ chMean J b i l := by
  rw [List.take_of_length_le (by omega)]

/-- **The tower of lifts.** -/
theorem tower_iff {I : (ext σ).Interp A} {b : Base σ} (hb : b.OK) {i : ℕ} (hi : b.ar ≤ i)
    (hch : ∀ E ∈ chainDefs b i, Holds I E []) :
    ∀ n, (∀ E ∈ towerDefs b i n, Holds I E []) →
      ∀ l, (Holds I (liftT b i n) l ↔ l.length = i + n ∧ chMean (toL I) b i (l.take i)) := by
  intro n
  induction n with
  | zero =>
    intro _ l
    show Holds I (chainT b i) l ↔ _
    rw [chain_iff hb i hi hch]
    constructor
    · intro h; exact ⟨by rw [h.1]; rfl, by rw [List.take_of_length_le (Nat.le_of_eq h.1)]; exact h⟩
    · rintro ⟨hl, h⟩; rwa [List.take_of_length_le (by omega)] at h
  | succ n ih =>
    intro hd l
    have hdn : ∀ E ∈ towerDefs b i n, Holds I E [] := fun E hE =>
      hd E (by simp only [towerDefs, List.mem_append]; exact Or.inl hE)
    have hlift : ∀ E ∈ liftEqs (atom (ESym.lc b i (n + 1))) (liftT b i n), Holds I E [] :=
      fun E hE => hd E (by simp only [towerDefs, List.mem_append]; exact Or.inr hE)
    have har : (atom (ESym.lc b i (n + 1)) : Term (ext σ)).arity = (liftT b i n).arity + 1 := by
      rw [arity_liftT hb hi]; rfl
    show Holds I (atom (ESym.lc b i (n + 1))) l ↔ _
    by_cases hl : l.length = i + (n + 1)
    · obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
        rcases eq_nil_or_snoc l with rfl | h
        · simp at hl
        · exact h
      simp only [List.length_append, List.length_singleton] at hl
      rw [lift_iff har hlift (by rw [arity_liftT hb hi]; omega), ih hdn,
        List.take_append_of_le_length (by omega)]
      simp only [List.length_append, List.length_singleton]
      constructor
      · rintro ⟨-, h⟩; exact ⟨by omega, h⟩
      · rintro ⟨-, h⟩; exact ⟨by omega, h⟩
    · constructor
      · intro h; exact absurd (holds_length _ h) hl
      · rintro ⟨h, -⟩; exact absurd h hl

/-- **Atoms compile correctly.** -/
theorem atomT_iff {I : (ext σ).Interp A} {b : Base σ} (hb : b.OK) {i k : ℕ}
    (hbi : b.ar ≤ i + 1) (hik : i < k) (hd : ∀ E ∈ atomDefs b i k, Holds I E [])
    {l : List A} (hl : l.length = k) :
    Holds I (atomT b i k) l ↔ (Fm.atom b i).Holds (toL I) l := by
  have hch : ∀ E ∈ chainDefs b (i + 1), Holds I E [] := fun E hE =>
    hd E (by simp only [atomDefs, List.mem_append]; exact Or.inl hE)
  have hto : ∀ E ∈ towerDefs b (i + 1) (k - 1 - i), Holds I E [] := fun E hE =>
    hd E (by simp only [atomDefs, List.mem_append]; exact Or.inr hE)
  unfold atomT
  rw [tower_iff hb hbi hch _ hto]
  unfold chMean
  simp only [List.length_take, Nat.add_sub_cancel, Fm.Holds]
  rw [List.getElem?_take_of_lt (by omega), List.take_take,
    show min (b.ar - 1) (i + 1) = b.ar - 1 by omega]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h; exact ⟨by omega, by omega, h⟩

/-- **Compilation is correct**, given the lift equations. -/
theorem compile_iff {I : (ext σ).Interp A} {N : ℕ} :
    ∀ (φ : Fm σ) (k : ℕ), φ.Scoped N k → (∀ E ∈ defs k φ, Holds I E []) →
      ∀ l : List A, l.length = k → (Holds I (compile k φ) l ↔ φ.Holds (toL I) l)
  | .atom b i, k, h, hd, l, hl => atomT_iff h.1 h.2.1 h.2.2.1 hd hl
  | .tt, k, _, _, l, hl => by
      show Holds I (topT k) l ↔ True
      exact iff_true_intro (Alg.holds_top _ (by rw [hl]; rfl))
  | .neg φ, k, h, hd, l, hl => by
      show Holds I (neg (compile k φ)) l ↔ ¬ φ.Holds (toL I) l
      rw [holds_neg_iff (by rw [arity_compile φ k h, hl]), compile_iff φ k h hd l hl]
  | .and φ ψ, k, h, hd, l, hl => by
      show Holds I (inter (compile k φ) (compile k ψ)) l ↔ φ.Holds (toL I) l ∧ ψ.Holds (toL I) l
      have hd1 : ∀ E ∈ defs k φ, Holds I E [] := fun E hE =>
        hd E (by simp only [defs, List.mem_append]; exact Or.inl hE)
      have hd2 : ∀ E ∈ defs k ψ, Holds I E [] := fun E hE =>
        hd E (by simp only [defs, List.mem_append]; exact Or.inr hE)
      show (compile k φ).arity = (compile k ψ).arity ∧ _ ∧ _ ↔ _
      rw [arity_compile φ k h.1, arity_compile ψ k h.2, compile_iff φ k h.1 hd1 l hl,
        compile_iff ψ k h.2 hd2 l hl]
      simp
  | .ex φ, k, h, hd, l, hl => by
      show Holds I (proj (compile (k + 1) φ)) l ↔ ∃ a, φ.Holds (toL I) (l ++ [a])
      rw [holds_proj_of_pos (by rw [arity_compile φ (k + 1) h]; omega)]
      exact exists_congr fun a => compile_iff φ (k + 1) h hd _ (by simp [hl])
  | .swp φ, k, h, hd, l, hl => by
      show Holds I (swap (compile k φ)) l ↔ φ.Holds (toL I) (sw l)
      rw [holds_swap_iff, arity_compile φ k h.2, ite_eq_left h.1,
        compile_iff φ k h.2 hd _ (by rw [length_sw, hl])]
      exact ⟨fun h' => h'.2, fun h' => ⟨by have := h.1; omega, h'⟩⟩

/-! #### The standard expansion satisfies the lift equations -/

theorem toL_std {J : LInterp σ A} {R : σ.Sym} {l : List A} :
    toL (std J) R l ↔ l.length = σ.arity R ∧ J R l := by
  constructor
  · rintro ⟨h, hv⟩
    refine ⟨h, ?_⟩
    have e := ofFn_get_cast (A := A) h
    change J R (List.ofFn _) at hv
    rwa [e] at hv
  · rintro ⟨h, hv⟩
    refine ⟨h, ?_⟩
    change J R (List.ofFn _)
    rwa [ofFn_get_cast (A := A) h]

theorem holds_std_lc {J : LInterp σ A} {b : Base σ} {i n : ℕ} {l : List A} :
    Holds (std J) (atom (ESym.lc b i n)) l ↔ lcMean J b i n l := by
  constructor
  · rintro ⟨h, hv⟩
    have e := ofFn_get_cast (A := A) h
    change lcMean J b i n (List.ofFn _) at hv
    rwa [e] at hv
  · intro hv
    have h : l.length = i + n := hv.1
    refine ⟨h, ?_⟩
    change lcMean J b i n (List.ofFn _)
    rwa [ofFn_get_cast (A := A) h]

theorem baseHolds_toL_std {J : LInterp σ A} {b : Base σ} {l : List A} (hl : l.length = b.ar) :
    b.Holds (toL (std J)) l ↔ b.Holds J l := by
  cases b with
  | rel R => exact toL_std.trans (and_iff_right hl)
  | srel R => exact toL_std.trans (and_iff_right (by rw [length_sw]; exact hl))
  | eqv j => exact Iff.rfl

theorem chMean_toL_std {J : LInterp σ A} {b : Base σ} (hb : b.OK) {i : ℕ} (hi : b.ar ≤ i)
    {l : List A} : chMean (toL (std J)) b i l ↔ chMean J b i l := by
  unfold chMean
  apply and_congr_right
  intro hl
  simp only [Fm.Holds]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  apply baseHolds_toL_std
  have := one_le_ar hb
  simp only [List.length_append, List.length_take, List.length_singleton]
  omega

theorem std_chain [Nonempty A] {J : LInterp σ A} {b : Base σ} (hb : b.OK) :
    ∀ i, b.ar ≤ i → ∀ l, (Holds (std J) (chainT b i) l ↔ chMean J b i l) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro l
    unfold chainT
    rw [ite_eq_left (Nat.le_refl _), holds_baseTerm hb, chMean_base hb]
    exact and_congr_right fun hl => baseHolds_toL_std hl
  | succ i hi _ =>
    intro l
    have h1 := one_le_ar hb
    have hc : chainT b (i + 1) = swap (atom (ESym.lc b i 1)) := by
      unfold chainT; rw [ite_eq_right (by omega)]; rfl
    rw [hc, holds_swap_iff, ite_eq_left (show 2 ≤ (atom (ESym.lc b i 1) : Term (ext σ)).arity
      from show 2 ≤ i + 1 by omega), holds_std_lc]
    by_cases hl : l.length = i + 1
    · obtain ⟨l₀, x, y, rfl⟩ := exists_append_pair (show 2 ≤ l.length by omega)
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      rw [sw_append_pair, chMean_succ hb hi (by omega)]
      unfold lcMean
      have e : l₀ ++ [y, x] = (l₀ ++ [y]) ++ [x] := by simp
      rw [e, List.take_append_of_le_length (by simp; omega),
        List.take_of_length_le (by simp; omega)]
      simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]
      exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
    · constructor
      · rintro ⟨-, h, -⟩
        rw [length_sw] at h
        exact absurd h hl
      · rintro ⟨h, -⟩; exact absurd h hl

theorem std_liftT [Nonempty A] {J : LInterp σ A} {b : Base σ} (hb : b.OK) {i : ℕ}
    (hi : b.ar ≤ i) (n : ℕ) (l : List A) :
    Holds (std J) (liftT b i n) l ↔ l.length = i + n ∧ chMean J b i (l.take i) := by
  cases n with
  | zero =>
    show Holds (std J) (chainT b i) l ↔ _
    rw [std_chain hb i hi]
    constructor
    · intro h; exact ⟨by rw [h.1]; rfl, by rw [List.take_of_length_le (Nat.le_of_eq h.1)]; exact h⟩
    · rintro ⟨hl, h⟩; rwa [List.take_of_length_le (by omega)] at h
  | succ n => exact holds_std_lc

theorem std_liftEqs [Nonempty A] {J : LInterp σ A} {b : Base σ} (hb : b.OK) {i : ℕ}
    (hi : b.ar ≤ i) (n : ℕ) :
    ∀ E ∈ liftEqs (atom (ESym.lc b i (n + 1))) (liftT b i n), Holds (std J) E [] := by
  have har : (atom (ESym.lc b i (n + 1)) : Term (ext σ)).arity = (liftT b i n).arity + 1 := by
    rw [arity_liftT hb hi]; rfl
  apply liftEqs_hold har
  intro l a hl
  rw [arity_liftT hb hi] at hl
  rw [holds_std_lc, std_liftT hb hi]
  unfold lcMean
  rw [List.take_append_of_le_length (by omega)]
  simp only [List.length_append, List.length_singleton]
  exact ⟨fun h => ⟨hl, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

theorem std_chainDefs [Nonempty A] {J : LInterp σ A} {b : Base σ} (hb : b.OK) :
    ∀ i, ∀ E ∈ chainDefs b i, Holds (std J) E []
  | 0 => by simp [chainDefs]
  | i + 1 => by
      intro E hE
      simp only [chainDefs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact std_chainDefs hb i E hE
      · by_cases hi : b.ar ≤ i
        · rw [ite_eq_left hi] at hE
          exact std_liftEqs hb hi 0 E hE
        · rw [ite_eq_right hi] at hE; simp at hE

theorem std_towerDefs [Nonempty A] {J : LInterp σ A} {b : Base σ} (hb : b.OK) {i : ℕ}
    (hi : b.ar ≤ i) : ∀ n, ∀ E ∈ towerDefs b i n, Holds (std J) E []
  | 0 => by simp [towerDefs]
  | n + 1 => by
      intro E hE
      simp only [towerDefs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact std_towerDefs hb hi n E hE
      · exact std_liftEqs hb hi n E hE

/-- **The standard expansion satisfies all lift equations.** -/
theorem std_defs [Nonempty A] {J : LInterp σ A} {N : ℕ} :
    ∀ (φ : Fm σ) (k : ℕ), φ.Scoped N k → ∀ E ∈ defs k φ, Holds (std J) E []
  | .atom b i, k, h, E, hE => by
      simp only [defs, atomDefs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact std_chainDefs h.1 _ E hE
      · exact std_towerDefs h.1 h.2.1 _ E hE
  | .tt, _, _, E, hE => by simp [defs] at hE
  | .neg φ, k, h, E, hE => std_defs φ k h E hE
  | .and φ ψ, k, h, E, hE => by
      simp only [defs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact std_defs φ k h.1 E hE
      · exact std_defs ψ k h.2 E hE
  | .ex φ, k, h, E, hE => std_defs φ (k + 1) h E hE
  | .swp φ, k, h, E, hE => std_defs φ k h.2 E hE

/-- In the standard expansion the formulas mean what they mean in the original structure. -/
theorem holds_toL_std {J : LInterp σ A} {N : ℕ} :
    ∀ (φ : Fm σ) (k : ℕ), φ.Scoped N k → ∀ l : List A, l.length = k →
      (φ.Holds (toL (std J)) l ↔ φ.Holds J l)
  | .atom b i, k, h, l, hl => by
      obtain ⟨hb, hbi, hik, -⟩ := h
      simp only [Fm.Holds]
      apply exists_congr
      intro a
      apply and_congr_right
      intro _
      apply baseHolds_toL_std
      have := one_le_ar hb
      simp only [List.length_append, List.length_take, List.length_singleton]
      omega
  | .tt, _, _, _, _ => Iff.rfl
  | .neg φ, k, h, l, hl => not_congr (holds_toL_std φ k h l hl)
  | .and φ ψ, k, h, l, hl => and_congr (holds_toL_std φ k h.1 l hl) (holds_toL_std ψ k h.2 l hl)
  | .ex φ, k, h, l, hl => exists_congr fun a => holds_toL_std φ (k + 1) h _ (by simp [hl])
  | .swp φ, k, h, l, hl => holds_toL_std φ k h.2 _ (by rw [length_sw, hl])

end Lifts

/-! ### Systems -/

section Systems

variable {A : Type}

theorem arity_mem_liftEqs {E P T : Term (ext σ)} (h : E ∈ liftEqs P T) : E.arity = 0 := by
  simp only [liftEqs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact Alg.arity_eqn _ _

theorem arity_mem_chainDefs {E : Term (ext σ)} {b : Base σ} :
    ∀ i, E ∈ chainDefs b i → E.arity = 0
  | 0, h => by simp [chainDefs] at h
  | i + 1, h => by
      simp only [chainDefs, List.mem_append] at h
      rcases h with h | h
      · exact arity_mem_chainDefs i h
      · split_ifs at h
        · exact arity_mem_liftEqs h
        · simp at h

theorem arity_mem_towerDefs {E : Term (ext σ)} {b : Base σ} {i : ℕ} :
    ∀ n, E ∈ towerDefs b i n → E.arity = 0
  | 0, h => by simp [towerDefs] at h
  | n + 1, h => by
      simp only [towerDefs, List.mem_append] at h
      rcases h with h | h
      · exact arity_mem_towerDefs n h
      · exact arity_mem_liftEqs h

theorem arity_eqn_mem {E : Term (ext σ)} {k : ℕ} {φ : Fm σ} (hE : E ∈ defs k φ) :
    E.arity = 0 := by
  induction φ generalizing k with
  | atom b i =>
    simp only [defs, atomDefs, List.mem_append] at hE
    rcases hE with hE | hE
    · exact arity_mem_chainDefs _ hE
    · exact arity_mem_towerDefs _ hE
  | tt => simp [defs] at hE
  | neg φ ih => exact ih hE
  | and φ ψ ih1 ih2 =>
    simp only [defs, List.mem_append] at hE
    rcases hE with hE | hE
    · exact ih1 hE
    · exact ih2 hE
  | ex φ ih => exact ih hE
  | swp φ ih => exact ih hE

theorem holds_conjT {I : (ext σ).Interp A} :
    ∀ (Ts : List (Term (ext σ))), (∀ T ∈ Ts, T.arity = 0) →
      (Holds I (conjT Ts) [] ↔ ∀ T ∈ Ts, Holds I T [])
  | [], _ => by
      simp only [conjT, List.not_mem_nil, false_implies, implies_true, iff_true]
      exact Alg.holds_top _ (by rfl)
  | T :: Ts, h => by
      have hT := h T (by simp)
      have hTs : ∀ T ∈ Ts, T.arity = 0 := fun T' hT' => h T' (by simp [hT'])
      have ha : (conjT Ts).arity = 0 := by
        cases Ts with
        | nil => exact arity_topT 0
        | cons T' Ts' =>
          show (if T'.arity = (conjT Ts').arity then T'.arity else 0) = 0
          split_ifs <;> simp_all
      show T.arity = (conjT Ts).arity ∧ Holds I T [] ∧ Holds I (conjT Ts) [] ↔ _
      rw [hT, ha, holds_conjT Ts hTs]
      simp

theorem arity_conjT : ∀ (Ts : List (Term (ext σ))), (conjT Ts).arity = 0
  | [] => arity_topT 0
  | T :: Ts => by
      show (if T.arity = (conjT Ts).arity then T.arity else 0) = 0
      rw [arity_conjT Ts]
      split_ifs with h <;> simp [h]

theorem arity_out (sys : List (Fm σ)) : (out sys).arity = 0 := arity_conjT _

theorem holds_out_iff {I : (ext σ).Interp A} {N : ℕ} {sys : List (Fm σ)}
    (hs : ∀ φ ∈ sys, φ.Scoped N 0) :
    Holds I (out sys) [] ↔
      (∀ φ ∈ sys, Holds I (compile 0 φ) []) ∧ ∀ φ ∈ sys, ∀ E ∈ defs 0 φ, Holds I E [] := by
  unfold out
  rw [holds_conjT]
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · intro h
      exact ⟨fun φ hφ => h _ (Or.inl ⟨φ, hφ, rfl⟩), fun φ hφ E hE => h E (Or.inr ⟨φ, hφ, hE⟩)⟩
    · rintro ⟨h1, h2⟩ T (⟨φ, hφ, rfl⟩ | ⟨φ, hφ, hE⟩)
      · exact h1 φ hφ
      · exact h2 φ hφ T hE
  · intro T hT
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hT
    rcases hT with ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, hE⟩
    · exact arity_compile φ 0 (hs φ hφ)
    · exact arity_eqn_mem hE

/-- **Soundness of the compiled system**: a model of `out sys` is a model of `sys`. -/
theorem out_sound {I : (ext σ).Interp A} {N : ℕ} {sys : List (Fm σ)}
    (hs : ∀ φ ∈ sys, φ.Scoped N 0) (h : Holds I (out sys) []) :
    ∀ φ ∈ sys, φ.Holds (toL I) [] := by
  rw [holds_out_iff hs] at h
  intro φ hφ
  exact (compile_iff φ 0 (hs φ hφ) (h.2 φ hφ) [] rfl).mp (h.1 φ hφ)

/-- **Completeness of the compiled system**: the standard expansion of a model of `sys` is a
model of `out sys`. -/
theorem out_complete [Nonempty A] {J : LInterp σ A} {N : ℕ} {sys : List (Fm σ)}
    (hs : ∀ φ ∈ sys, φ.Scoped N 0) (h : ∀ φ ∈ sys, φ.Holds J []) :
    Holds (std J) (out sys) [] := by
  rw [holds_out_iff hs]
  have hd : ∀ φ ∈ sys, ∀ E ∈ defs 0 φ, Holds (std J) E [] := fun φ hφ =>
    std_defs φ 0 (hs φ hφ)
  refine ⟨fun φ hφ => ?_, hd⟩
  rw [compile_iff φ 0 (hs φ hφ) (hd φ hφ) [] rfl, holds_toL_std φ 0 (hs φ hφ) [] rfl]
  exact h φ hφ

/-- **The compiled system is satisfiable iff the system has a model.** -/
theorem sat_out_iff {N : ℕ} {sys : List (Fm σ)} (hs : ∀ φ ∈ sys, φ.Scoped N 0) :
    Sat (out sys) ↔ ∃ (A : Type) (_ : Nonempty A) (J : LInterp σ A), ∀ φ ∈ sys, φ.Holds J [] := by
  constructor
  · rintro ⟨A, hA, I, l, h⟩
    have hl : l = [] := List.length_eq_zero_iff.mp ((holds_length _ h).trans (arity_out sys))
    subst hl
    exact ⟨A, hA, toL I, out_sound hs h⟩
  · rintro ⟨A, hA, J, h⟩
    exact ⟨A, hA, std J, [], out_complete hs h⟩

/-- **The compiled system is finitely satisfiable iff the system has a finite model.** -/
theorem finSat_out_iff {N : ℕ} {sys : List (Fm σ)} (hs : ∀ φ ∈ sys, φ.Scoped N 0) :
    FinSat (out sys) ↔
      ∃ (A : Type) (_ : Nonempty A) (_ : Finite A) (J : LInterp σ A), ∀ φ ∈ sys, φ.Holds J [] := by
  constructor
  · rintro ⟨A, hA, hf, I, l, h⟩
    have hl : l = [] := List.length_eq_zero_iff.mp ((holds_length _ h).trans (arity_out sys))
    subst hl
    exact ⟨A, hA, hf, toL I, out_sound hs h⟩
  · rintro ⟨A, hA, hf, J, h⟩
    exact ⟨A, hA, hf, std J, [], out_complete hs h⟩

end Systems

end AlgLower

end OpenProblems
