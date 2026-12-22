import OpenProblems.AlgLower.Bits

/-!
# The vocabulary of the lower-bound construction

All systems of Section `alg:sec:fourfold` of the manuscript are written over one vocabulary
`voc`. Its symbols are named after the manuscript:

* the address sort `I` with labels `lab j`, the tree (`Tn`, depth bits `dep j`, children `Ch`,
  child polarity `Pc`, leaves `Leaf`), the word relation `B`, the address predicates `adr c j`
  of inequality witnesses, the block sort `D` with the maps `H0`, `H1`, the last block `Dl` and
  the sort `A` (Lemma `alg:lem:large`);
* the grid sort `V`, the tournament `Tour`, the sum-of-squares sort `W` with its map `g`, the
  arithmetic sorts `Sg`, `V1`, `V2`, `P1`, `P2`, `W2`, `W3`, `W6`, the Ferrers relations `F δ`
  with their wrap flags `G δ` and auxiliary rows `X δ`, the permutations `T δ`, the division rows
  `Q`, `R`, `Y`, `R1`, `Z`, `Q1`, `Z2`, and the steps `Hor`, `Ver` (Lemma `alg:lem:grid`);
* the tiles `tile t` and the bottom-row markers `bot i` of the tiling reduction;
* private relations `pr t j a` of gadget instances: instance `t`, slot `j`, arity `a`.

Every symbol used in the constructions has arity at most five.

The file also contains the evaluation of atoms on explicit contexts.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

/-- The relation symbols of the lower-bound construction. -/
inductive Sym : Type
  | I | lab (j : ℕ) | Tn | dep (j : ℕ) | Ch | Pc | Leaf | B | adr (c j : ℕ)
  | D | H0 | H1 | Dl | A
  | V | Tour | W | g | Sg | V1 | V2 | P1 | P2 | W2 | W3 | W6
  | F (δ : Bool) | G (δ : Bool) | X (δ : Bool) | T (δ : Bool)
  | Q | R | Y | R1 | Z | Q1 | Z2 | Hor | Ver
  | tile (t : ℕ) | bot (i : ℕ)
  | pr (t j a : ℕ)
  deriving DecidableEq

namespace Sym

/-- Arities. -/
@[reducible] def ar : Sym → ℕ
  | I => 1 | lab _ => 1 | Tn => 1 | dep _ => 1 | Ch => 2 | Pc => 1 | Leaf => 1 | B => 2
  | adr _ _ => 2 | D => 1 | H0 => 2 | H1 => 2 | Dl => 1 | A => 1
  | V => 1 | Tour => 2 | W => 1 | g => 2 | Sg => 1 | V1 => 1 | V2 => 1 | P1 => 1 | P2 => 1
  | W2 => 1 | W3 => 1 | W6 => 1 | F _ => 2 | G _ => 1 | X _ => 2 | T _ => 2
  | Q => 2 | R => 2 | Y => 2 | R1 => 2 | Z => 2 | Q1 => 2 | Z2 => 2 | Hor => 2 | Ver => 2
  | tile _ => 1 | bot _ => 1
  | pr _ _ a => a

end Sym

/-- The vocabulary of the lower-bound construction. -/
@[reducible] def voc : Vocab := ⟨Sym, Sym.ar⟩

@[simp] theorem voc_arity (s : Sym) : voc.arity s = s.ar := rfl

/-! ### Atoms -/

/-- `s` read at coordinate `i`: `s(xᵢ)` for unary `s` and `s(x₀, xᵢ)` for binary `s`. -/
abbrev ra (s : Sym) (i : ℕ) : Fm voc := .atom (.rel s) i

/-- The converse reading `s(xᵢ, x₀)` of a binary `s`. -/
abbrev rs (s : Sym) (i : ℕ) : Fm voc := .atom (.srel s) i

/-- The equality `x_a = x_i`. -/
abbrev eqa (a i : ℕ) : Fm voc := .atom (.eqv (a + 2)) i

/-- Exclusive disjunction. -/
def Fm.xor {σ : Vocab} (φ ψ : Fm σ) : Fm σ := .neg (.iff φ ψ)

@[simp] theorem Fm.holds_xor {σ : Vocab} {α : Type} {J : LInterp σ α} {φ ψ : Fm σ}
    {l : List α} : (Fm.xor φ ψ).Holds J l ↔ ¬ (φ.Holds J l ↔ ψ.Holds J l) := by
  simp [Fm.xor]

@[simp] theorem scoped_xor {σ : Vocab} {N k : ℕ} {φ ψ : Fm σ} :
    (Fm.xor φ ψ).Scoped N k ↔ φ.Scoped N k ∧ ψ.Scoped N k := by
  simp only [Fm.xor, scoped_neg, scoped_iff]

theorem size_xor {σ : Vocab} (φ ψ : Fm σ) : (Fm.xor φ ψ).size = 2 * φ.size + 2 * ψ.size + 8 := by
  simp only [Fm.xor, Fm.iff, Fm.imp, Fm.size]; omega

@[simp] theorem sw_two {α : Type} (a b : α) : sw [a, b] = [b, a] := by
  simpa using sw_append_pair [] a b

@[simp] theorem sw_three {α : Type} (a b c : α) : sw [a, b, c] = [a, c, b] := by
  simpa using sw_append_pair [a] b c

@[simp] theorem sw_four {α : Type} (a b c d : α) : sw [a, b, c, d] = [a, b, d, c] := by
  simpa using sw_append_pair [a, b] c d

@[simp] theorem sw_five {α : Type} (a b c d e : α) : sw [a, b, c, d, e] = [a, b, c, e, d] := by
  simpa using sw_append_pair [a, b, c] d e

section Atoms

variable {α : Type} {J : LInterp voc α}

theorem holds_ra1 {s : Sym} (hs : s.ar = 1) {i : ℕ} {l : List α} :
    (ra s i).Holds J l ↔ ∃ a, l[i]? = some a ∧ J s [a] := by
  simp only [ra, Fm.Holds, Base.Holds, Base.ar, voc_arity, hs, Nat.sub_self, List.take_zero,
    List.nil_append]

theorem holds_ra2 {s : Sym} (hs : s.ar = 2) {i : ℕ} {x : α} {l : List α} :
    (ra s i).Holds J (x :: l) ↔ ∃ a, (x :: l)[i]? = some a ∧ J s [x, a] := by
  simp only [ra, Fm.Holds, Base.Holds, Base.ar, voc_arity, hs]
  simp

theorem holds_rs2 {s : Sym} (hs : s.ar = 2) {i : ℕ} {x : α} {l : List α} :
    (rs s i).Holds J (x :: l) ↔ ∃ a, (x :: l)[i]? = some a ∧ J s [a, x] := by
  simp only [rs, Fm.Holds, Base.Holds, Base.ar, voc_arity, hs]
  simp

theorem holds_eqa {a i : ℕ} {l : List α} (ha : a < l.length) :
    (eqa a i).Holds J l ↔ l[i]? = l[a]? := by
  simp only [eqa, Fm.Holds, Base.Holds, Base.ar, show a + 2 - 1 = a + 1 by omega]
  rw [List.take_add_one, List.getElem?_eq_getElem ha]
  simp only [Option.toList_some, List.append_assoc, List.singleton_append, sw_append_pair,
    List.append_cancel_left_eq, List.cons.injEq, and_true]
  constructor
  · rintro ⟨y, hy, rfl, -⟩; exact hy
  · intro h; exact ⟨_, h, rfl, rfl⟩

end Atoms

end AlgLower

end OpenProblems
