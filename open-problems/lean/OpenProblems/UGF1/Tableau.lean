import OpenProblems.UGF1.Compile
import Mathlib.Data.Finset.Max

/-!
# 005: the succinct tableau encoding (Lemma `int:lem:tableau`): the sentences

Lemma `int:lem:tableau` of 005 encodes the verification of computation tableaux of two
nondeterministic machines by sentences `α_m`, `β_m` of `UGF₁`. The machines enter the proof only
through the usual tableau description: legal cell labels, a condition on the first row, a
finite relation between three consecutive labels of a row and the central label of the next
row, and an acceptance condition. This file formalizes that description and the sentences.

**Window systems** (`WSys`). A window system has a finite set of cell labels and three
relations: `init c a` (label `a` may stand in the first row at a cell of kind `c`, see `Cls`),
`win ol a or ab` (the labels `ol`, `a`, `or` of a cell and its left and right neighbours, `none`
at the boundary, may be followed by `ab` in the next row) and `acc a` (an accepting label for
the last row at cell zero). Legality of single labels is part of these relations.

**Tableaux** (`Accepts`). Times and cells are `r`-bit numbers, written as bit vectors
`Fin r → Bool` with bit `0` least significant. The successor of a bit vector flips its trailing
`1`-bits and the `0`-bit before them (`SuccAt`, `flipTo`, `succO`); the predecessor is
symmetric (`PredAt`, `predO`). An input of length `2^m` is a function `w : (Fin m → Bool) → Bool`
on `m`-bit positions. A tableau for `w` labels every address `(t, i)`; the first row holds the
input at cells `i < 2^m` (cell `0` is marked first), the delimiter at cell `2^m` and blanks after
it (`cellCls`); consecutive rows form allowed windows; and the last row has an accepting label
at cell zero.

**The sentences.** An address is represented as in 005 by the order of two variables per bit.
The variables are `z = 0`, `o = 1`, `x_b = 2 + b` and `y_b = 2 + 2r + b` for the `k = 2r` address
bits `b` (the time bits `b < r`, then the cell bits `r + j`); 005 lists them as
`(z, o, x₁, y₁, …, x_k, y_k)`, which differs from the order used here only by a fixed permutation
of the argument places. All relation symbols have arity `4r + 2 = 2k + 2`: the common symbols `G`
and `I` and the private label symbols `T0 a`, `T1 a` (`TSym`, `TV`). The atom `atomD R D` applies
`R` to the variables with the pairs `(x_b, y_b)` exchanged for the bits `b` with `D b`
(`swapD`); every atom uses all variables of the guard `G(v̄)`.

* `addrF`: `Addr(v̄)`, `z ≠ o` and each pair `(x_b, y_b)` is `(z, o)` (bit `0`) or `(o, z)`
  (bit `1`).
* `closF`: equation `int:eq:closure`, `∀v̄ (G(v̄) → (Addr(v̄) → ⋀_b G(s_b v̄)))`.
* `univF κ`: `∀v̄ (G(v̄) → (Addr(v̄) → κ))`; the constraints (a)–(d) of 005 are `oneF`, `initF`,
  `stepF`, `accF`.
* `stepF` enumerates the `r` cases of the time successor and the `r + 1` cases of each of the
  cell predecessor and successor, as 005 does; the neighbouring labels are atoms `T_a(κ v̄)` with
  the corresponding pairs exchanged.
* `alphaT := sysF M0 T0`, `betaT := sysF M1 T1 ∧ ∃v̄ (G(v̄) ∧ Addr(v̄))` (`activeF`).

`alphaT_ugf1`, `betaT_ugf1`: both are `UGF₁` sentences (every block is closed and all its
atoms use exactly the guard's variables).
-/

namespace OpenProblems

open Dissertation UGF Fml

namespace UGF1

open scoped Classical

/-! ### Window systems and tableaux -/

/-- The kind of a cell of the first row: an input cell holding the bit `b` (`first` for cell
zero), the delimiter cell `2^m`, or a blank cell. -/
inductive Cls
  | inp (first b : Bool)
  | delim
  | blank

/-- All kinds of cells. -/
def allCls : List Cls :=
  [.inp true true, .inp true false, .inp false true, .inp false false, .delim, .blank]

theorem mem_allCls (c : Cls) : c ∈ allCls := by
  cases c with
  | inp f b => cases f <;> cases b <;> simp [allCls]
  | delim => simp [allCls]
  | blank => simp [allCls]

/-- A window system: the tableau description of a nondeterministic machine. -/
structure WSys where
  /-- The cell labels. -/
  Lab : Type
  [fin : Fintype Lab]
  /-- Labels allowed in the first row at a cell of the given kind. -/
  init : Cls → Lab → Prop
  /-- Allowed windows: left neighbour (`none` at cell zero), cell, right neighbour (`none` at
  the last cell), and the cell in the next row. -/
  win : Option Lab → Lab → Option Lab → Lab → Prop
  /-- Accepting labels (for the last row at cell zero). -/
  acc : Lab → Prop

attribute [instance] WSys.fin

section Bits

variable {r : ℕ}

/-- The successor of `b` flips the bits `0, …, c`: the bits below `c` are `1` and bit `c` is
`0`. -/
def SuccAt (c : Fin r) (b : Fin r → Bool) : Prop :=
  (∀ j : Fin r, j < c → b j = true) ∧ b c = false

/-- The predecessor of `b` flips the bits `0, …, c`: the bits below `c` are `0` and bit `c` is
`1`. -/
def PredAt (c : Fin r) (b : Fin r → Bool) : Prop :=
  (∀ j : Fin r, j < c → b j = false) ∧ b c = true

/-- Flip the bits `0, …, c`. -/
def flipTo (c : Fin r) (b : Fin r → Bool) : Fin r → Bool := fun j => if j ≤ c then !b j else b j

/-- The successor of a bit vector (`none` for the maximum). -/
noncomputable def succO (b : Fin r → Bool) : Option (Fin r → Bool) :=
  if h : ∃ c, SuccAt c b then some (flipTo h.choose b) else none

/-- The predecessor of a bit vector (`none` for zero). -/
noncomputable def predO (b : Fin r → Bool) : Option (Fin r → Bool) :=
  if h : ∃ c, PredAt c b then some (flipTo h.choose b) else none

theorem succAt_unique {c c' : Fin r} {b : Fin r → Bool} (h : SuccAt c b) (h' : SuccAt c' b) :
    c = c' := by
  rcases lt_trichotomy c c' with hc | hc | hc
  · have := h'.1 c hc
    rw [h.2] at this
    exact absurd this (by simp)
  · exact hc
  · have := h.1 c' hc
    rw [h'.2] at this
    exact absurd this (by simp)

theorem predAt_unique {c c' : Fin r} {b : Fin r → Bool} (h : PredAt c b) (h' : PredAt c' b) :
    c = c' := by
  rcases lt_trichotomy c c' with hc | hc | hc
  · have := h'.1 c hc
    rw [h.2] at this
    exact absurd this (by simp)
  · exact hc
  · have := h.1 c' hc
    rw [h'.2] at this
    exact absurd this (by simp)

theorem succO_of {c : Fin r} {b : Fin r → Bool} (h : SuccAt c b) :
    succO b = some (flipTo c b) := by
  have he : ∃ c, SuccAt c b := ⟨c, h⟩
  simp only [succO, he, dite_true]
  rw [succAt_unique he.choose_spec h]

theorem predO_of {c : Fin r} {b : Fin r → Bool} (h : PredAt c b) :
    predO b = some (flipTo c b) := by
  have he : ∃ c, PredAt c b := ⟨c, h⟩
  simp only [predO, he, dite_true]
  rw [predAt_unique he.choose_spec h]

theorem succAt_exists {b : Fin r → Bool} (h : ∃ j, b j = false) : ∃ c, SuccAt c b := by
  let S := Finset.univ.filter fun j => b j = false
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, by simp [S, hj]⟩
  refine ⟨S.min' hS, fun j hj => ?_, (Finset.mem_filter.1 (S.min'_mem hS)).2⟩
  by_contra hb
  have hjS : j ∈ S := by simpa [S] using hb
  exact absurd (S.min'_le j hjS) (not_le.2 hj)

theorem predAt_exists {b : Fin r → Bool} (h : ∃ j, b j = true) : ∃ c, PredAt c b := by
  let S := Finset.univ.filter fun j => b j = true
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, by simp [S, hj]⟩
  refine ⟨S.min' hS, fun j hj => ?_, (Finset.mem_filter.1 (S.min'_mem hS)).2⟩
  by_contra hb
  have hjS : j ∈ S := by simpa [S] using hb
  exact absurd (S.min'_le j hjS) (not_le.2 hj)

theorem succO_eq_none {b : Fin r → Bool} (h : ∀ j, b j = true) : succO b = none := by
  have : ¬ ∃ c, SuccAt c b := fun ⟨c, hc⟩ => by
    have := hc.2
    rw [h c] at this
    exact absurd this (by simp)
  simp [succO, this]

theorem predO_eq_none {b : Fin r → Bool} (h : ∀ j, b j = false) : predO b = none := by
  have : ¬ ∃ c, PredAt c b := fun ⟨c, hc⟩ => by
    have := hc.2
    rw [h c] at this
    exact absurd this (by simp)
  simp [predO, this]

theorem succO_some {b b' : Fin r → Bool} (h : succO b = some b') :
    ∃ c, SuccAt c b ∧ b' = flipTo c b := by
  by_cases he : ∃ c, SuccAt c b
  · obtain ⟨c, hc⟩ := he
    rw [succO_of hc] at h
    exact ⟨c, hc, (Option.some.inj h).symm⟩
  · simp [succO, he] at h

/-- The cases for the successor: the maximum, or the flip of the bits `0, …, c`. -/
theorem succO_cases (b : Fin r → Bool) :
    ((∀ j, b j = true) ∧ succO b = none) ∨
      ∃ c, SuccAt c b ∧ succO b = some (flipTo c b) := by
  by_cases h : ∀ j, b j = true
  · exact Or.inl ⟨h, succO_eq_none h⟩
  · push Not at h
    obtain ⟨c, hc⟩ := succAt_exists (by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simpa using hj⟩)
    exact Or.inr ⟨c, hc, succO_of hc⟩

/-- The cases for the predecessor: zero, or the flip of the bits `0, …, c`. -/
theorem predO_cases (b : Fin r → Bool) :
    ((∀ j, b j = false) ∧ predO b = none) ∨
      ∃ c, PredAt c b ∧ predO b = some (flipTo c b) := by
  by_cases h : ∀ j, b j = false
  · exact Or.inl ⟨h, predO_eq_none h⟩
  · push Not at h
    obtain ⟨c, hc⟩ := predAt_exists (by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simpa using hj⟩)
    exact Or.inr ⟨c, hc, predO_of hc⟩

end Bits

/-- The `m` low bits of a cell: the position of an input bit. -/
def lowOf (m : ℕ) {r : ℕ} (i : Fin r → Bool) : Fin m → Bool :=
  fun j => if h : j.1 < r then i ⟨j.1, h⟩ else false

/-- The kind of the cell `i` of the first row for the input `w` of length `2^m`: an input cell
if `i < 2^m`, the delimiter if `i = 2^m`, a blank cell otherwise. -/
noncomputable def cellCls (m : ℕ) {r : ℕ} (w : (Fin m → Bool) → Bool) (i : Fin r → Bool) : Cls :=
  if ∀ j : Fin r, m ≤ j.1 → i j = false then .inp (decide (∀ j, i j = false)) (w (lowOf m i))
  else if ∀ j : Fin r, i j = decide (j.1 = m) then .delim else .blank

/-- **Accepting tableaux.** `M` has an accepting tableau with `2^r` times and `2^r` cells on
the input `w` of length `2^m`. -/
def Accepts (M : WSys) (r m : ℕ) (w : (Fin m → Bool) → Bool) : Prop :=
  ∃ lab : (Fin r → Bool) → (Fin r → Bool) → M.Lab,
    (∀ i, M.init (cellCls m w i) (lab (fun _ => false) i)) ∧
    (∀ t t', succO t = some t' → ∀ i,
      M.win ((predO i).map (lab t)) (lab t i) ((succO i).map (lab t)) (lab t' i)) ∧
    M.acc (lab (fun _ => true) (fun _ => false))

/-! ### The vocabulary and the variables -/

/-- The relation symbols: the common `G`, `I` and the private labels of the two systems. -/
inductive TSym (L0 L1 : Type)
  | G
  | I
  | T0 (a : L0)
  | T1 (a : L1)

/-- The vocabulary of the encoding: every symbol has arity `4r + 2`. -/
abbrev TV (M0 M1 : WSys) (r : ℕ) : Vocab := ⟨TSym M0.Lab M1.Lab, fun _ => 4 * r + 2⟩

/-- Formulas of the encoding. -/
abbrev TF (M0 M1 : WSys) (r : ℕ) := Fml (TV M0 M1 r) ℕ

/-- The variable `x_b`. -/
def xv (b : ℕ) : ℕ := 2 + b

/-- The variable `y_b`. -/
def yv (r b : ℕ) : ℕ := 2 + 2 * r + b

/-- Exchange `x_b` and `y_b` for the bits `b < 2r` with `D b`. -/
def swapD (r : ℕ) (D : ℕ → Bool) (v : ℕ) : ℕ :=
  if 2 ≤ v ∧ v < 2 + 2 * r then (if D (v - 2) = true then v + 2 * r else v)
  else if 2 + 2 * r ≤ v ∧ v < 2 + 4 * r then (if D (v - 2 - 2 * r) = true then v - 2 * r else v)
  else v

theorem swapD_x (r : ℕ) (D : ℕ → Bool) {b : ℕ} (hb : b < 2 * r) :
    swapD r D (2 + b) = if D b = true then 2 + 2 * r + b else 2 + b := by
  have h1 : (2 ≤ 2 + b ∧ 2 + b < 2 + 2 * r) = True := eq_true ⟨by omega, by omega⟩
  simp only [swapD, h1, ↓reduceIte, Nat.add_sub_cancel_left]
  split_ifs <;> omega

theorem swapD_y (r : ℕ) (D : ℕ → Bool) {b : ℕ} (hb : b < 2 * r) :
    swapD r D (2 + 2 * r + b) = if D b = true then 2 + b else 2 + 2 * r + b := by
  have h1 : (2 ≤ 2 + 2 * r + b ∧ 2 + 2 * r + b < 2 + 2 * r) = False := eq_false (by omega)
  have h2 : (2 + 2 * r ≤ 2 + 2 * r + b ∧ 2 + 2 * r + b < 2 + 4 * r) = True :=
    eq_true ⟨by omega, by omega⟩
  have e : 2 + 2 * r + b - 2 - 2 * r = b := by omega
  simp only [swapD, h1, h2, ↓reduceIte, e]
  split_ifs <;> omega

theorem swapD_small (r : ℕ) (D : ℕ → Bool) {v : ℕ} (hv : v < 2) : swapD r D v = v := by
  have h1 : (2 ≤ v ∧ v < 2 + 2 * r) = False := eq_false (by omega)
  have h2 : (2 + 2 * r ≤ v ∧ v < 2 + 4 * r) = False := eq_false (by omega)
  simp only [swapD, h1, h2, ↓reduceIte]

/-- The variables below `4r + 2` are `z`, `o`, the `x_b` and the `y_b`. -/
theorem var_cases {r v : ℕ} (hv : v < 4 * r + 2) :
    v < 2 ∨ ∃ b < 2 * r, v = 2 + b ∨ v = 2 + 2 * r + b := by
  by_cases h2 : v < 2
  · exact Or.inl h2
  · by_cases hx : v < 2 + 2 * r
    · exact Or.inr ⟨v - 2, by omega, Or.inl (by omega)⟩
    · exact Or.inr ⟨v - 2 - 2 * r, by omega, Or.inr (by omega)⟩

theorem swapD_lt (r : ℕ) (D : ℕ → Bool) {v : ℕ} (hv : v < 4 * r + 2) :
    swapD r D v < 4 * r + 2 := by
  rcases var_cases hv with h | ⟨b, hb, rfl | rfl⟩
  · rw [swapD_small r D h]
    exact hv
  · rw [swapD_x r D hb]
    split_ifs <;> omega
  · rw [swapD_y r D hb]
    split_ifs <;> omega

theorem swapD_swapD (r : ℕ) (D : ℕ → Bool) {v : ℕ} (hv : v < 4 * r + 2) :
    swapD r D (swapD r D v) = v := by
  rcases var_cases hv with h | ⟨b, hb, rfl | rfl⟩
  · rw [swapD_small r D h, swapD_small r D h]
  · rw [swapD_x r D hb]
    cases h : D b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [swapD_x r D hb, h]
      simp
    · simp only [↓reduceIte]
      rw [swapD_y r D hb, h]
      simp
  · rw [swapD_y r D hb]
    cases h : D b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [swapD_y r D hb, h]
      simp
    · simp only [↓reduceIte]
      rw [swapD_x r D hb, h]
      simp

/-! ### The formulas -/

section Formulas

variable {M0 M1 : WSys} {r : ℕ}

/-- No exchange. -/
def noFlip : ℕ → Bool := fun _ => false

/-- Exchange the pair of bit `b` (the swap `s_b` of 005). -/
def flipBit (b : ℕ) : ℕ → Bool := fun b' => decide (b' = b)

/-- Exchange the pairs of the time bits `0, …, c`. -/
def flipT (c : ℕ) : ℕ → Bool := fun b => decide (b ≤ c)

/-- Exchange the pairs of the cell bits `0, …, c`. -/
def flipC (r c : ℕ) : ℕ → Bool := fun b => decide (r ≤ b ∧ b ≤ r + c)

/-- The atom `R(κ v̄)`, where `κ` exchanges the pairs of the bits `b` with `D b`. -/
def atomD (R : TSym M0.Lab M1.Lab) (D : ℕ → Bool) : TF M0 M1 r :=
  rel R fun p => swapD r D p.1

/-- The guard `G(v̄)`. -/
def gAt : TF M0 M1 r := atomD .G noFlip

/-- The input atom `I(v̄)`. -/
def iAt : TF M0 M1 r := atomD .I noFlip

/-- Conjunction of a list. -/
def cj (l : List (TF M0 M1 r)) : TF M0 M1 r := conjL 0 l

/-- Disjunction of a list. -/
def dj (l : List (TF M0 M1 r)) : TF M0 M1 r := disjL 0 l

/-- Bit `b` has the value `v`: `x_b = o` for `1`, `x_b = z` for `0`. -/
def bitF (b : ℕ) (v : Bool) : TF M0 M1 r := eq (xv b) (if v then 1 else 0)

/-- The pair of bit `b` is `(z, o)` or `(o, z)`. -/
def bitPair (b : ℕ) : TF M0 M1 r :=
  disj (conj (eq (xv b) 0) (eq (yv r b) 1)) (conj (eq (xv b) 1) (eq (yv r b) 0))

/-- `Addr(v̄)`. -/
def addrF : TF M0 M1 r :=
  conj (neg (eq 0 1)) (cj ((List.range (2 * r)).map bitPair))

/-- `∀v̄ (G(v̄) → (Addr(v̄) → κ))`. -/
def univF (κ : TF M0 M1 r) : TF M0 M1 r :=
  gall (Finset.range (4 * r + 2)) gAt (imp addrF κ)

/-- Equation `int:eq:closure`. -/
def closF : TF M0 M1 r :=
  univF (cj ((List.range (2 * r)).map fun b => atomD .G (flipBit b)))

/-- All time bits have the value `v`. -/
def allT (v : Bool) : TF M0 M1 r := cj ((List.range r).map fun j => bitF j v)

/-- All cell bits have the value `v`. -/
def allC (v : Bool) : TF M0 M1 r := cj ((List.range r).map fun j => bitF (r + j) v)

/-- The time successor flips the time bits `0, …, c`. -/
def caseT (c : ℕ) : TF M0 M1 r :=
  cj ((List.range c).map (fun j => bitF j true) ++ [bitF c false])

/-- The cell successor flips the cell bits `0, …, c`. -/
def caseS (c : ℕ) : TF M0 M1 r :=
  cj ((List.range c).map (fun j => bitF (r + j) true) ++ [bitF (r + c) false])

/-- The cell predecessor flips the cell bits `0, …, c`. -/
def caseP (c : ℕ) : TF M0 M1 r :=
  cj ((List.range c).map (fun j => bitF (r + j) false) ++ [bitF (r + c) true])

/-- The cell is below `2^m`. -/
def lowC (m : ℕ) : TF M0 M1 r :=
  cj (((List.range r).filter fun j => m ≤ j).map fun j => bitF (r + j) false)

/-- The cell is `2^m`. -/
def delimC (m : ℕ) : TF M0 M1 r :=
  cj ((List.range r).map fun j => bitF (r + j) (decide (j = m)))

/-- The cell has the kind `c` (for an input cell, `I(v̄)` gives the bit). -/
def clsF (m : ℕ) : Cls → TF M0 M1 r
  | .inp f v => cj [lowC m, if f then allC false else neg (allC false), if v then iAt else neg iAt]
  | .delim => conj (neg (lowC m)) (delimC m)
  | .blank => conj (neg (lowC m)) (neg (delimC m))

/-- Some label satisfying `P` holds at the address with the pairs of `D` exchanged. -/
noncomputable def labsF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (P : M.Lab → Prop)
    (D : ℕ → Bool) : TF M0 M1 r :=
  dj ((Finset.univ.filter P).toList.map fun a => atomD (T a) D)

/-- Constraint (a): exactly one label holds. -/
noncomputable def oneF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) : TF M0 M1 r :=
  conj (labsF M T (fun _ => True) noFlip)
    (cj (((Finset.univ : Finset (M.Lab × M.Lab)).filter fun x => x.1 ≠ x.2).toList.map
      fun x => neg (conj (atomD (T x.1) noFlip) (atomD (T x.2) noFlip))))

/-- Constraint (b): the first row. -/
noncomputable def initF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (m : ℕ) : TF M0 M1 r :=
  cj (allCls.map fun c => imp (conj (allT false) (clsF m c)) (labsF M T (M.init c) noFlip))

/-- The label of a neighbour cell: nothing for a missing neighbour (`none`), the atom with the
pairs of the cell bits `0, …, c` exchanged otherwise. -/
def nbF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) : Option ℕ → Option M.Lab → TF M0 M1 r
  | none, none => eq 0 0
  | some c, some a => atomD (T a) (flipC r c)
  | _, _ => neg (eq 0 0)

/-- The case of the cell predecessor: zero (`none`) or the flip of the bits `0, …, c`. -/
def casePO : Option ℕ → TF M0 M1 r
  | none => allC false
  | some c => caseP c

/-- The case of the cell successor: the maximum (`none`) or the flip of the bits `0, …, c`. -/
def caseSO : Option ℕ → TF M0 M1 r
  | none => allC true
  | some c => caseS c

/-- The allowed windows. -/
noncomputable def winList (M : WSys) : List (Option M.Lab × M.Lab × Option M.Lab × M.Lab) :=
  (Finset.univ.filter fun x : Option M.Lab × M.Lab × Option M.Lab × M.Lab =>
    M.win x.1 x.2.1 x.2.2.1 x.2.2.2).toList

/-- Constraint (c) in the time case `c` and the cell cases `P`, `S`. -/
noncomputable def winF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (c : ℕ) (P S : Option ℕ) :
    TF M0 M1 r :=
  imp (cj [caseT c, casePO P, caseSO S])
    (dj ((winList M).map fun x => cj [nbF M T P x.1, atomD (T x.2.1) noFlip,
      nbF M T S x.2.2.1, atomD (T x.2.2.2) (flipT c)]))

/-- The cases of a cell neighbour. -/
def optCases (r : ℕ) : List (Option ℕ) := none :: (List.range r).map some

/-- Constraint (c): all cases. -/
noncomputable def stepF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) : TF M0 M1 r :=
  cj ((List.range r).flatMap fun c =>
    (optCases r).flatMap fun P => (optCases r).map fun S => winF M T c P S)

/-- Constraint (d): an accepting label at the last time and cell zero. -/
noncomputable def accF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) : TF M0 M1 r :=
  imp (conj (allT true) (allC false)) (labsF M T M.acc noFlip)

/-- The closure and the constraints (a)–(d) for the system `M` with label symbols `T`. -/
noncomputable def sysF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (m : ℕ) : TF M0 M1 r :=
  conj closF (conj (univF (oneF M T)) (conj (univF (initF M T m))
    (conj (univF (stepF M T)) (univF (accF M T)))))

/-- The existence of an active pair: `∃v̄ (G(v̄) ∧ Addr(v̄))`. -/
def activeF : TF M0 M1 r := ex (Finset.range (4 * r + 2)) (conj gAt addrF)

end Formulas

/-- **`α_m`** of Lemma `int:lem:tableau` for the first system. -/
noncomputable def alphaT (M0 M1 : WSys) (r m : ℕ) : TF M0 M1 r := sysF M0 TSym.T0 m

/-- **`β_m`** of Lemma `int:lem:tableau` for the second system. -/
noncomputable def betaT (M0 M1 : WSys) (r m : ℕ) : TF M0 M1 r :=
  conj (sysF M1 TSym.T1 m) activeF

/-! ### Membership in `UGF₁` -/

section Syntax

variable {M0 M1 : WSys} {r : ℕ}

theorem freeVars_atomD (R : TSym M0.Lab M1.Lab) (D : ℕ → Bool) :
    (atomD R D : TF M0 M1 r).freeVars = Finset.range (4 * r + 2) := by
  ext v
  simp only [atomD, freeVars, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact swapD_lt r D p.2
  · intro hv
    exact ⟨⟨swapD r D v, swapD_lt r D hv⟩, swapD_swapD r D hv⟩

/-- Boolean combinations of pieces over the variables of the guard. -/
abbrev BC (φ : TF M0 M1 r) : Prop := BoolComb (Piece (Finset.range (4 * r + 2))) φ

theorem bc_atomD (R : TSym M0.Lab M1.Lab) (D : ℕ → Bool) : BC (atomD R D : TF M0 M1 r) :=
  .base ⟨isUGF1_atom trivial, (freeVars_atomD R D).le,
    Or.inr (Or.inr ⟨R, _, rfl, freeVars_atomD R D⟩)⟩

theorem bc_eq {u v : ℕ} (hu : u < 4 * r + 2) (hv : v < 4 * r + 2) :
    BC (eq u v : TF M0 M1 r) :=
  .base (piece_eq (Finset.mem_range.2 hu) (Finset.mem_range.2 hv))

theorem bc_cj {l : List (TF M0 M1 r)} (h : ∀ φ ∈ l, BC φ) : BC (cj l) :=
  boolComb_bigConj (bc_eq (by omega) (by omega)) l h

theorem bc_dj {l : List (TF M0 M1 r)} (h : ∀ φ ∈ l, BC φ) : BC (dj l) :=
  boolComb_bigDisj (.neg (bc_eq (by omega) (by omega))) l h

theorem bc_imp {φ ψ : TF M0 M1 r} (hφ : BC φ) (hψ : BC ψ) : BC (imp φ ψ) :=
  .neg (.conj hφ (.neg hψ))

theorem bc_bitF {b : ℕ} (hb : b < 2 * r) (v : Bool) : BC (bitF b v : TF M0 M1 r) := by
  unfold bitF xv
  exact bc_eq (by omega) (by split_ifs <;> omega)

theorem bc_addrF : BC (addrF : TF M0 M1 r) := by
  refine .conj (.neg (bc_eq (by omega) (by omega))) (bc_cj fun φ hφ => ?_)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hφ
  have hb' := List.mem_range.1 hb
  unfold bitPair xv yv
  exact boolComb_disj (.conj (bc_eq (by omega) (by omega)) (bc_eq (by omega) (by omega)))
    (.conj (bc_eq (by omega) (by omega)) (bc_eq (by omega) (by omega)))

theorem bc_bits {l : List ℕ} (hl : ∀ j ∈ l, j < 2 * r) (f : ℕ → Bool) :
    BC (cj (l.map fun j => bitF j (f j)) : TF M0 M1 r) :=
  bc_cj fun φ hφ => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
    exact bc_bitF (hl j hj) _

theorem bc_allT (v : Bool) : BC (allT v : TF M0 M1 r) :=
  bc_cj fun φ hφ => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
    exact bc_bitF (by have := List.mem_range.1 hj; omega) v

theorem bc_allC (v : Bool) : BC (allC v : TF M0 M1 r) :=
  bc_cj fun φ hφ => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
    exact bc_bitF (by have := List.mem_range.1 hj; omega) v

theorem bc_caseT {c : ℕ} (hc : c < r) : BC (caseT c : TF M0 M1 r) :=
  bc_cj fun φ hφ => by
    rcases List.mem_append.1 hφ with hφ | hφ
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
      exact bc_bitF (by have := List.mem_range.1 hj; omega) _
    · rw [List.mem_singleton.1 hφ]
      exact bc_bitF (by omega) _

theorem bc_caseS {c : ℕ} (hc : c < r) : BC (caseS c : TF M0 M1 r) :=
  bc_cj fun φ hφ => by
    rcases List.mem_append.1 hφ with hφ | hφ
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
      exact bc_bitF (by have := List.mem_range.1 hj; omega) _
    · rw [List.mem_singleton.1 hφ]
      exact bc_bitF (by omega) _

theorem bc_caseP {c : ℕ} (hc : c < r) : BC (caseP c : TF M0 M1 r) :=
  bc_cj fun φ hφ => by
    rcases List.mem_append.1 hφ with hφ | hφ
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
      exact bc_bitF (by have := List.mem_range.1 hj; omega) _
    · rw [List.mem_singleton.1 hφ]
      exact bc_bitF (by omega) _

theorem bc_lowC (m : ℕ) : BC (lowC m : TF M0 M1 r) :=
  bc_cj fun φ hφ => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
    exact bc_bitF (by have := List.mem_range.1 (List.mem_filter.1 hj).1; omega) _

theorem bc_delimC (m : ℕ) : BC (delimC m : TF M0 M1 r) :=
  bc_cj fun φ hφ => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
    exact bc_bitF (by have := List.mem_range.1 hj; omega) _

theorem bc_clsF (m : ℕ) (c : Cls) : BC (clsF m c : TF M0 M1 r) := by
  cases c with
  | inp f v =>
    refine bc_cj fun φ hφ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact bc_lowC m
    · split_ifs
      · exact bc_allC false
      · exact .neg (bc_allC false)
    · split_ifs
      · exact bc_atomD _ _
      · exact .neg (bc_atomD _ _)
  | delim => exact .conj (.neg (bc_lowC m)) (bc_delimC m)
  | blank => exact .conj (.neg (bc_lowC m)) (.neg (bc_delimC m))

theorem bc_labsF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (P : M.Lab → Prop)
    (D : ℕ → Bool) : BC (labsF M T P D : TF M0 M1 r) :=
  bc_dj fun φ hφ => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hφ
    exact bc_atomD _ _

theorem bc_oneF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) : BC (oneF M T : TF M0 M1 r) :=
  .conj (bc_labsF M T _ _) (bc_cj fun φ hφ => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hφ
    exact .neg (.conj (bc_atomD _ _) (bc_atomD _ _)))

theorem bc_initF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (m : ℕ) :
    BC (initF M T m : TF M0 M1 r) :=
  bc_cj fun φ hφ => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hφ
    exact bc_imp (.conj (bc_allT false) (bc_clsF m c)) (bc_labsF M T _ _)

theorem bc_nbF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (P : Option ℕ) (o : Option M.Lab) :
    BC (nbF M T P o : TF M0 M1 r) := by
  cases P with
  | none =>
    cases o with
    | none => exact bc_eq (by omega) (by omega)
    | some a => exact .neg (bc_eq (by omega) (by omega))
  | some c =>
    cases o with
    | none => exact .neg (bc_eq (by omega) (by omega))
    | some a => exact bc_atomD _ _

theorem mem_optCases {r : ℕ} {P : Option ℕ} (h : P ∈ optCases r) : ∀ c ∈ P, c < r := by
  intro c hc
  simp only [optCases, List.mem_cons, List.mem_map, List.mem_range] at h
  rcases h with rfl | ⟨c', hc', rfl⟩
  · simp at hc
  · simp only [Option.mem_def, Option.some.injEq] at hc
    omega

theorem bc_casePO {P : Option ℕ} (hP : ∀ c ∈ P, c < r) : BC (casePO P : TF M0 M1 r) := by
  cases P with
  | none => exact bc_allC false
  | some c => exact bc_caseP (hP c rfl)

theorem bc_caseSO {S : Option ℕ} (hS : ∀ c ∈ S, c < r) : BC (caseSO S : TF M0 M1 r) := by
  cases S with
  | none => exact bc_allC true
  | some c => exact bc_caseS (hS c rfl)

theorem bc_winF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) {c : ℕ} (hc : c < r)
    {P S : Option ℕ} (hP : ∀ c ∈ P, c < r) (hS : ∀ c ∈ S, c < r) :
    BC (winF M T c P S : TF M0 M1 r) := by
  refine bc_imp (bc_cj fun φ hφ => ?_) (bc_dj fun φ hφ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact bc_caseT hc
    · exact bc_casePO hP
    · exact bc_caseSO hS
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hφ
    refine bc_cj fun ψ hψ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · exact bc_nbF M T _ _
    · exact bc_atomD _ _
    · exact bc_nbF M T _ _
    · exact bc_atomD _ _

theorem bc_stepF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) : BC (stepF M T : TF M0 M1 r) :=
  bc_cj fun φ hφ => by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hφ
    obtain ⟨c, hc, P, hP, S, hS, rfl⟩ := hφ
    exact bc_winF M T hc (mem_optCases hP) (mem_optCases hS)

theorem bc_accF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) : BC (accF M T : TF M0 M1 r) :=
  bc_imp (.conj (bc_allT true) (bc_allC false)) (bc_labsF M T _ _)

/-- `∀v̄ (G(v̄) → (Addr(v̄) → κ))` is a `UGF₁` sentence. -/
theorem univF_ugf1 {κ : TF M0 M1 r} (hκ : BC κ) :
    (univF κ).IsUGF1 ∧ (univF κ).IsSentence := by
  have hfvg : (gAt : TF M0 M1 r).freeVars = Finset.range (4 * r + 2) := freeVars_atomD _ _
  have hb : BoolComb (Piece (gAt : TF M0 M1 r).freeVars) (neg (imp addrF κ)) := by
    rw [hfvg]
    exact .neg (bc_imp bc_addrF hκ)
  have hfv : (ex (Finset.range (4 * r + 2)) (conj gAt (neg (imp addrF κ))) :
      TF M0 M1 r).freeVars = ∅ := by
    simp only [freeVars]
    apply Finset.sdiff_eq_empty_iff_subset.2
    rw [← hfvg]
    exact Finset.union_subset le_rfl hb.freeVars_subset
  have hblk := isUGF1_block (α := gAt) (body := neg (imp addrF κ))
    (ys := Finset.range (4 * r + 2)) trivial hb (by rw [hfvg]) (by rw [hfv]; simp)
  exact ⟨hblk.neg hfv, hfv⟩

theorem ugf1_conj {φ ψ : TF M0 M1 r} (hφ : φ.IsUGF1 ∧ φ.IsSentence)
    (hψ : ψ.IsUGF1 ∧ ψ.IsSentence) : (conj φ ψ).IsUGF1 ∧ (conj φ ψ).IsSentence := by
  have hb : BoolComb (Piece (∅ : Finset ℕ)) (conj φ ψ) :=
    .conj (.base (piece_of_sentence hφ.1 hφ.2)) (.base (piece_of_sentence hψ.1 hψ.2))
  exact ⟨isUGF1_of_boolComb hb, Finset.subset_empty.1 hb.freeVars_subset⟩

theorem closF_ugf1 : (closF : TF M0 M1 r).IsUGF1 ∧ (closF : TF M0 M1 r).IsSentence :=
  univF_ugf1 (bc_cj fun φ hφ => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
    exact bc_atomD _ _)

theorem sysF_ugf1 (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (m : ℕ) :
    (sysF M T m : TF M0 M1 r).IsUGF1 ∧ (sysF M T m : TF M0 M1 r).IsSentence :=
  ugf1_conj closF_ugf1 (ugf1_conj (univF_ugf1 (bc_oneF M T)) (ugf1_conj
    (univF_ugf1 (bc_initF M T m)) (ugf1_conj (univF_ugf1 (bc_stepF M T))
      (univF_ugf1 (bc_accF M T)))))

theorem activeF_ugf1 : (activeF : TF M0 M1 r).IsUGF1 ∧ (activeF : TF M0 M1 r).IsSentence := by
  have hfvg : (gAt : TF M0 M1 r).freeVars = Finset.range (4 * r + 2) := freeVars_atomD _ _
  have hb : BoolComb (Piece (gAt : TF M0 M1 r).freeVars) (addrF : TF M0 M1 r) := by
    rw [hfvg]
    exact bc_addrF
  have hfv : (activeF : TF M0 M1 r).freeVars = ∅ := by
    simp only [activeF, freeVars]
    apply Finset.sdiff_eq_empty_iff_subset.2
    rw [← hfvg]
    exact Finset.union_subset le_rfl hb.freeVars_subset
  refine ⟨isUGF1_block (α := gAt) (body := addrF) (ys := Finset.range (4 * r + 2)) trivial hb
    (by rw [hfvg]) (by rw [show (ex _ _ : TF M0 M1 r) = activeF from rfl, hfv]; simp), hfv⟩

/-- `α_m` is a `UGF₁` sentence. -/
theorem alphaT_ugf1 (M0 M1 : WSys) (r m : ℕ) :
    (alphaT M0 M1 r m).IsUGF1 ∧ (alphaT M0 M1 r m).IsSentence :=
  sysF_ugf1 M0 TSym.T0 m

/-- `β_m` is a `UGF₁` sentence. -/
theorem betaT_ugf1 (M0 M1 : WSys) (r m : ℕ) :
    (betaT M0 M1 r m).IsUGF1 ∧ (betaT M0 M1 r m).IsSentence :=
  ugf1_conj (sysF_ugf1 M1 TSym.T1 m) activeF_ugf1

end Syntax

end UGF1

end OpenProblems
