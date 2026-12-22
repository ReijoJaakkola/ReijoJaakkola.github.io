import OpenProblems.AlgUpper.Defs
import OpenProblems.Alg.Basic
import OpenProblems.Ord.SmallModel

/-!
# 001, upper bound: normalization

Section "Normalization and sections" of problem 001.

* **Preprocessing arities** (paragraph "Preprocessing arities"). The distinct arities of the subterms
  of `T`, together with `0, 1, 2`, form the finite set `arSet T`. The arity `j` is replaced by
  `π(j)`, the number of elements of `arSet T` below `j` (its zero-based index when `j ∈ arSet T`).
  `compress T` is `T` over the vocabulary `cvoc T` with the same symbols and the arities
  `π(ar R)`. Its subterms have the arities `π(ar ψ)`, at most `T.size + 2`.
* **The normal system** (`normSys`). Every subterm occurrence `i` (in the preorder of
  `Ord.subterms`) gets the symbol `i`, of the arity of the subterm, with the equation that defines
  it from the symbols of its arguments; occurrences of the same relation symbol are identified by
  copy equations. `s`, `E` below arity two and `∃` on nullaries are copies. An ill-typed `∩` or `C`
  is prescribed false. `C(T, U)` with `T` of arity `k` becomes `T ∩ U_k` for the right-lift chain
  `U₁ = U`, `U_{j+1} = s U_j⁺`, `∃U_j⁺ = U_j = ∀U_j⁺`, whose symbols live in a block of the
  occurrence. The existential closure is a chain of projections down to a nullary symbol prescribed
  true.
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

open Dissertation GRA GRA.Term

variable {τ : Vocab}

/-! ## Preprocessing arities -/

/-- The arities of the subterms of `T`, together with `0, 1, 2`. -/
def arSet (T : Term τ) : Finset ℕ := ((Ord.subterms T).map arity).toFinset ∪ {0, 1, 2}

/-- `π(j)`: the number of elements of `arSet T` below `j`. -/
def cpi (T : Term τ) (j : ℕ) : ℕ := ((arSet T).filter (· < j)).card

/-- The vocabulary of `T` with the arities `π(ar R)`. -/
def cvoc (T : Term τ) : Vocab := ⟨τ.Sym, fun R => cpi T (τ.arity R)⟩

/-- A term over `τ`, read over `cvoc T₀`. -/
def recast (T₀ : Term τ) : Term τ → Term (cvoc T₀)
  | atom R => atom R
  | diag => diag
  | swap T => swap (recast T₀ T)
  | eq T => eq (recast T₀ T)
  | subst T => subst (recast T₀ T)
  | neg T => neg (recast T₀ T)
  | join S T => join (recast T₀ S) (recast T₀ T)
  | proj T => proj (recast T₀ T)
  | cyl T U => cyl (recast T₀ T) (recast T₀ U)
  | inter S T => inter (recast T₀ S) (recast T₀ T)
  | test T P => test (recast T₀ T) (recast T₀ P)

/-- `T` with its arities preprocessed. -/
def compress (T : Term τ) : Term (cvoc T) := recast T T

/-! ## The normal system of a term -/

/-- The base index of the block of the occurrence `i`. -/
def blk (n W i : ℕ) : ℕ := n + i * W

/-- `U_j` in the lift chain of the unary symbol `v` with block `b`. -/
def Lc (v b j : ℕ) : ℕ := if j ≤ 1 then v else b + 4 * (j - 2) + 3

/-- `U_j⁺`. -/
def Lp (b j : ℕ) : ℕ := b + 4 * (j - 1)

/-- `¬U_j⁺`. -/
def Ng (b j : ℕ) : ℕ := b + 4 * (j - 1) + 1

/-- `∃¬U_j⁺`. -/
def Ex (b j : ℕ) : ℕ := b + 4 * (j - 1) + 2

/-- The equations of the lift chain up to `U_k`: `U_j = ∃U_j⁺`, `U_j = ¬∃¬U_j⁺` and
`U_{j+1} = sU_j⁺` for `1 ≤ j < k`. -/
def liftEqs (v b k : ℕ) : List Eqn :=
  (List.range (k - 1)).flatMap fun j' =>
    [.proj (Lc v b (j' + 1)) (Lp b (j' + 1)), .neg (Ng b (j' + 1)) (Lp b (j' + 1)),
      .proj (Ex b (j' + 1)) (Ng b (j' + 1)), .neg (Lc v b (j' + 1)) (Ex b (j' + 1)),
      .swap (Lc v b (j' + 2)) (Lp b (j' + 1))]

/-- The equations and nullary prescriptions for the occurrence `i` of a subterm and the
occurrences below it. -/
def gen (n W : ℕ) : Term τ → ℕ → List Eqn × List (ℕ × Bool)
  | atom _, _ => ([], [])
  | diag, _ => ([], [])
  | swap T, i =>
      let r := gen n W T (i + 1)
      ((if 2 ≤ T.arity then Eqn.swap i (i + 1) else Eqn.copy i (i + 1)) :: r.1, r.2)
  | eq T, i =>
      let r := gen n W T (i + 1)
      ((if 2 ≤ T.arity then Eqn.eq i (i + 1) else Eqn.copy i (i + 1)) :: r.1, r.2)
  | subst T, i => gen n W T (i + 1)
  | neg T, i =>
      let r := gen n W T (i + 1)
      (Eqn.neg i (i + 1) :: r.1, r.2)
  | join S T, i =>
      let rS := gen n W S (i + 1)
      let rT := gen n W T (i + 1 + S.size)
      (rS.1 ++ rT.1, rS.2 ++ rT.2)
  | proj T, i =>
      let r := gen n W T (i + 1)
      ((if 1 ≤ T.arity then Eqn.proj i (i + 1) else Eqn.copy i (i + 1)) :: r.1, r.2)
  | cyl T U, i =>
      let rT := gen n W T (i + 1)
      let rU := gen n W U (i + 1 + T.size)
      if 1 ≤ T.arity ∧ U.arity = 1 then
        (Eqn.inter i (i + 1) (Lc (i + 1 + T.size) (blk n W i) T.arity) ::
          (liftEqs (i + 1 + T.size) (blk n W i) T.arity ++ rT.1 ++ rU.1), rT.2 ++ rU.2)
      else if T.arity = 1 ∧ 1 ≤ U.arity then
        (Eqn.inter i (i + 1 + T.size) (Lc (i + 1) (blk n W i) U.arity) ::
          (liftEqs (i + 1) (blk n W i) U.arity ++ rT.1 ++ rU.1), rT.2 ++ rU.2)
      else (rT.1 ++ rU.1, (i, false) :: (rT.2 ++ rU.2))
  | inter S T, i =>
      let rS := gen n W S (i + 1)
      let rT := gen n W T (i + 1 + S.size)
      if S.arity = T.arity then (Eqn.inter i (i + 1) (i + 1 + S.size) :: (rS.1 ++ rT.1), rS.2 ++ rT.2)
      else (rS.1 ++ rT.1, (i, false) :: (rS.2 ++ rT.2))
  | test T P, i =>
      let rT := gen n W T (i + 1)
      let rP := gen n W P (i + 1 + T.size)
      (rT.1 ++ rP.1, rT.2 ++ rP.2)

/-- The relation symbol of an atom. -/
def atomSym : Term τ → Option τ.Sym
  | atom R => some R
  | _ => none

/-- Copy equations between the occurrences of the same relation symbol. -/
def atomEqs (T : Term τ) : List Eqn :=
  (List.range T.size).flatMap fun i => (List.range T.size).filterMap fun j =>
    if i < j ∧ ((Ord.subterms T)[i]?.bind atomSym).isSome ∧
        (Ord.subterms T)[i]?.bind atomSym = (Ord.subterms T)[j]?.bind atomSym
    then some (Eqn.copy i j) else none

/-- The block width. -/
def bw (T : Term τ) : ℕ := 4 * (Ord.maxAr T + 1)

/-- The arity of an offset inside a block. -/
def blkAr (r : ℕ) : ℕ := if r % 4 = 2 then r / 4 + 1 else r / 4 + 2

/-- The symbols of the existential closure: `cl T j` has arity `j`, and `cl T (ar T)` is the
symbol of the whole term. -/
def cl (T : Term τ) (j : ℕ) : ℕ := if j = T.arity then 0 else T.size + T.size * bw T + j

/-- The arities of the normal system of `T`. -/
def nar (T : Term τ) (i : ℕ) : ℕ :=
  if i < T.size then ((Ord.subterms T)[i]?.map arity).getD 0
  else if i < T.size + T.size * bw T then blkAr ((i - T.size) % bw T)
  else if i < T.size + T.size * bw T + T.arity then i - (T.size + T.size * bw T)
  else 0

/-- The normal system of a term (without arity preprocessing). -/
def normSys (T : Term τ) : Sys where
  ar := nar T
  eqs := (gen T.size (bw T) T 0).1 ++ atomEqs T ++
    (List.range T.arity).map (fun j => Eqn.proj (cl T j) (cl T (j + 1)))
  nul := (cl T 0, true) :: (gen T.size (bw T) T 0).2

/-- The normal system of a term, after preprocessing arities. -/
def nsys (T : Term τ) : Sys := normSys (compress T)

end AlgUpper

end OpenProblems
