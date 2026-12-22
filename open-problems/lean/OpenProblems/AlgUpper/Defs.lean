import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Lattice
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# 001, upper bound: normal systems, complete atomic 2-types and certificates

Problem 001 (*Satisfiability of the ordered algebraic fragment*), Sections "Normalization and
sections" and "The upper bound" (Subsection `alg:quant:cert`).

* **Normal systems** (Definition "Normal systems"). A system has relation symbols `0, 1, 2, …` with
  arities `ar`, a list of equations of the forms `P = Q`, `P = ¬Q`, `P = Q ∩ R`, `P = sQ`, `P = EQ`
  and `P = ∃Q`, and prescribed nullary truth values. A structure interprets every symbol by a
  relation on lists (`ℕ → List A → Prop`); an equation constrains the tuples of the arity of its
  symbols. Unary cardinality conditions are external specifications (`ExtHolds`): the number of
  elements of each *cell*, that is, of each complete Boolean combination of the unary symbols.
* **Sections.** An equation lives at the arity of its left side (of `Q` for `P = ∃Q`). The equations
  at arity at most two form the base `T_{≤2}`; the others are the higher-arity equations. `sec S` is
  the system `T'` of the manuscript: the higher-arity equations with every arity lowered by one.
  The binary symbols of `S` that occur in a higher-arity equation are the unary symbols of `sec S`
  (the boundary symbols).
* **Profiles** (Definition "Profiles"). `Ty S` is the finite set of complete atomic 2-types over the
  unary and binary symbols of `S`: the equality bit, the two complete unary types (`UT S`, unary
  atoms and diagonal binary atoms) and the atoms `R(v₁, v₂)`, `R(v₂, v₁)`. The profile of `a` counts,
  for every 2-type, the elements `b` with that type at `(a, b)`, in `ℕ∞` (`Set.encard`).
* **Certificates** (Subsection `alg:quant:cert`). A node gives a finite core `H` with its full
  diagram, tail classes (unary type, profile support and mask of fixed coordinates) and tail
  records, each an individual vertex or a pattern of infinite multiplicity, with its edges to the
  core and its slot counts in the fixed coordinates; a finite partial edge diagram on the individual
  tail vertices; a designated destination class for every unbounded type; and a default type for
  every pair of tail classes. `Node.OK` is the list of local checks. A certificate (`Cert k S`, for
  systems of maximum arity at most `k + 2`) attaches to every core vertex and every tail record a
  certificate for `sec S` whose external counts are the boundary marginals `(alg:quant:marg)` of the
  computed profile. `Cert.size` charges every table entry one symbol and writes slot counts in unary.
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

/-! ## Normal systems -/

/-- The equations of normal systems: `P = Q`, `P = ¬Q`, `P = Q ∩ R`, `P = sQ`, `P = EQ`, `P = ∃Q`. -/
inductive Eqn : Type
  | copy (p q : ℕ)
  | neg (p q : ℕ)
  | inter (p q r : ℕ)
  | swap (p q : ℕ)
  | eq (p q : ℕ)
  | proj (p q : ℕ)
  deriving DecidableEq

namespace Eqn

/-- The symbols of an equation. -/
def preds : Eqn → List ℕ
  | copy p q => [p, q]
  | neg p q => [p, q]
  | inter p q r => [p, q, r]
  | swap p q => [p, q]
  | eq p q => [p, q]
  | proj p q => [p, q]

/-- The arity at which an equation lives: that of `Q` for `P = ∃Q`, that of `P` otherwise. -/
def height (ar : ℕ → ℕ) : Eqn → ℕ
  | copy p _ => ar p
  | neg p _ => ar p
  | inter p _ _ => ar p
  | swap p _ => ar p
  | eq p _ => ar p
  | proj _ q => ar q

/-- The symbols have the arities the equation requires; `s` and `E` are nondegenerate. -/
def WF (ar : ℕ → ℕ) : Eqn → Prop
  | copy p q => ar p = ar q
  | neg p q => ar p = ar q
  | inter p q r => ar p = ar q ∧ ar p = ar r
  | swap p q => ar p = ar q ∧ 2 ≤ ar p
  | eq p q => ar p = ar q ∧ 2 ≤ ar p
  | proj p q => ar q = ar p + 1

/-- The equation holds in the structure `M` (on tuples of the arity of its symbols). -/
def Holds {A : Type*} (ar : ℕ → ℕ) (M : ℕ → List A → Prop) : Eqn → Prop
  | copy p q => ∀ l : List A, l.length = ar p → (M p l ↔ M q l)
  | neg p q => ∀ l : List A, l.length = ar p → (M p l ↔ ¬ M q l)
  | inter p q r => ∀ l : List A, l.length = ar p → (M p l ↔ M q l ∧ M r l)
  | swap p q => ∀ (l : List A) (a b : A), l.length + 2 = ar p →
      (M p (l ++ [a, b]) ↔ M q (l ++ [b, a]))
  | eq p q => ∀ (l : List A) (a b : A), l.length + 2 = ar p →
      (M p (l ++ [a, b]) ↔ M q (l ++ [a, b]) ∧ a = b)
  | proj p q => ∀ l : List A, l.length = ar p → (M p l ↔ ∃ a, M q (l ++ [a]))

end Eqn

/-- A normal system: arities, equations and prescribed nullary truth values. -/
structure Sys where
  ar : ℕ → ℕ
  eqs : List Eqn
  nul : List (ℕ × Bool)

namespace Sys

/-- Equations are well-typed and prescribed symbols are nullary. -/
def WF (S : Sys) : Prop := (∀ e ∈ S.eqs, e.WF S.ar) ∧ ∀ pb ∈ S.nul, S.ar pb.1 = 0

/-- `M` is a model of the equations and nullary prescriptions of `S`. -/
def Holds {A : Type*} (S : Sys) (M : ℕ → List A → Prop) : Prop :=
  (∀ e ∈ S.eqs, e.Holds S.ar M) ∧ ∀ pb ∈ S.nul, (M pb.1 [] ↔ pb.2 = true)

/-- The symbols occurring in `S`. -/
def preds (S : Sys) : Finset ℕ := (S.eqs.flatMap Eqn.preds ++ S.nul.map Prod.fst).toFinset

/-- The largest arity at which an equation lives. -/
def maxAr (S : Sys) : ℕ := (S.eqs.map (Eqn.height S.ar)).foldr max 0

/-- The higher-arity equations. -/
def higher (S : Sys) : List Eqn := S.eqs.filter (fun e => 3 ≤ e.height S.ar)

/-- The base equations, of arity at most two. -/
def lower (S : Sys) : List Eqn := S.eqs.filter (fun e => e.height S.ar ≤ 2)

/-- The section system `T'`: the higher-arity equations with all arities lowered by one. -/
def sec (S : Sys) : Sys := ⟨fun p => S.ar p - 1, S.higher, []⟩

/-- The unary symbols occurring in an equation. -/
def U1 (S : Sys) : Finset ℕ := (S.eqs.flatMap Eqn.preds).toFinset.filter (fun p => S.ar p = 1)

/-- The binary symbols occurring in an equation. -/
def B2 (S : Sys) : Finset ℕ := (S.eqs.flatMap Eqn.preds).toFinset.filter (fun p => S.ar p = 2)

/-- The nullary symbols. -/
def N0 (S : Sys) : Finset ℕ := S.preds.filter (fun p => S.ar p = 0)

end Sys

/-! ## Complete atomic 2-types -/

/-- A complete unary type: the unary atoms and the diagonal binary atoms. -/
@[ext]
structure UT (S : Sys) where
  un : S.U1 → Bool
  dg : S.B2 → Bool
  deriving DecidableEq

/-- A complete atomic 2-type: the equality bit, the complete unary types of `v₁` and `v₂`, and the
atoms `R(v₁, v₂)` and `R(v₂, v₁)`. -/
@[ext]
structure Ty (S : Sys) where
  dia : Bool
  s : UT S
  t : UT S
  f12 : S.B2 → Bool
  f21 : S.B2 → Bool
  deriving DecidableEq

variable {S : Sys}

/-- `UT S` as a product. -/
def UT.equiv (S : Sys) : UT S ≃ (S.U1 → Bool) × (S.B2 → Bool) where
  toFun υ := (υ.un, υ.dg)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (S : Sys) : Fintype (UT S) := Fintype.ofEquiv _ (UT.equiv S).symm

/-- `Ty S` as a product. -/
def Ty.equiv (S : Sys) : Ty S ≃ Bool × UT S × UT S × (S.B2 → Bool) × (S.B2 → Bool) where
  toFun τ := (τ.dia, τ.s, τ.t, τ.f12, τ.f21)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (S : Sys) : Fintype (Ty S) := Fintype.ofEquiv _ (Ty.equiv S).symm

namespace UT

/-- The unary atom `p(v)`. -/
def u (υ : UT S) (p : ℕ) : Bool := if h : p ∈ S.U1 then υ.un ⟨p, h⟩ else false

/-- The diagonal atom `p(v, v)`. -/
def d (υ : UT S) (p : ℕ) : Bool := if h : p ∈ S.B2 then υ.dg ⟨p, h⟩ else false

end UT

namespace Ty

/-- The reverse type `τ̄`. -/
def rev (τ : Ty S) : Ty S := ⟨τ.dia, τ.t, τ.s, τ.f21, τ.f12⟩

/-- The diagonal type determined by a complete unary type. -/
def diag (υ : UT S) : Ty S := ⟨true, υ, υ, υ.dg, υ.dg⟩

/-- The atom `p(v₁, v₂)`. -/
def r12 (τ : Ty S) (p : ℕ) : Bool := if h : p ∈ S.B2 then τ.f12 ⟨p, h⟩ else false

/-- The atom `p(v₂, v₁)`. -/
def r21 (τ : Ty S) (p : ℕ) : Bool := if h : p ∈ S.B2 then τ.f21 ⟨p, h⟩ else false

end Ty

section Structures

variable {A : Type*}

/-- The complete unary type of `a`. -/
def utOf (S : Sys) (M : ℕ → List A → Prop) (a : A) : UT S :=
  ⟨fun p => decide (M p.1 [a]), fun p => decide (M p.1 [a, a])⟩

/-- The complete atomic 2-type of `(a, b)`. -/
def tpOf (S : Sys) (M : ℕ → List A → Prop) (a b : A) : Ty S :=
  ⟨decide (a = b), utOf S M a, utOf S M b, fun p => decide (M p.1 [a, b]),
    fun p => decide (M p.1 [b, a])⟩

/-- The profile of `a`: for each 2-type `τ`, the number of `b` with `τ(a, b)`. -/
def prof (S : Sys) (M : ℕ → List A → Prop) (a : A) (τ : Ty S) : ℕ∞ :=
  {b | tpOf S M a b = τ}.encard

/-- The external cardinality conditions: the number of elements of each cell (complete Boolean
combination of the unary symbols) is prescribed. `none` prescribes nothing. -/
def ExtHolds (S : Sys) (M : ℕ → List A → Prop) (κ : Option ((S.U1 → Bool) → ℕ∞)) : Prop :=
  ∀ κ', κ = some κ' → ∀ σ : S.U1 → Bool, {a | (utOf S M a).un = σ}.encard = κ' σ

end Structures

/-- The boundary marginals `(alg:quant:marg)` of a profile `p`: the count prescribed for the cell
`σ'` of `sec S` is the sum of `p τ` over the 2-types `τ` with `τ ⊨ σ(v₁, v₂)`. -/
def childExt (S : Sys) (p : Ty S → ℕ∞) (σ : S.sec.U1 → Bool) : ℕ∞ :=
  ∑ τ ∈ Finset.univ.filter (fun τ : Ty S => ∀ R : S.sec.U1, τ.r12 R.1 = σ R), p τ

/-! ## Checks on 2-types -/

namespace Eqn

/-- A base equation of arity two, at the pair `(v₁, v₂)` of a 2-type. -/
def binOK (S : Sys) (τ : Ty S) : Eqn → Prop
  | copy p q => S.ar p = 2 → τ.r12 p = τ.r12 q
  | neg p q => S.ar p = 2 → τ.r12 p = !τ.r12 q
  | inter p q r => S.ar p = 2 → τ.r12 p = (τ.r12 q && τ.r12 r)
  | swap p q => S.ar p = 2 → τ.r12 p = τ.r21 q
  | eq p q => S.ar p = 2 → τ.r12 p = (τ.r12 q && τ.dia)
  | proj _ _ => True

/-- A base equation of arity one, on a complete unary type. -/
def unOK (S : Sys) (υ : UT S) : Eqn → Prop
  | copy p q => S.ar p = 1 → υ.u p = υ.u q
  | neg p q => S.ar p = 1 → υ.u p = !υ.u q
  | inter p q r => S.ar p = 1 → υ.u p = (υ.u q && υ.u r)
  | _ => True

/-- A projection `P = ∃Q` with binary `Q`, tested by the support `P` of a profile. -/
def projOK (S : Sys) (υ : UT S) (P : Ty S → Prop) : Eqn → Prop
  | proj p q => S.ar q = 2 → (υ.u p = true ↔ ∃ τ, P τ ∧ τ.r12 q = true)
  | _ => True

/-- The nullary equations, for the nullary values `ν` and the realized unary types `R`. -/
def nulOK (S : Sys) (ν : ℕ → Bool) (R : UT S → Prop) : Eqn → Prop
  | copy p q => S.ar p = 0 → ν p = ν q
  | neg p q => S.ar p = 0 → ν p = !ν q
  | inter p q r => S.ar p = 0 → ν p = (ν q && ν r)
  | proj p q => S.ar q = 1 → (ν p = true ↔ ∃ υ, R υ ∧ υ.u q = true)
  | _ => True

end Eqn

/-- The base equations at a vertex with unary type `υ` and profile support `P`. -/
def BaseOK (S : Sys) (υ : UT S) (P : Ty S → Prop) : Prop :=
  ∀ e ∈ S.eqs, e.unOK S υ ∧ e.projOK S υ P ∧ ∀ τ, P τ → e.binOK S τ

/-! ## Certificates -/

/-- One node of a certificate (Subsection `alg:quant:cert`). -/
structure Node (S : Sys) where
  /-- size of the core `H` -/
  nH : ℕ
  /-- number of tail classes -/
  nC : ℕ
  /-- number of tail records -/
  nR : ℕ
  /-- the nullary values -/
  nul : S.N0 → Bool
  /-- the full diagram of the core -/
  hd : Fin nH → Fin nH → Ty S
  /-- the unary type of a tail class -/
  cut : Fin nC → UT S
  /-- the profile support of a tail class -/
  csupp : Fin nC → Finset (Ty S)
  /-- the mask of fixed coordinates of a tail class -/
  cmask : Fin nC → Finset (Ty S)
  /-- the class of a record -/
  rcl : Fin nR → Fin nC
  /-- whether a record has infinite multiplicity -/
  rinf : Fin nR → Bool
  /-- the type of a record towards each core vertex -/
  rpat : Fin nR → Fin nH → Ty S
  /-- the slot counts of a record: fixed type, destination class -/
  rslot : Fin nR → Ty S → Fin nC → ℕ
  /-- the finite partial edge diagram on the individual tail vertices -/
  ediag : Fin nR → Fin nR → Option (Ty S)
  /-- the designated destination class of an unbounded type -/
  dest : Fin nC → Ty S → Fin nC
  /-- the default type of a pair of tail classes -/
  dflt : Fin nC → Fin nC → Ty S

namespace Node

variable (n : Node S)

/-- The unary type of a core vertex. -/
def hut (h : Fin n.nH) : UT S := (n.hd h h).s

/-- The multiplicity of a record. -/
def mult (ρ : Fin n.nR) : ℕ∞ := if n.rinf ρ then ⊤ else 1

/-- The total of the bank of class `q`, fixed type `τ` and destination `r` (with `0 · ∞ = 0`). -/
def total (q : Fin n.nC) (τ : Ty S) (r : Fin n.nC) : ℕ∞ :=
  ∑ ρ ∈ Finset.univ.filter (fun ρ => n.rcl ρ = q), n.mult ρ * (n.rslot ρ τ r : ℕ∞)

/-- `τ` is a compatible off-diagonal type from class `q` to class `r`. -/
def compat (q : Fin n.nC) (τ : Ty S) (r : Fin n.nC) : Prop :=
  τ.dia = false ∧ τ.s = n.cut q ∧ τ.t = n.cut r ∧ τ ∈ n.csupp q ∧ τ.rev ∈ n.csupp r

/-- The profile of a core vertex, from its diagram and the record multiplicities. -/
def profH (h : Fin n.nH) (τ : Ty S) : ℕ∞ :=
  ((Finset.univ.filter (fun h' => n.hd h h' = τ)).card : ℕ∞) +
    ∑ ρ, if (n.rpat ρ h).rev = τ then n.mult ρ else 0

/-- The profile of a tail record: diagonal contribution, contributions from `H` and slots in the
fixed coordinates, `∞` in the others. -/
def profR (ρ : Fin n.nR) (τ : Ty S) : ℕ∞ :=
  if τ ∈ n.cmask (n.rcl ρ) then
    (((if τ = Ty.diag (n.cut (n.rcl ρ)) then 1 else 0) +
      (Finset.univ.filter (fun h => n.rpat ρ h = τ)).card + ∑ r, n.rslot ρ τ r : ℕ) : ℕ∞)
  else ⊤

/-- The unary types realized by the node. -/
def realized (υ : UT S) : Prop := (∃ h, n.hut h = υ) ∨ ∃ ρ, n.cut (n.rcl ρ) = υ

/-- The number of elements whose unary type lies in `U`, from the core and the multiplicities. -/
def cnt (U : UT S → Prop) : ℕ∞ :=
  ((Finset.univ.filter (fun h => U (n.hut h))).card : ℕ∞) +
    ∑ ρ, if U (n.cut (n.rcl ρ)) then n.mult ρ else 0

/-- The nullary value of a symbol. -/
def nulv (p : ℕ) : Bool := if h : p ∈ S.N0 then n.nul ⟨p, h⟩ else false

/-- The external counts of the node agree with `κ`. -/
def ExtOK (κ : Option ((S.U1 → Bool) → ℕ∞)) : Prop :=
  ∀ κ', κ = some κ' → ∀ σ : S.U1 → Bool, n.cnt (fun υ => υ.un = σ) = κ' σ

/-- The local checks of Subsection `alg:quant:cert`. -/
structure OK : Prop where
  core_diag : ∀ h, n.hd h h = Ty.diag (n.hut h)
  core_off : ∀ h h', h ≠ h' → (n.hd h h').dia = false
  core_rev : ∀ h h', n.hd h' h = (n.hd h h').rev
  core_src : ∀ h h', (n.hd h h').s = n.hut h
  pat_off : ∀ ρ h, (n.rpat ρ h).dia = false
  pat_src : ∀ ρ h, (n.rpat ρ h).s = n.cut (n.rcl ρ)
  pat_tgt : ∀ ρ h, (n.rpat ρ h).t = n.hut h
  slot_ok : ∀ ρ τ r, 0 < n.rslot ρ τ r → τ ∈ n.cmask (n.rcl ρ) ∧ n.compat (n.rcl ρ) τ r
  cls_inf : ∀ q, ∃ ρ, n.rcl ρ = q ∧ n.rinf ρ = true
  cls_unb : ∀ q τ, τ ∉ n.cmask q → τ.dia = false ∧ τ.s = n.cut q ∧ τ ∈ n.csupp q
  rec_supp : ∀ ρ τ, n.profR ρ τ ≠ 0 ↔ τ ∈ n.csupp (n.rcl ρ)
  banks : ∀ q τ r, τ ∈ n.cmask q → τ.rev ∈ n.cmask r → n.total q τ r = n.total r τ.rev q
  ediag_ind : ∀ i j τ, n.ediag i j = some τ → n.rinf i = false ∧ n.rinf j = false ∧ i ≠ j
  ediag_rev : ∀ i j τ, n.ediag i j = some τ → n.ediag j i = some τ.rev
  ediag_compat : ∀ i j τ, n.ediag i j = some τ → n.compat (n.rcl i) τ (n.rcl j)
  ediag_bank : ∀ i j τ, n.ediag i j = some τ →
    (τ ∈ n.cmask (n.rcl i) ∧ n.total (n.rcl i) τ (n.rcl j) ≠ ⊤) ∨
      (τ.rev ∈ n.cmask (n.rcl j) ∧ n.total (n.rcl j) τ.rev (n.rcl i) ≠ ⊤)
  ediag_cons : ∀ i, n.rinf i = false → ∀ τ ∈ n.cmask (n.rcl i), ∀ r,
    (Finset.univ.filter (fun j => n.rcl j = r ∧ n.ediag i j = some τ)).card =
      if n.total (n.rcl i) τ r ≠ ⊤ then n.rslot i τ r else 0
  dest_ok : ∀ q τ, τ ∉ n.cmask q → n.compat q τ (n.dest q τ) ∧
    (τ.rev ∉ n.cmask (n.dest q τ) ∨ n.total (n.dest q τ) τ.rev q = ⊤)
  dflt_ok : ∀ q r, n.compat q (n.dflt q r) r ∧ n.dflt q r ∉ n.cmask q ∧
    (n.dflt q r).rev ∉ n.cmask r
  nonempty : 0 < n.nH ∨ 0 < n.nR
  base_core : ∀ h, BaseOK S (n.hut h) (fun τ => n.profH h τ ≠ 0)
  base_rec : ∀ ρ, BaseOK S (n.cut (n.rcl ρ)) (fun τ => n.profR ρ τ ≠ 0)
  base_nul : ∀ e ∈ S.eqs, e.nulOK S n.nulv n.realized
  base_pres : ∀ pb ∈ S.nul, n.nulv pb.1 = pb.2

/-- The size of a node: one symbol per table entry, slot counts in unary. -/
def size : ℕ :=
  (n.nH + n.nC + n.nR + Fintype.card (Ty S) + S.N0.card + 1) ^ 3 +
    ∑ ρ, ∑ τ, ∑ r, n.rslot ρ τ r

end Node

/-- Certificates for systems of maximum arity at most `k + 2`: a node, and for every core vertex and
every tail record a certificate for `sec S`. -/
def Cert : ℕ → Sys → Type
  | 0, S => Node S
  | k + 1, S => (n : Node S) × (Fin n.nH → Cert k S.sec) × (Fin n.nR → Cert k S.sec)

/-- The root node of a certificate. -/
def Cert.node : {k : ℕ} → {S : Sys} → Cert k S → Node S
  | 0, _, c => c
  | _ + 1, _, c => c.1

/-- The size of a certificate: the sum of the sizes of its nodes. -/
def Cert.size : (k : ℕ) → (S : Sys) → Cert k S → ℕ
  | 0, _, c => Node.size c
  | k + 1, _, c => Node.size c.1 + ∑ i, Cert.size k _ (c.2.1 i) + ∑ ρ, Cert.size k _ (c.2.2 ρ)

/-- Validity of a certificate, without the external counts of its root: every node passes the
local checks, the children carry the boundary marginals of the computed profiles as external
counts, and at the leaves there are no higher-arity equations. -/
def ValidCore : (k : ℕ) → (S : Sys) → Cert k S → Prop
  | 0, S, c => S.maxAr ≤ 2 ∧ Node.OK c
  | k + 1, S, c => Node.OK c.1 ∧
      (∀ i, ValidCore k S.sec (c.2.1 i) ∧
        (c.2.1 i).node.ExtOK (some (childExt S (c.1.profH i)))) ∧
      (∀ ρ, ValidCore k S.sec (c.2.2 ρ) ∧
        (c.2.2 ρ).node.ExtOK (some (childExt S (c.1.profR ρ))))

/-! ## The constants of Section `alg:sec:quant` -/

/-- `s₀ = 2^{4(d+1)²}`. -/
def s0 (d : ℕ) : ℕ := 2 ^ (4 * (d + 1) ^ 2)

/-- `L = s₀ + s₀² d`. -/
def LL (d : ℕ) : ℕ := s0 d + s0 d ^ 2 * d

/-- `D = 8^{L+1}`. -/
def DD (d : ℕ) : ℕ := 8 ^ (LL d + 1)

/-- `e₀ = 2`, `e_k = (100 D A_k)^{s₀+3}` with `A_k = (4 e_{k-1})^{d+1}` `(alg:quant:rec)`. -/
def ee (d : ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => (100 * DD d * (4 * ee d k) ^ (d + 1)) ^ (s0 d + 3)

/-- `A_{k+1} = (4 e_k)^{d+1}`. -/
def AA (d k : ℕ) : ℕ := (4 * ee d k) ^ (d + 1)

/-- `K_k(x) = x^{e_k}`; in particular `K₀(x) = x²`. -/
def KK (d k x : ℕ) : ℕ := x ^ ee d k

/-- The size bound for certificates of index `k` (level `k + 1`) with small-cardinality
parameter `x`. -/
def Sz (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => KK d 1 x
  | k + 1, x => KK d (k + 2) x * (1 + Sz d k (d * KK d (k + 2) x))

end AlgUpper

end OpenProblems
