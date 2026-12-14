import CQC.TCS500.BitMachine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace TCS500.Full.D
noncomputable section
open scoped BigOperators
abbrev Lang := Bits → Prop

def isNP (L : Lang) := ∃ (v : Machine) (C k D d : Nat), ∀ x : Bits,
  L x ↔ ∃ w : Bits, w.length ≤ D*(x.length+1)^d ∧
    ∃ y, detRun v (seqCode (fun b => [b]) x ++ w) (C*(x.length+w.length+1)^k)=some (true,y)

def reduces (L yes no : Lang) := ∃ (m : Machine) (C d : Nat), ∀ x, ∃ y,
  detRun m x (C*(x.length+1)^d)=some (true,y) ∧ (L x → yes y) ∧ (¬L x → no y)

def hard (yes no : Lang) := ∀ L, isNP L → reduces L yes no

def promiseP (yes no : Lang) := ∃ L, inP L ∧ ∀ x, (yes x → L x) ∧ (no x → ¬L x)

abbrev Sig := List Nat
abbrev Tuple (σ : Sig) (i : Fin σ.length) (U : Type) := Fin (σ.get i) → U
abbrev Rel (σ : Sig) (U : Type) := (i : Fin σ.length) → Tuple σ i U → Prop

def preserves {σ U V} (A : Rel σ U) (B : Rel σ V) (h : U → V) := ∀ i t, A i t → B i (h ∘ t)

structure Instance (σ : Sig) where
  n : Nat
  rows : (i : Fin σ.length) → List (Tuple σ i (Fin n))

def Instance.interp {σ} (X : Instance σ) : Rel σ (Fin X.n) := fun i t => t ∈ X.rows i

def unary (n : Nat) := List.replicate n true ++ [false]

def Instance.bits {σ} (X : Instance σ) := unary X.n ++ (allFin (fun i => unary (X.rows i).length ++
  (X.rows i).flatMap (fun t => (allFin (fun j => binWidth (X.n.log2+1) (t j).val)).flatten))).flatten

def csp {σ U} (T : Rel σ U) : Lang := fun x => ∃ X : Instance σ, X.bits=x ∧ ∃ h, preserves X.interp T h

def pcspDichotomy : Prop := ∀ σ : Sig, (∀ r ∈ σ, 0 < r) → ∀ a b : Nat, 0 < a → 0 < b →
  ∀ (A : Rel σ (Fin a)) (B : Rel σ (Fin b)), (∃ h, preserves A B h) →
  let no := fun x => ∃ X : Instance σ, X.bits=x ∧ ¬∃ h, preserves X.interp B h
  promiseP (csp A) no ∨ hard (csp A) no

def pcspSearch : Prop := ∀ σ : Sig, (∀ r ∈ σ, 0 < r) → ∀ a b : Nat, 0<a → 0<b →
  ∀ (A : Rel σ (Fin a)) (B : Rel σ (Fin b)), (∃ h, preserves A B h) →
  promiseP (csp A) (fun x => ∃ X : Instance σ, X.bits=x ∧ ¬∃ h, preserves X.interp B h) →
  polySearch (csp A) (fun x y => ∀ X : Instance σ, X.bits=x → ∃ h, preserves X.interp B h ∧
    y=(allFin (fun i => binWidth (b.log2+1) (h i).val)).flatten)

def restrictedCsp : Prop := (∃ L, isNP L ∧ ¬inP L) → ∀ σ : Sig, (∀ r ∈ σ, 0<r) → ∀ a : Nat,
  ∀ (A : Rel σ (Fin a)) (U : Type) (B : Rel σ U), decidableTM (csp B) →
  let completion := fun S : Lang => decidableTM S ∧ ∀ x, csp B x → (S x ↔ csp A x)
  (∃ S, completion S ∧ inP S) ∨ ∀ S, completion S → hard S (fun x => ¬S x)

structure Atom (σ : Sig) (X : Type) where
  symbol : Fin σ.length
  arguments : Tuple σ symbol X

def holds {σ X V} (db : Rel σ V) (assign : X → V) (a : Atom σ X) := db a.symbol (assign ∘ a.arguments)

def indicatorValue (statement : Prop) : ℝ := by
  classical exact if statement then 1 else 0

def linearConstraints (classify : (σ : Sig) → (d : Nat) → Rel σ (Fin d) → ℝ) : Prop :=
  ∀ σ : Sig, (∀ r ∈ σ, 0<r) → ∀ d : Nat, 0<d → ∀ Γ : Rel σ (Fin d),
  let compressible := ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∀ φ : List (Atom σ (Fin n)), ∃ ψ : List (Atom σ (Fin n)),
    ψ.Sublist φ ∧ ψ.length ≤ C*n ∧ ∀ v : Fin n → Fin d, (∀ a ∈ φ, holds Γ v a) ↔ (∀ a ∈ ψ, holds Γ v a)
  |classify σ d Γ - indicatorValue compressible| ≤ 1/100

/-- A finite system written as a sum of monomials with coefficients. -/
def stableRounds : Prop := ∃ C : Nat, 1 ≤ C ∧ ∀ p n : Nat, 0<n → ∀ (S : Type) [CommSemiring S],
  (∀ s : S, ∑ j ∈ Finset.range (p+1), s^j = ∑ j ∈ Finset.range (p+2), s^j) →
  ∀ F : Fin n → List (S × (Fin n → Nat)),
  let step := fun (v : Fin n → S) (i : Fin n) => ((F i).map (fun t => t.1 * ∏ j, (v j)^(t.2 j))).sum
  ∃ t : Nat, t ≤ C*(p+1)*n ∧ step^[t+1] (fun _ => 0) = step^[t] (fun _ => 0)

/-- All permutations of 0, 1, 2 except the ordered tuple (0,1,2). -/
def bckRelation (t : Fin 3 → Fin 3) : Prop := Function.Bijective t ∧ t ≠ id

/-- Every conjunction of BCK constraints has an equivalent linear-size
subconjunction on the original variables. A clause is an ordered triple. -/
def linearBCK : Prop :=
  ∃ C : Nat, ∀ n ≥ 1, ∀ clauses : List (Fin 3 → Fin n),
    ∃ keep : List (Fin 3 → Fin n), keep.Sublist clauses ∧ keep.length ≤ C*n ∧
      ∀ a : Fin n → Fin 3, (∀ t ∈ clauses, bckRelation (a ∘ t)) ↔
        (∀ t ∈ keep, bckRelation (a ∘ t))
end
end TCS500.Full.D
