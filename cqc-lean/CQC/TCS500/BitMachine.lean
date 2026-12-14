import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Real.Basic

/-! A finite multitape bit transducer with one read-only input and semi-infinite tapes. Each transition reads one cell per tape,
consumes one independent coin (ignored in a deterministic program), writes and moves
at most one cell per tape, and may append one output bit. Programs may reject. -/
namespace TCS500.Full.D
abbrev Bits := List Bool

def binWidth (w n : Nat) : Bits := (List.range w).reverse.map n.testBit
def bin (n : Nat) : Bits := binWidth (n.log2+1) n
def code (n : Nat) : Bits := List.replicate ((n+1).log2+1) true ++ [false] ++ bin (n+1)
def signed (a : Int) : Bits := decide (a < 0) :: code a.natAbs
def seqCode {α : Type} (enc : α → Bits) (x : List α) := code x.length ++ x.flatMap enc
def ratCode (q : ℚ) : Bits := signed q.num ++ code q.den

def allFin {n : Nat} {α : Type} (f : Fin n → α) : List α := List.ofFn f

inductive Step (Q Γ I : Type) where
  | stop (accept : Bool)
  | move (next : Q) (write : I → Γ) (dir : I → Fin 3) (emit : Option Bool)

structure Machine where
  q : Nat
  g : Nat
  tapes : Nat
  transition : Fin (q+1) → (Fin (tapes+1) → Fin (g+3)) → Bool →
    Step (Fin (q+1)) (Fin (g+3)) (Fin (tapes+1))

structure Config (m : Machine) where
  state : Fin (m.q+1)
  head : Fin (m.tapes+1) → Int
  tape : Fin (m.tapes+1) → Int → Fin (m.g+3)
  outRev : Bits

def initial (m : Machine) (x : Bits) : Config m :=
  ⟨0, fun _ => 0, fun i p => if i = 0 ∧ 0 ≤ p then
    match x[p.toNat]? with | some true => 2 | some false => 1 | none => 0 else 0, []⟩

def run (m : Machine) : (t : Nat) → (Fin t → Bool) → Config m → Option (Bool × Bits)
  | 0, _, _ => none
  | t+1, r, c => match m.transition c.state (fun i => c.tape i (c.head i)) (r 0) with
    | .stop b => some (b,c.outRev.reverse)
    | .move q w d o => run m t (fun i => r i.succ) {
        state := q
        head := fun i => max 0 (c.head i + ((d i).val : Int) - 1)
        tape := fun i p => if i ≠ 0 ∧ p = c.head i then w i else c.tape i p
        outRev := match o with | none => c.outRev | some v => v :: c.outRev }

def detRun (m : Machine) (x : Bits) (t : Nat) := run m t (fun _ => false) (initial m x)
def decTime (L : Bits → Prop) (T : Nat → Nat) := ∃ m : Machine, ∀ x,
  ∃ b y, detRun m x (T x.length) = some (b,y) ∧ (b = true ↔ L x)
def inP (L : Bits → Prop) := ∃ C k : Nat, decTime L (fun n => C*(n+1)^k)
def decidableTM (L : Bits → Prop) := ∃ m : Machine, ∀ x, ∃ t b y,
  detRun m x t = some (b,y) ∧ (b = true ↔ L x)

def polySearch (valid : Bits → Prop) (out : Bits → Bits → Prop) :=
  ∃ (m : Machine) (C k : Nat), ∀ x, ∃ b y,
    detRun m x (C * (x.length+1)^k) = some (b,y) ∧ (valid x → b = true ∧ out x y)

noncomputable def countTrue {α : Type} [Fintype α] (p : α → Prop) : Nat := by
  classical exact (Finset.univ.filter p).card

def coinsOK (m : Machine) (x : Bits) (t : Nat) (ok : Bool × Bits → Prop) :=
  2 * (2^t) ≤ 3 * countTrue (fun r : Fin t → Bool => ∃ a, run m t r (initial m x) = some a ∧ ok a)

def randomPoly (input : Bits → Prop) (good : Bits → Bits → Prop) (rejectBad : Bool) :=
  ∃ (m : Machine) (C k : Nat), ∀ x,
    let t := C * (x.length+1)^k
    (∀ r, ∃ b y, run m t r (initial m x) = some (b,y) ∧ ((rejectBad = true ∧ ¬input x) → b = false)) ∧
    (input x → coinsOK m x t (fun a => a.1 = true ∧ good x a.2))

end TCS500.Full.D
