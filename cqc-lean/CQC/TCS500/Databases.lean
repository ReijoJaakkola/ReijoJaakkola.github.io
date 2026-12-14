import CQC.TCS500.Relational
import Mathlib.Data.Fintype.BigOperators

namespace TCS500.Full.D
noncomputable section
open scoped BigOperators

def atomBits {σ V} (encode : V → Bits) (a : Atom σ V) := code a.symbol.val ++ (allFin (fun i => encode (a.arguments i))).flatten

def used {σ n} (atoms : List (Atom σ (Fin n))) := ∀ i, ∃ a ∈ atoms, ∃ j, a.arguments j=i

structure BoolCQ (σ : Sig) where
  vars : Nat
  body : List (Atom σ (Fin vars))
  hasAtom : body ≠ []
  safe : used body

def BoolCQ.eval {σ V} (q : BoolCQ σ) (db : Rel σ V) := ∃ v : Fin q.vars → V, ∀ a ∈ q.body, holds db v a

abbrev Rows (σ : Sig) := (i : Fin σ.length) → List (Tuple σ i Bits)
def rowsBits {σ} (db : Rows σ) := (allFin (fun i => seqCode (fun t => (allFin (fun j => unary (t j).length ++ t j)).flatten) (db i))).flatten

structure ConstCQ (σ : Sig) where
  vars : Nat
  body : List (Atom σ (Fin vars ⊕ Bits))
  hasAtom : body ≠ []
  safe : ∀ i : Fin vars, ∃ a ∈ body, ∃ j, a.arguments j=Sum.inl i
def ConstCQ.eval {σ} (q : ConstCQ σ) (db : Rel σ Bits) := ∃ v : Fin q.vars → Bits,
  ∀ a ∈ q.body, holds db (Sum.elim v id) a

def keyDichotomy : Prop := ∀ σ : Sig, (∀ r ∈ σ, 0 < r) → ∀ keys : (i : Fin σ.length) → Finset (Fin (σ.get i)),
  (∀ i, (keys i).Nonempty) → ∀ q : ConstCQ σ,
  let ok := fun (rel : Rel σ Bits) => ∀ i a b, rel i a → rel i b → (∀ j ∈ keys i, a j=b j) → a=b
  let sub := fun (a b : Rel σ Bits) => ∀ i t, a i t → b i t
  let l := fun x => ∃ db : Rows σ, (∀ i, (db i).Nodup) ∧ rowsBits db=x ∧
    ∀ rep : Rel σ Bits, sub rep (fun i t => t ∈ db i) → ok rep →
      (∀ s, sub rep s → sub s (fun i t => t ∈ db i) → ok s → sub s rep) → q.eval rep
  inP l ∨ (isNP (fun x => ¬l x) ∧ hard (fun x => ¬l x) l)

def resilience : Prop := ∀ σ : Sig, (∀ r ∈ σ, 0 < r) → ∀ qs : List (BoolCQ σ),
  let l := fun x => ∃ (db : Rows σ) (k : Nat), x=code k ++ rowsBits db ∧ ∃ sub : Rows σ,
    (∀ i, (sub i).Sublist (db i)) ∧ (∑ i, ((db i).length-(sub i).length)) ≤ k ∧
    ∀ q ∈ qs, ¬q.eval (fun i t => t ∈ sub i)
  inP l ∨ (isNP l ∧ hard l (fun x => ¬l x))

structure BagCQ (σ : Sig) (c r : Nat) where
  vars : Nat
  body : List (Atom σ (Fin vars ⊕ Fin c))
  head : Fin r → Fin vars
  safe : ∀ v, ∃ a ∈ body, ∃ j, a.arguments j=Sum.inl v

def BagCQ.bits {σ c r} (q : BagCQ σ c r) := code q.vars ++ seqCode (atomBits (fun v => match v with
  | .inl i => false :: code i.val | .inr i => true :: code i.val)) q.body ++ (allFin (fun i => code (q.head i).val)).flatten

def BagCQ.eval {σ c r d} (q : BagCQ σ c r) (const : Fin c → Fin d) (out : Fin r → Fin d)
    (db : (i : Fin σ.length) → Tuple σ i (Fin d) → Nat) : Nat := by
  classical exact ∑ a : Fin q.vars → Fin d, if a ∘ q.head = out then
    (q.body.map (fun t => db t.symbol ((Sum.elim a const) ∘ t.arguments))).prod else 0

def bagContainment : Prop := decidableTM fun x => ∃ (σ : Sig) (c r : Nat) (a b : BagCQ σ c r),
  x=seqCode code σ ++ code c ++ code r ++ a.bits ++ b.bits ∧ ∀ d (h : Fin c → Fin d), Function.Injective h →
  ∀ z db, a.eval h z db ≤ b.eval h z db

def coreSiggers : Prop :=
  let valid := fun (σ : Sig) (X : Instance σ) => 0 < X.n ∧ ∀ f, preserves X.interp X.interp f → Function.Bijective f
  let admits := fun (σ : Sig) (X : Instance σ) => ∃ s : Fin X.n → Fin X.n → Fin X.n → Fin X.n → Fin X.n,
    (∀ a, s a a a a=a) ∧ (∀ r a e, s r a r e=s a r e a) ∧ ∀ i a b c d, X.interp i a → X.interp i b →
      X.interp i c → X.interp i d → X.interp i (fun j => s (a j) (b j) (c j) (d j))
  let side := fun b x => ∃ (σ : Sig) (X : Instance σ), seqCode code σ ++ X.bits=x ∧ valid σ X ∧ (b=true ↔ admits σ X)
  promiseP (side true) (side false)

/-- Satisfiable loopless edge-CSP instances over one fixed family of relations. -/
def holantGridLanguage {σ : Sig} (T : Rel σ Bool) : Lang := fun x =>
    ∃ (E : Nat) (vs : List (Atom σ (Fin E))) (ends : Fin E → Fin vs.length × Fin vs.length),
      x = unary vs.length ++ unary E ++ (allFin (fun e => code (ends e).1.val ++ code (ends e).2.val)).flatten
        ++ seqCode (atomBits (fun i => code i.val)) vs ∧
      (∀ e, (ends e).1 ≠ (ends e).2 ∧ ∀ i : Fin vs.length,
        ((∃ j, (vs.get i).arguments j=e) ↔ i=(ends e).1 ∨ i=(ends e).2)) ∧
      (∀ a ∈ vs, Function.Injective a.arguments) ∧
      ∃ a : Fin E → Bool, ∀ t ∈ vs, holds T a t

def holant (classify : (σ : Sig) → Rel σ Bool → ℝ) : Prop := (∃ L, isNP L ∧ ¬inP L) →
  ∀ σ : Sig, (∀ r ∈ σ, 0<r) → ∀ T : Rel σ Bool,
  |classify σ T - indicatorValue (inP (holantGridLanguage T))| ≤ 1/100

inductive FO (σ : Sig) : Nat → Type where
  | eq {n} (a b : Fin n) : FO σ n
  | atom {n} (a : Atom σ (Fin n)) : FO σ n
  | neg {n} (f : FO σ n) : FO σ n
  | conj {n} (f g : FO σ n) : FO σ n
  | ex {n} (f : FO σ (n+1)) : FO σ n

def FO.eval {σ U} (A : Rel σ U) : {n : Nat} → FO σ n → (Fin n → U) → Prop
  | _, .eq a b, v => v a = v b
  | _, .atom a, v => holds A v a
  | _, .neg f, v => ¬f.eval A v
  | _, .conj f g, v => f.eval A v ∧ g.eval A v
  | _, .ex f, v => ∃ u, f.eval A (Fin.cases u v)

def emb {σ U V} (A : Rel σ U) (B : Rel σ V) (f : U → V) := Function.Injective f ∧ ∀ i t, A i t ↔ B i (f ∘ t)

def bodirskyPinsker : Prop := ∀ (σ : Sig) (U : Type) (A : Rel σ U), (∃ f : U → Nat, Function.Injective f) →
  (∀ X : Instance σ, ∀ f g : Fin X.n → U, emb X.interp A f → emb X.interp A g →
    ∃ e : U ≃ U, emb A A e ∧ e ∘ f=g) →
  (∃ forbidden : List (Instance σ), ∀ X : Instance σ, (∃ f, emb X.interp A f) ↔ ∀ F ∈ forbidden, ¬∃ h, emb F.interp X.interp h) →
  ∀ τ : Sig, (∀ r ∈ σ, 0<r) → (∀ r ∈ τ, 0<r) → ∀ definitions : (i : Fin τ.length) → FO σ (τ.get i),
  let lang := csp (fun i t => (definitions i).eval A t)
  inP lang ∨ (isNP lang ∧ hard lang (fun x => ¬lang x))

/-- In symmetric exchange the second coordinate may equal the first. The union
of the two coordinates then changes just one bit. -/
def deltaMatroidRelation {r : Nat} (R : (Fin r → Bool) → Prop) : Prop :=
  (∃ x, R x) ∧ ∀ x y, R x → R y → ∀ i, x i ≠ y i →
    ∃ j, x j ≠ y j ∧ R (fun k => if k = i ∨ k = j then y k else x k)

def deltaMatroidEdgeCSP : Prop :=
  ∀ (σ : Sig), (∀ r ∈ σ, 0 < r) → ∀ T : Rel σ Bool,
    (∀ i, deltaMatroidRelation (T i)) → inP (holantGridLanguage T)
end
end TCS500.Full.D
