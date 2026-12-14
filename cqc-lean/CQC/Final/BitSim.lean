import CQC.TCS500.BitMachine
import Mathlib.Computability.Halting
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# A decidable language (in the sense of TCS500's bit machines) is a computable predicate

`computablePred_of_decidableTM : decidableTM L → ComputablePred L`.

The configurations of a bit machine have infinite tapes; we represent the configurations that
arise in a deterministic run finitely (state, head positions, an association list of the cells
written so far per tape, and the reversed output), show that the run is primitive recursive in
this representation, and search for the halting time with `Nat.rfindOpt`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CQC.BitSim

open TCS500.Full.D

variable (m : Machine)

/-- The symbol of an input bit (or blank). -/
def cellOf (o : Option Bool) : Fin (m.g + 3) :=
  match o with
  | some true => 2
  | some false => 1
  | none => 0

/-- The initial content of tape `i` at a non-negative position. -/
def initCell (x : Bits) (i : Fin (m.tapes + 1)) (p : ℕ) : Fin (m.g + 3) :=
  if i = 0 then cellOf m x[p]? else 0

theorem initial_tape (x : Bits) (i : Fin (m.tapes + 1)) (p : ℕ) :
    (initial m x).tape i p = initCell m x i p := by
  unfold initial initCell cellOf
  by_cases hi : i = 0
  · simp only [hi, true_and, Nat.cast_nonneg, ite_true, Int.toNat_natCast]
    rfl
  · simp [hi]

/-- Finite representation of a configuration: state, heads, written cells (newest first) per tape,
reversed output. -/
abbrev RC := Fin (m.q + 1) × (Fin (m.tapes + 1) → ℕ) × (Fin (m.tapes + 1) → List (ℕ × Fin (m.g + 3)))
  × Bits

/-- Look up position `p` in an association list of written cells, defaulting to `d`. -/
def look (l : List (ℕ × Fin (m.g + 3))) (p : ℕ) (d : Fin (m.g + 3)) : Fin (m.g + 3) :=
  l.foldr (fun e acc => if e.1 = p then e.2 else acc) d

/-- The symbols under the heads. -/
def readR (x : Bits) (r : RC m) (i : Fin (m.tapes + 1)) : Fin (m.g + 3) :=
  look m (r.2.2.1 i) (r.2.1 i) (initCell m x i (r.2.1 i))

/-- A transition, with its functions kept as finite functions. -/
abbrev MV := Fin (m.q + 1) × (Fin (m.tapes + 1) → Fin (m.g + 3)) × (Fin (m.tapes + 1) → Fin 3)
  × Option Bool

def encStep : Step (Fin (m.q + 1)) (Fin (m.g + 3)) (Fin (m.tapes + 1)) → Bool ⊕ MV m
  | .stop b => Sum.inl b
  | .move q w d o => Sum.inr (q, w, d, o)

/-- The deterministic transition (coin `false`). -/
def tr (a : Fin (m.q + 1) × (Fin (m.tapes + 1) → Fin (m.g + 3))) : Bool ⊕ MV m :=
  encStep m (m.transition a.1 a.2 false)

def upd (r : RC m) (mv : MV m) : RC m :=
  (mv.1, fun i => r.2.1 i + (mv.2.2.1 i).val - 1,
    fun i => if i = 0 then r.2.2.1 i else (r.2.1 i, mv.2.1 i) :: r.2.2.1 i,
    match mv.2.2.2 with
    | none => r.2.2.2
    | some v => v :: r.2.2.2)

def rstep (x : Bits) (r : RC m) : (Bool × Bits) ⊕ RC m :=
  match tr m (r.1, readR m x r) with
  | Sum.inl b => Sum.inl (b, r.2.2.2.reverse)
  | Sum.inr mv => Sum.inr (upd m r mv)

def S (x : Bits) (s : (Bool × Bits) ⊕ RC m) : (Bool × Bits) ⊕ RC m :=
  match s with
  | Sum.inl a => Sum.inl a
  | Sum.inr r => rstep m x r

def r0 : RC m := (0, fun _ => 0, fun _ => [], [])

def getL (s : (Bool × Bits) ⊕ RC m) : Option (Bool × Bits) :=
  match s with
  | Sum.inl a => some a
  | Sum.inr _ => none

def Rel (x : Bits) (c : Config m) (r : RC m) : Prop :=
  c.state = r.1 ∧ (∀ i, c.head i = (r.2.1 i : ℤ)) ∧
    (∀ i (p : ℕ), c.tape i p = look m (r.2.2.1 i) p (initCell m x i p)) ∧ c.outRev = r.2.2.2

theorem rel_init (x : Bits) : Rel m x (initial m x) (r0 m) := by
  refine ⟨rfl, fun i => rfl, fun i p => ?_, rfl⟩
  rw [initial_tape]
  rfl

theorem S_iter_inl (x : Bits) (a : Bool × Bits) : ∀ t, (S m x)^[t] (Sum.inl a) = Sum.inl a
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply]; exact S_iter_inl x a t

theorem run_eq (x : Bits) : ∀ (t : ℕ) (c : Config m) (r : RC m), Rel m x c r →
    run m t (fun _ => false) c = getL m ((S m x)^[t] (Sum.inr r))
  | 0, c, r, _ => rfl
  | t + 1, c, r, ⟨hs, hh, ht, ho⟩ => by
    have hread : (fun i => c.tape i (c.head i)) = readR m x r := by
      funext i
      rw [hh i, ht i]
      rfl
    rw [Function.iterate_succ_apply]
    show (match m.transition c.state (fun i => c.tape i (c.head i)) false with
      | .stop b => some (b, c.outRev.reverse)
      | .move q w d o => run m t (fun _ => false) {
          state := q
          head := fun i => max 0 (c.head i + ((d i).val : Int) - 1)
          tape := fun i p => if i ≠ 0 ∧ p = c.head i then w i else c.tape i p
          outRev := match o with | none => c.outRev | some v => v :: c.outRev }) = _
    rw [hread, hs]
    have hS : S m x (Sum.inr r) = rstep m x r := rfl
    rw [hS]
    unfold rstep tr
    rcases hT : m.transition r.1 (readR m x r) false with b | ⟨q, w, d, o⟩
    · simp only [encStep]
      rw [S_iter_inl, ho]
      rfl
    · simp only [encStep]
      apply run_eq x t
      refine ⟨rfl, fun i => ?_, fun i p => ?_, ?_⟩
      · show max 0 (c.head i + ((d i).val : Int) - 1) = ((r.2.1 i + (d i).val - 1 : ℕ) : ℤ)
        rw [hh i]
        have := (d i).isLt
        rw [max_def]
        split_ifs with h1 <;> omega
      · show (if i ≠ 0 ∧ (p : ℤ) = c.head i then w i else c.tape i p) =
          look m (if i = 0 then r.2.2.1 i else (r.2.1 i, w i) :: r.2.2.1 i) p (initCell m x i p)
        rw [hh i]
        by_cases hi : i = 0
        · simp only [hi, ne_eq, not_true_eq_false, false_and, ite_false, ite_true]
          rw [← hi, ht]
        · simp only [hi, ne_eq, not_false_eq_true, true_and, ite_false, Nat.cast_inj]
          unfold look
          rw [List.foldr_cons]
          by_cases hp : p = r.2.1 i
          · simp [hp]
          · rw [if_neg hp, if_neg (Ne.symm hp), ht]
            rfl
      · rcases o with _ | v
        · exact ho
        · show v :: c.outRev = v :: r.2.2.2
          rw [ho]

/-- The run of the representation. -/
def rrun (x : Bits) (t : ℕ) : Option (Bool × Bits) := getL m ((S m x)^[t] (Sum.inr (r0 m)))

theorem detRun_eq (x : Bits) (t : ℕ) : detRun m x t = rrun m x t :=
  run_eq m x t _ _ (rel_init m x)

/-! ### Primitive recursiveness -/

section Prim

variable {α σ : Type} [Primcodable α] [Primcodable σ]

theorem primrec_finFun {n : ℕ} {f : α → Fin n → σ} (h : ∀ i, Primrec fun a => f a i) :
    Primrec f :=
  Primrec.fin_curry.2 ((Primrec.fin_curry₁ (f := fun i a => f a i)).2 h).swap

theorem primrec_app {n : ℕ} {f : α → Fin n → σ} (hf : Primrec f) (i : Fin n) :
    Primrec fun a => f a i :=
  Primrec.fin_app.comp hf (Primrec.const i)

end Prim

theorem primrec_look : Primrec (fun a : List (ℕ × Fin (m.g + 3)) × ℕ × Fin (m.g + 3) =>
    look m a.1 a.2.1 a.2.2) := by
  unfold look
  refine Primrec.list_foldr (f := fun a : List (ℕ × Fin (m.g + 3)) × ℕ × Fin (m.g + 3) => a.1)
    (g := fun a => a.2.2) (h := fun a (p : (ℕ × Fin (m.g + 3)) × Fin (m.g + 3)) =>
      if p.1.1 = a.2.1 then p.1.2 else p.2) Primrec.fst (Primrec.snd.comp Primrec.snd) ?_
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

theorem primrec_initCell (i : Fin (m.tapes + 1)) :
    Primrec (fun a : Bits × ℕ => initCell m a.1 i a.2) := by
  unfold initCell
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact (Primrec.dom_finite (cellOf m)).comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
  · simp only [hi, ite_false]
    exact Primrec.const _

theorem primrec_readR : Primrec (fun a : Bits × RC m => readR m a.1 a.2) := by
  refine primrec_finFun fun i => ?_
  unfold readR
  have hh : Primrec (fun a : Bits × RC m => a.2.2.1 i) :=
    primrec_app (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) i
  refine (primrec_look m).comp (Primrec.pair
    (primrec_app (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) i)
    (Primrec.pair hh ((primrec_initCell m i).comp (Primrec.pair Primrec.fst hh))))

theorem primrec_upd : Primrec (fun a : RC m × MV m => upd m a.1 a.2) := by
  unfold upd
  have hr : Primrec (fun a : RC m × MV m => a.1) := Primrec.fst
  have hmv : Primrec (fun a : RC m × MV m => a.2) := Primrec.snd
  have heads : Primrec (fun a : RC m × MV m => a.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hr)
  have tapes : Primrec (fun a : RC m × MV m => a.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hr))
  have out : Primrec (fun a : RC m × MV m => a.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hr))
  refine Primrec.pair (Primrec.fst.comp hmv) (Primrec.pair ?_ (Primrec.pair ?_ ?_))
  · refine primrec_finFun fun i => ?_
    exact Primrec.nat_sub.comp (Primrec.nat_add.comp (primrec_app heads i)
      (Primrec.fin_val.comp (primrec_app (Primrec.fst.comp (Primrec.snd.comp
        (Primrec.snd.comp hmv))) i))) (Primrec.const 1)
  · refine primrec_finFun fun i => ?_
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact primrec_app tapes 0
    · simp only [hi, ite_false]
      exact Primrec.list_cons.comp (Primrec.pair (primrec_app heads i)
        (primrec_app (Primrec.fst.comp (Primrec.snd.comp hmv)) i)) (primrec_app tapes i)
  · refine Primrec.of_eq (Primrec.option_casesOn (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp hmv))) out (Primrec.list_cons.comp Primrec.snd (out.comp Primrec.fst)).to₂)
      ?_
    intro a
    rcases a.2.2.2.2 with _ | v <;> rfl

theorem primrec_rstep : Primrec (fun a : Bits × RC m => rstep m a.1 a.2) := by
  have htr : Primrec (fun a : Bits × RC m => tr m (a.2.1, readR m a.1 a.2)) :=
    (Primrec.dom_finite (tr m)).comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (primrec_readR m))
  refine Primrec.of_eq (Primrec.sumCasesOn htr
    (Primrec.sumInl.comp (Primrec.pair Primrec.snd
      (Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))))).to₂
    (Primrec.sumInr.comp ((primrec_upd m).comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
      Primrec.snd))).to₂) ?_
  intro a
  unfold rstep
  rcases tr m (a.2.1, readR m a.1 a.2) with b | mv <;> rfl

theorem primrec_S : Primrec (fun a : Bits × ((Bool × Bits) ⊕ RC m) => S m a.1 a.2) := by
  refine Primrec.of_eq (Primrec.sumCasesOn Primrec.snd (Primrec.sumInl.comp Primrec.snd).to₂
    ((primrec_rstep m).comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂) ?_
  intro a
  rcases a.2 with b | r <;> rfl

theorem primrec_getL : Primrec (getL m) := by
  refine Primrec.of_eq (Primrec.sumCasesOn Primrec.id (Primrec.option_some.comp Primrec.snd).to₂
    (Primrec.const none).to₂) ?_
  intro s
  rcases s with a | r <;> rfl

theorem primrec_rrun : Primrec₂ (rrun m) := by
  unfold rrun
  exact (primrec_getL m).comp (Primrec.nat_iterate Primrec.snd (Primrec.const _)
    ((primrec_S m).comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂)

theorem primrec_detRun : Primrec₂ (detRun m) :=
  (primrec_rrun m).of_eq fun x t => (detRun_eq m x t).symm

/-! ### Halting results do not change with more fuel -/

theorem run_mono : ∀ (t k : ℕ) (c : Config m) (a : Bool × Bits),
    run m t (fun _ => false) c = some a → run m (t + k) (fun _ => false) c = some a
  | 0, _, _, _, h => by simp [run] at h
  | t + 1, k, c, a, h => by
    rw [show t + 1 + k = (t + k) + 1 by omega]
    revert h
    simp only [run]
    rcases m.transition c.state (fun i => c.tape i (c.head i)) false with b | ⟨q, w, d, o⟩
    · exact id
    · exact run_mono t k _ a

end CQC.BitSim

namespace CQC

open TCS500.Full.D BitSim

/-- **A language decided by a TCS500 bit machine is a computable predicate.** -/
theorem computablePred_of_decidableTM {L : Bits → Prop} (h : decidableTM L) :
    ComputablePred L := by
  obtain ⟨m, hm⟩ := h
  choose t b y hrun hb using hm
  rw [ComputablePred.computable_iff]
  refine ⟨b, ?_, funext fun x => propext (hb x).symm⟩
  have hp : Partrec fun x => (Nat.rfindOpt (detRun m x)).map Prod.fst :=
    Partrec.map (Partrec.rfindOpt (primrec_detRun m).to_comp) (Computable.fst.comp Computable.snd).to₂
  refine hp.of_eq_tot fun x => ?_
  refine Part.mem_map_iff _ |>.2 ⟨(b x, y x), ?_, rfl⟩
  refine (Nat.rfindOpt_mono ?_).2 ⟨t x, hrun x⟩
  intro a k n hkn hk
  have := run_mono m k (n - k) (initial m x) a hk
  rw [Nat.add_sub_cancel' hkn] at this
  exact this

end CQC
