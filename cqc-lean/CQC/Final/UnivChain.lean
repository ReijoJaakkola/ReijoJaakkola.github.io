import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.Halting

/-!
# A universal Post–Turing machine (from Mathlib)

Mathlib compiles partial recursive functions to a TM2 machine (`PartrecToTM2`), TM2 machines to
TM1 machines (`TM2to1`) and TM1 machines to TM0 machines (`TM1to0`), with finite supports. Applied
to the universal partial recursive function `univFn n = φ_{n.1}(n.2)` this gives a finitely
supported TM0 machine `M0` over a finite alphabet and input words `wU n` such that
`M0` halts on `wU n` iff `univFn n` is defined (`univFn_dom_iff`).
-/

open Turing

namespace CQC.Univ

/-- The universal partial recursive function `n ↦ φ_{n.1}(n.2)`. -/
def univFn (n : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n.unpair.1) n.unpair.2

theorem univFn_partrec : Nat.Partrec univFn := by
  apply Partrec.nat_iff.mp
  exact Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)

theorem exists_cU : ∃ c : ToPartrec.Code, ∀ n, c.eval [n] = pure <$> univFn n := by
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code
    ((Nat.Partrec'.part_iff₁ (f := univFn)).mpr (Partrec.nat_iff.mpr univFn_partrec))
  exact ⟨c, fun n => hc ⟨[n], rfl⟩⟩

/-- A `ToPartrec` code for the universal function. -/
noncomputable def cU : ToPartrec.Code := Classical.choose exists_cU

theorem cU_eval (n : ℕ) : cU.eval [n] = pure <$> univFn n := Classical.choose_spec exists_cU n

open PartrecToTM2

instance : Fintype K' := ⟨{K'.main, K'.rev, K'.aux, K'.stack}, by intro x; cases x <;> simp⟩

/-- The labels of the TM2 machine, started at the universal code. -/
def UΛ : Type := Λ'

noncomputable instance : Inhabited UΛ := ⟨trNormal cU Cont'.halt⟩

instance : DecidableEq UΛ := Λ'.instDecidableEq

/-- The stack alphabets. -/
abbrev UΓ : K' → Type := fun _ => Γ'

/-- The TM2 machine. -/
def M2 : UΛ → TM2.Stmt UΓ UΛ (Option Γ') := tr

/-- The TM1 machine. -/
def M1 := TM2to1.tr M2

/-- The tape alphabet. -/
abbrev G0 : Type := TM2to1.Γ' K' UΓ

/-- The TM0 machine. -/
noncomputable def M0 : TM0.Machine G0 (TM1to0.Λ' M1) := TM1to0.tr M1

/-- The input word for `n`. -/
def wU (n : ℕ) : List G0 := TM2to1.trInit K'.main (trList [n])

theorem init_eq (n : ℕ) : (TM2.init K'.main (trList [n]) : TM2.Cfg UΓ UΛ (Option Γ')) =
    PartrecToTM2.init cU [n] := by
  unfold TM2.init PartrecToTM2.init
  congr 1
  funext k
  cases k <;> rfl

/-- **The universal machine**: `M0` halts on `wU n` iff `univFn n` is defined. -/
theorem univFn_dom_iff (n : ℕ) : (univFn n).Dom ↔ (TM0.eval M0 (wU n)).Dom := by
  unfold M0 M1 wU
  rw [TM1to0.tr_eval, TM2to1.tr_eval_dom]
  unfold TM2.eval
  rw [Part.map_Dom, init_eq]
  have h := PartrecToTM2.tr_eval cU [n]
  have h' : StateTransition.eval (TM2.step M2) (PartrecToTM2.init cU [n]) =
      halt <$> ToPartrec.Code.eval cU [n] := h
  rw [h', cU_eval]
  simp

/-- The support of the TM0 machine. -/
noncomputable def S0 : Finset (TM1to0.Λ' M1) :=
  TM1to0.trStmts M1 (TM2to1.trSupp M2 (codeSupp cU Cont'.halt))

theorem M0_supports : TM0.Supports M0 ↑S0 := by
  apply TM1to0.tr_supports
  apply TM2to1.tr_supports
  exact PartrecToTM2.tr_supports cU Cont'.halt

end CQC.Univ
