import CQC.Final.UnivChain
import CQC.Final.Embed

/-!
# Halting of the note's machines is undecidable

`uCode n` is the code of the note's machine that writes the TM0 input word for `n` and runs the
universal TM0 machine `M0`. It halts (on the blank tape) iff `univFn n` is defined
(`haltsCode_uCode`), so `φ_c(0)` is defined iff `uCode ⟨c, 0⟩` halts (`code_eval_dom_iff`).
-/

open Turing

namespace CQC.Univ

open Embed

noncomputable instance : DecidableEq (TM1to0.Λ' M1) := Classical.decEq _

instance : DecidableEq G0 := inferInstanceAs (DecidableEq (Bool × ((k : PartrecToTM2.K') → Option (UΓ k))))

/-- Letter indices of the input word for `n`. -/
noncomputable def wIdx (n : ℕ) : List ℕ := (wU n).map gIdx

/-- The code of the machine that writes the input word for `n` and runs the universal machine. -/
noncomputable def uCode (n : ℕ) : MCode := wCode M0 S0 (wIdx n)

theorem haltsCode_uCode (n : ℕ) : haltsCode (uCode n) ↔ (univFn n).Dom := by
  rw [univFn_dom_iff]
  exact haltsCode_wCode M0_supports (wU n)

/-- **Halting of partial recursive codes reduces to halting of the note's machines.** -/
theorem code_eval_dom_iff (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ haltsCode (uCode (Nat.pair (Encodable.encode c) 0)) := by
  rw [haltsCode_uCode]
  unfold univFn
  simp

end CQC.Univ
