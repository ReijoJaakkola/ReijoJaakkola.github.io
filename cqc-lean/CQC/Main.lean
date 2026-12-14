import CQC.Machine
import CQC.Linear
import CQC.Bridge

/-!
# Theorem 2

From a deterministic machine `M` we compute (`Machine.ruleSystem`, then `delta` and `lhs`) the
homogeneous integer linear inequality (4) in joint entropies, and prove:

* if `M` never halts on the blank tape, (4) holds for every member of any class of polymatroids
  with the Ahlswede–Körner extension property (Lemma 3 of the paper states that the closure of
  the cone of entropy vectors is such a class);
* if `M` halts, (4) fails for the rank function of an explicit family of `𝔽₂`-linear
  observations of a vector of a finite `𝔽₂`-vector space (the entropy vector, in bits, of linear
  images of one uniform vector, `theorem2_halting_entropy`).
-/

namespace CQC

open Machine LinModel

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

/-- **Theorem 2, nonhalting direction.** -/
theorem theorem2_nonhalting (M : Machine Q Γ) (hM : ¬ M.Halts)
    {K : (Finset (Obs (Sym Q Γ)) → ℝ) → Prop} (hK : AKClosed K) (hKp : ∀ h, K h → IsPoly h)
    {h : Finset (Obs (Sym Q Γ)) → ℝ} (hKh : K h) : Ineq4 M.ruleSystem h :=
  ineq4_of_nonhalt M.ruleSystem M.row (M.nonhaltRows hM) hK hKp hKh

/-- The rows of a halting computation satisfy the hypotheses of Section 7, with `N = 16 h` and
`m = 2 h + 3` where `h` is the first halting time. -/
theorem haltRows (M : Machine Q Γ) (hM : M.Halts) :
    HaltRows M.ruleSystem M.row (16 * Nat.find hM) (2 * Nat.find hM + 3) := by
  classical
  set h0 := Nat.find hM with hh0
  have hspec : M.halting (M.run h0).state = true := Nat.find_spec hM
  have hmin : ∀ t < h0, M.halting (M.run t).state = false := by
    intro t ht
    have := Nat.find_min hM ht
    simpa using this
  refine ⟨M.row_zero, fun n hn => ?_, fun n hn ρ hρ k hocc => ?_, fun a ha => ?_, M.rules_small⟩
  · rw [row_length]; omega
  · have hl : M.RowLive n := hmin _ (by omega)
    exact prop1 (M := M) hl ρ hρ k hocc
  · have e : M.row (16 * h0) = rowOf (M.run h0) h0 (phaseOf (16 * h0)) := by
      simp only [row]; congr 2 <;> omega
    rw [e] at ha
    exact no_live_of_halting (M := M) hspec _ a ha

/-- **Theorem 2, halting direction.** -/
theorem theorem2_halting (M : Machine Q Γ) (hM : M.Halts) :
    ∃ (N m : ℕ) (_ : NeZero m), IsPoly (hlin N m M.row) ∧
      delta M.ruleSystem (hlin N m M.row) = 0 ∧ 0 < lhs M.ruleSystem (hlin N m M.row) ∧
      ¬ Ineq4 M.ruleSystem (hlin N m M.row) := by
  classical
  haveI : NeZero (2 * Nat.find hM + 3) := ⟨by omega⟩
  exact ⟨_, _, inferInstance, ineq4_fails M.row (haltRows M hM)⟩

/-- **Theorem 2.** -/
theorem theorem2 (M : Machine Q Γ) :
    (¬ M.Halts → ∀ K : (Finset (Obs (Sym Q Γ)) → ℝ) → Prop, AKClosed K →
        (∀ h, K h → IsPoly h) → ∀ h, K h → Ineq4 M.ruleSystem h) ∧
    (M.Halts → ∃ (N m : ℕ) (_ : NeZero m), IsPoly (hlin N m M.row) ∧
        ¬ Ineq4 M.ruleSystem (hlin N m M.row)) := by
  refine ⟨fun hM K hK hKp h hKh => theorem2_nonhalting M hM hK hKp hKh, fun hM => ?_⟩
  obtain ⟨N, m, hm, h1, -, -, h4⟩ := theorem2_halting M hM
  exact ⟨N, m, hm, h1, h4⟩

/-- **Theorem 2, halting direction, in terms of Shannon entropy.** If `M` halts, there is a
finite `𝔽₂`-vector space `Ω` and a family of linear observations such that, for `X` uniform on
`Ω`, the entropy vector `S ↦ H((obs_ℓ X)_{ℓ ∈ S})` (in bits) violates inequality (4). -/
theorem theorem2_halting_entropy (M : Machine Q Γ) (hM : M.Halts) :
    ∃ (N m : ℕ) (_ : NeZero m),
      ¬ Ineq4 M.ruleSystem (fun S => entUnif (jointObs (N := N) (m := m) M.row S)) := by
  obtain ⟨N, m, hm, -, -, -, h4⟩ := theorem2_halting M hM
  refine ⟨N, m, hm, ?_⟩
  have e : (fun S => entUnif (jointObs (N := N) (m := m) M.row S)) = hlin N m M.row := by
    funext S; exact (hlin_eq_entropy M.row S).symm
  rw [e]; exact h4

/-- **Lemma 3 of the paper** (Ahlswede–Körner extension), together with the Shannon
inequalities, as a proposition: some class of polymatroids with the extension property contains
the entropy vector of every finite family of finite random variables. (The closure of the cone
of entropy vectors, restricted to finitely supported set functions, is such a class; see
[Bamiloshin–Farràs–Padró, Prop. 3.13]. This statement is *not* proved here.) -/
def Lemma3 (α : Type) [DecidableEq α] : Prop :=
  ∃ K : (Finset α → ℝ) → Prop, AKClosed K ∧ (∀ h, K h → IsPoly h) ∧ ∀ X : FinRV α, K X.entropy

/-- **Theorem 2, nonhalting direction, for finite random variables** (assuming Lemma 3): if `M`
never halts, inequality (4) holds for the entropy vector of every finite family of finite random
variables. -/
theorem theorem2_nonhalting_entropy (M : Machine Q Γ) (hM : ¬ M.Halts)
    (hL3 : Lemma3 (Obs (Sym Q Γ))) (X : FinRV (Obs (Sym Q Γ))) : Ineq4 M.ruleSystem X.entropy := by
  obtain ⟨K, hK, hKp, hX⟩ := hL3
  exact theorem2_nonhalting M hM hK hKp (hX X)

end CQC
