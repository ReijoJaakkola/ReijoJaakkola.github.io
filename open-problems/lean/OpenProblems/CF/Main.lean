import OpenProblems.CF.Transfer
import OpenProblems.CF.Positions

/-!
# 013: Theorem `exp:thm:main`

013 (`Counterfactual-Explanations-December-14-2026`), Theorem `exp:thm:main`: the complexity of
the counterfactual contrastive explanation problem and the counterfactual difference problem
(`Problem.explanation`, `Problem.difference`) with a size budget `k`.

| Input | Output | `k` | Class | Witness bound | Reduction |
|---|---|---|---|---|---|
| arbitrary | arbitrary | unary or binary | `Σ₂ᵖ` | `row1_upper` | `row1_lower` |
| CNF | CNF | unary or binary | `Σ₂ᵖ` | `row2_upper` | `row2_lower` |
| arbitrary | CNF | unary | `Σ₂ᵖ` | `row3_upper` | `row3_lower` |
| arbitrary | CNF | binary | `NExpTime` | `row4_upper` | `row4_lower`, `row4_lower_pos` |

Every statement holds for both problems (`π : Problem`). Complexity classes and running times
are not formalized:

* an upper bound is a witness bound: a yes-instance has a feasible triple over the input
  vocabulary whose cost is at most the stated bound and whose length is at most
  `3 * cost + 6`; feasibility (`Feasible`) is a decidable condition, and the equivalence makes
  the certificate sound;
* a lower bound is an explicit map with its correctness and an explicit size bound.

The source problems are Shortest Implicant (rows 1 and 3), `∃x ∀y ξ` with `ξ` in DNF (row 2; for
`ξ` in 3-DNF, as in the manuscript, `φ` is in 4-CNF and `ψ` in 2-CNF, `eaRed_width`), and
succinct 3-SAT (row 4, also in the form with a literal-position input); their hardness is not
stated. Proposition `exp:prop:dnf` is in the file `Dnf`; inequality (1) for its formula `G` is
`ineq1`.
-/

namespace OpenProblems

namespace CF

open Fml

/-- **Theorem `exp:thm:main`, row 1, upper bound** (arbitrary input and output formulas). -/
theorem row1_upper (π : Problem) (I : Inst) (k : ℕ) :
    Yes Arb π I k ↔ ∃ t : Triple, Feasible π I t ∧ t.cost ≤ min k (I.s.size + I.vars.card) ∧
      t.vars ⊆ I.vars ∧ t.nodes ≤ 3 * t.cost + 6 :=
  upper_arb π I k

/-- **Theorem `exp:thm:main`, row 1, lower bound**: Shortest Implicant `(F, h)` to the input
`siRed F h` (`S = {p}`, `φ = p`, `ψ = ¬p ∧ F`, budget `min h n + 2`). -/
theorem row1_lower (π : Problem) (F : Fml) (h : ℕ) :
    (Yes Arb π (siRed F h).1 (siRed F h).2 ↔ SI F h) ∧
      (siRed F h).1.nodes = F.nodes + 5 ∧ (siRed F h).2 ≤ F.nodes + 2 :=
  ⟨siRed_correct (fun _ => trivial) π F h, siRed_size F h⟩

/-- **Theorem `exp:thm:main`, row 2, upper bound** (CNF input; it suffices that `S` consists of
CNF formulas). -/
theorem row2_upper (π : Problem) (I : Inst) (hS : ∀ f ∈ I.S, IsCNF f) (k : ℕ) :
    Yes IsCNF π I k ↔ ∃ t : Triple, t.In IsCNF ∧ Feasible π I t ∧
      t.cost ≤ min k (I.s.size + I.vars.card) ∧ t.vars ⊆ I.vars ∧ t.nodes ≤ 3 * t.cost + 6 :=
  upper_cnf_cnf π I hS k

/-- **Theorem `exp:thm:main`, row 2, lower bound**: `∃x ∀y ξ` to the CNF input `eaRed Q`, with
`S = {p}`, `φ = cnfFml (eaPhi Q)` and `ψ = cnfFml (eaPsi Q)`; for `ξ` in 3-DNF, `φ` is in 4-CNF
and `ψ` in 2-CNF. -/
theorem row2_lower (π : Problem) {Q : EA} (hQ : Q.WF) :
    (Yes IsCNF π (eaRed Q).1 (eaRed Q).2 ↔ Q.Holds) ∧
      ((eaRed Q).1.S = [var 0] ∧ (∀ f ∈ (eaRed Q).1.S, IsCNF f) ∧ IsCNF (eaRed Q).1.φ ∧
        IsCNF (eaRed Q).1.ψ) ∧
      ((eaRed Q).1.φ = cnfFml (eaPhi Q) ∧ (eaRed Q).1.ψ = cnfFml (eaPsi Q) ∧
        ((∀ T ∈ Q.ξ, T.length ≤ 3) →
          (∀ c ∈ eaPhi Q, c.length ≤ 4) ∧ ∀ c ∈ eaPsi Q, c.length ≤ 2)) ∧
      (eaRed Q).1.nodes ≤ 8 * Q.size + 10 ∧ (eaRed Q).2 = Q.m + 2 :=
  ⟨eaRed_correct (fun C => ⟨C, rfl⟩) π hQ, eaRed_cnf Q, ⟨rfl, rfl, fun h3 => eaRed_width h3⟩,
    eaRed_size Q⟩

/-- **Theorem `exp:thm:main`, row 3, upper bound** (arbitrary input, CNF output, unary `k`):
the witness has cost at most `k` and length at most `3k + 6`. -/
theorem row3_upper (π : Problem) (I : Inst) (k : ℕ) :
    Yes IsCNF π I k ↔ ∃ t : Triple, t.In IsCNF ∧ Feasible π I t ∧ t.cost ≤ k ∧
      t.vars ⊆ I.vars ∧ t.nodes ≤ 3 * t.cost + 6 := by
  constructor
  · intro h
    obtain ⟨t, h1, h2, h3, h4, h5⟩ := (upper_arb_cnf π I k).1 h
    exact ⟨t, h1, h2, h3.trans (min_le_left _ _), h4, h5⟩
  · rintro ⟨t, h1, h2, h3, -, -⟩
    exact ⟨t, h1, h2, h3⟩

/-- **Theorem `exp:thm:main`, row 3, lower bound**: the map of row 1, with CNF outputs. The budget
is at most `|F| + 2`, so it can be written in unary. -/
theorem row3_lower (π : Problem) (F : Fml) (h : ℕ) :
    (Yes IsCNF π (siRed F h).1 (siRed F h).2 ↔ SI F h) ∧
      (siRed F h).1.nodes = F.nodes + 5 ∧ (siRed F h).2 ≤ F.nodes + 2 :=
  ⟨siRed_correct (fun C => ⟨C, rfl⟩) π F h, siRed_size F h⟩

/-- **Theorem `exp:thm:main`, row 4, upper bound** (arbitrary input, CNF output, binary `k`): the
cost of the witness is at most `n 2ⁿ + n`, `n` the number of input symbols. -/
theorem row4_upper (π : Problem) (I : Inst) (k : ℕ) :
    Yes IsCNF π I k ↔ ∃ t : Triple, t.In IsCNF ∧ Feasible π I t ∧
      t.cost ≤ min k (I.vars.card * 2 ^ I.vars.card + I.vars.card) ∧ t.vars ⊆ I.vars ∧
      t.nodes ≤ 3 * t.cost + 6 :=
  upper_arb_cnf π I k

/-- **Theorem `exp:thm:main`, row 4, lower bound**: succinct 3-SAT to `Succ.cnfRed`, for `m ≥ 1`.
The budget has at most `40 (m + a + g + 1) + 1` binary digits. -/
theorem row4_lower (π : Problem) (C : Succ) (hm : 1 ≤ C.m) :
    (Yes IsCNF π C.cnfRed.1 C.cnfRed.2 ↔ C.Sat) ∧
      C.cnfRed.1.nodes ≤ 2000 * (C.m + C.a + C.gates.length + 1) + 8 ∧
      C.cnfRed.2 ≤ 2 ^ (40 * (C.m + C.a + C.gates.length + 1)) + 1 :=
  ⟨C.cnfRed_correct hm π, C.cnfRed_size⟩

/-- **Theorem `exp:thm:main`, row 4, lower bound, from succinct 3-SAT with a literal-position
input**: three parallel evaluations followed by `Succ.cnfRed`. -/
theorem row4_lower_pos (π : Problem) (C : SuccPos) (hm : 1 ≤ C.m) :
    (Yes IsCNF π C.triple.cnfRed.1 C.triple.cnfRed.2 ↔ C.Sat) ∧
      C.triple.cnfRed.1.nodes ≤ 2000 * (C.m + C.a + 3 * (C.gates.length + 2) + 1) + 8 ∧
      C.triple.cnfRed.2 ≤ 2 ^ (40 * (C.m + C.a + 3 * (C.gates.length + 2) + 1)) + 1 := by
  obtain ⟨h1, h2, h3⟩ := row4_lower π C.triple hm
  rw [C.triple_sat] at h1
  rw [C.triple_gates_length] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Proposition `exp:prop:dnf`, lower bound, from succinct 3-SAT with a literal-position
input.** -/
theorem dnf_lower_pos (C : SuccPos) (hm : 1 ≤ C.m) :
    (dnf C.triple.dnfRed.1 ≤ C.triple.dnfRed.2 ↔ C.Sat) ∧
      C.triple.dnfRed.1.nodes ≤ 1000 * (C.m + C.a + 3 * (C.gates.length + 2) + 1) ∧
      C.triple.dnfRed.2 < 2 ^ (40 * (C.m + C.a + 3 * (C.gates.length + 2) + 1)) := by
  obtain ⟨h2, h3⟩ := C.triple.dnfRed_size
  rw [C.triple_gates_length] at h2 h3
  exact ⟨(C.triple.dnfRed_correct hm).trans C.triple_sat, h2, h3⟩

/-- **Inequality (1)** for the formula `G` of Proposition `exp:prop:dnf` (`Succ.Gf`): with
`t = d + 1`, `r = 2m` and `L = 2ᵗ (r + 2t)`, `L τ ≤ dnf G ≤ L τ + d 2ᵈ < L (τ + 1)`. -/
theorem ineq1 (C : Succ) (hm : 1 ≤ C.m) :
    let L := 2 ^ (C.dd + 1) * (2 * C.m + 2 * (C.dd + 1))
    L * tau C.IsEdge ≤ dnf C.Gf ∧ dnf C.Gf ≤ L * tau C.IsEdge + C.dd * 2 ^ C.dd ∧
      L * tau C.IsEdge + C.dd * 2 ^ C.dd < L * (tau C.IsEdge + 1) := by
  intro L
  have hg := C.gapHyp hm
  have h3 : C.dd * 2 ^ C.dd < L := gap_lt C.dd (2 * C.m)
  refine ⟨gap_lower_dnf hg (C.dd + 1), gap_upper hg (C.dd + 1), ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

end CF

end OpenProblems
