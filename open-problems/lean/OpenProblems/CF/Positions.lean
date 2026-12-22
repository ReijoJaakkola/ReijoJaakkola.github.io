import OpenProblems.CF.Succinct

/-!
# 013: succinct 3-SAT with a literal-position input

013 (`Counterfactual-Explanations-December-14-2026`), Section "Binary bounds with CNF outputs",
paragraph "From succinct 3-SAT to a hypergraph": three parallel evaluations give the encoding
`Succ`, whose circuit returns the three literals of the clause at an address, from an encoding
whose circuit also takes the position of the literal (`SuccPos`).

In `SuccPos` the wires `0, …, a - 1` are the address bits, the wires `a` and `a + 1` are the two
bits of the position `j ∈ {0, 1, 2}` (`SuccPos.inp`), and gate `k` is the wire `a + 2 + k`; the
outputs are the index wires `idx k` and the sign wire `sgn` of literal `j`.

`SuccPos.triple` copies the circuit three times. Copy `j` begins with two constant gates holding
the bits of `j`, followed by the gates of the circuit with their wires renamed (`SuccPos.wmap`).
Each copy computes the circuit on position `j` (`SuccPos.wv_triple`), so both encodings describe
the same clauses (`SuccPos.triple_ix`, `SuccPos.triple_sg`) and have the same satisfiability
(`SuccPos.triple_sat`). The copy has `3 (g + 2)` gates (`SuccPos.triple_size`).
-/

namespace OpenProblems

namespace CF

/-- A succinct 3-CNF whose circuit takes the address and the position of a literal. -/
structure SuccPos where
  m : ℕ
  a : ℕ
  gates : List Gate
  idx : Fin m → ℕ
  sgn : ℕ

namespace SuccPos

variable (C : SuccPos)

/-- The circuit, with `a + 2` inputs. -/
def circ : Succ := ⟨C.m, C.a + 2, C.gates, fun _ => C.idx, fun _ => C.sgn⟩

/-- The input for the address `c` and the position `j`: bit `j mod 2` on wire `a` and bit
`⌊j / 2⌋` on wire `a + 1`. -/
def inp (c : ℕ → Bool) (j : ℕ) : ℕ → Bool := fun w =>
  if w < C.a then c w else if w = C.a then decide (j % 2 = 1) else decide (j / 2 = 1)

/-- The variable index of literal `j` of the clause at address `c`. -/
def ix (c : ℕ → Bool) (j : Fin 3) : Fin C.m → Bool := fun k => C.circ.wv (C.inp c j) (C.idx k)

/-- The sign of literal `j` of the clause at address `c`. -/
def sg (c : ℕ → Bool) (j : Fin 3) : Bool := C.circ.wv (C.inp c j) C.sgn

/-- Satisfiability, as for `Succ`. -/
def Sat : Prop :=
  ∃ α : (Fin C.m → Bool) → Bool, ∀ c : ℕ → Bool, ∃ j : Fin 3, α (C.ix c j) = C.sg c j

/-- The number of gates of one copy. -/
def gN : ℕ := C.gates.length + 2

/-- Wire `w` of the circuit in copy `j`; a missing wire becomes a wire reading `false`. -/
def wmap (j w : ℕ) : ℕ :=
  if w < C.a then w
  else if w < C.a + 2 + C.gates.length then C.a + j * C.gN + (w - C.a)
  else C.a + 3 * C.gN

/-- A placeholder gate. -/
def dflt : Gate := ⟨fun _ _ => false, 0, 0⟩

/-- Gate `n` of copy `j`: the bits of `j` as constants, then the gates with renamed inputs; an
input that is not an earlier wire is renamed to the gate itself, which reads `false`. -/
def newGate (j n : ℕ) : Gate :=
  if n = 0 then ⟨fun _ _ => decide (j % 2 = 1), 0, 0⟩
  else if n = 1 then ⟨fun _ _ => decide (j / 2 = 1), 0, 0⟩
  else
    ⟨((C.gates[n - 2]?).getD dflt).op,
      if ((C.gates[n - 2]?).getD dflt).i < C.a + n then C.wmap j ((C.gates[n - 2]?).getD dflt).i
      else C.a + j * C.gN + n,
      if ((C.gates[n - 2]?).getD dflt).j < C.a + n then C.wmap j ((C.gates[n - 2]?).getD dflt).j
      else C.a + j * C.gN + n⟩

/-- **Three parallel evaluations.** -/
def triple : Succ where
  m := C.m
  a := C.a
  gates := (List.range (3 * C.gN)).map fun n => C.newGate (n / C.gN) (n % C.gN)
  idx := fun j k => C.wmap j (C.idx k)
  sgn := fun j => C.wmap j C.sgn

theorem triple_gates_length : C.triple.gates.length = 3 * C.gN := by
  simp [triple]

theorem triple_gate {j n : ℕ} (hn : n < C.gN) (h : j * C.gN + n < C.triple.gates.length) :
    C.triple.gates[j * C.gN + n] = C.newGate j n := by
  have hpos : 0 < C.gN := by unfold gN; omega
  have e1 : (j * C.gN + n) / C.gN = j := by
    rw [show j * C.gN + n = n + C.gN * j by ring, Nat.add_mul_div_left _ _ hpos,
      Nat.div_eq_of_lt hn, Nat.zero_add]
  have e2 : (j * C.gN + n) % C.gN = n := by
    rw [show j * C.gN + n = n + C.gN * j by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  simp only [triple, List.getElem_map, List.getElem_range, e1, e2]

theorem wmap_lt {j w n : ℕ} (hw : w < C.a + n) (hn : n < C.gN) :
    C.wmap j w < C.a + j * C.gN + n := by
  have hgN : C.gN = C.gates.length + 2 := rfl
  unfold wmap
  split_ifs <;> omega

/-- Copy `j` computes the circuit on position `j`. -/
theorem wv_triple (c : ℕ → Bool) {j : ℕ} (hj : j < 3) (w : ℕ) :
    C.triple.wv c (C.wmap j w) = C.circ.wv (C.inp c j) w := by
  have hgN : C.gN = C.gates.length + 2 := rfl
  have hTa : C.triple.a = C.a := rfl
  have hTl : C.triple.gates.length = 3 * C.gN := C.triple_gates_length
  have hca : C.circ.a = C.a + 2 := rfl
  have hcl : C.circ.gates.length = C.gates.length := rfl
  have hj2 := Nat.mul_le_mul_right C.gN (show j ≤ 2 by omega)
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  by_cases hwa : w < C.a
  · have e : C.wmap j w = w := by simp [wmap, hwa]
    rw [e, C.triple.wv_lt c (by rw [hTa]; exact hwa), C.circ.wv_lt _ (by rw [hca]; omega)]
    simp [inp, hwa]
  by_cases hwg : w < C.a + 2 + C.gates.length
  swap
  · have e : C.wmap j w = C.a + 3 * C.gN := by simp [wmap, hwa, hwg]
    rw [e, C.triple.wv_ge c (by rw [hTa, hTl]), C.circ.wv_ge _ (by rw [hca, hcl]; omega)]
  obtain ⟨n, rfl⟩ : ∃ n, w = C.a + n := ⟨w - C.a, by omega⟩
  have hn : n < C.gN := by omega
  have hk : j * C.gN + n < C.triple.gates.length := by rw [hTl]; omega
  have e : C.wmap j (C.a + n) = C.triple.a + (j * C.gN + n) := by
    simp only [wmap, hwa, hwg, ↓reduceIte, hTa]; omega
  rw [e, C.triple.wv_gate c hk, C.triple_gate hn hk]
  by_cases h0 : n = 0
  · subst h0
    rw [C.circ.wv_lt _ (show C.a + 0 < C.circ.a by rw [hca]; omega)]
    simp [newGate, inp]
  by_cases h1 : n = 1
  · subst h1
    rw [C.circ.wv_lt _ (show C.a + 1 < C.circ.a by rw [hca]; omega)]
    simp [newGate, inp]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hkg : k < C.gates.length := by omega
  have hget : (C.gates[k]?).getD dflt = C.gates[k] := by
    simp [List.getElem?_eq_getElem hkg]
  simp only [newGate, h0, h1, ↓reduceIte, Nat.add_sub_cancel, hget]
  rw [show C.a + (k + 2) = C.circ.a + k by rw [hca]; omega,
    C.circ.wv_gate _ (by rw [hcl]; exact hkg)]
  have hin : ∀ v, (if (if v < C.circ.a + k then C.wmap j v else C.a + j * C.gN + (k + 2)) <
      C.triple.a + (j * C.gN + (k + 2)) then
        C.triple.wv c (if v < C.circ.a + k then C.wmap j v else C.a + j * C.gN + (k + 2))
      else false) = (if v < C.circ.a + k then C.circ.wv (C.inp c j) v else false) := by
    intro v
    by_cases hv : v < C.circ.a + k
    · have hv' : v < C.a + (k + 2) := by rw [hca] at hv; omega
      have hlt := C.wmap_lt (j := j) hv' hn
      simp only [hv, ↓reduceIte, hTa, show C.wmap j v < C.a + (j * C.gN + (k + 2)) by omega]
      exact ih v (by rw [hca] at hv; omega)
    · simp only [hv, ↓reduceIte, hTa,
        show ¬ (C.a + j * C.gN + (k + 2) < C.a + (j * C.gN + (k + 2))) by omega]
  rw [hin, hin]
  rfl

theorem triple_ix (c : ℕ → Bool) (j : Fin 3) : C.triple.ix c j = C.ix c j := by
  funext k
  exact C.wv_triple c j.isLt (C.idx k)

theorem triple_sg (c : ℕ → Bool) (j : Fin 3) : C.triple.sg c j = C.sg c j :=
  C.wv_triple c j.isLt C.sgn

/-- **Three parallel evaluations: correctness.** Both encodings have the same satisfiability. -/
theorem triple_sat : C.triple.Sat ↔ C.Sat := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, fun c => ?_⟩
    obtain ⟨j, hj⟩ := hα c
    exact ⟨j, by rw [← C.triple_ix, ← C.triple_sg]; exact hj⟩
  · rintro ⟨α, hα⟩
    refine ⟨α, fun c => ?_⟩
    obtain ⟨j, hj⟩ := hα c
    exact ⟨j, by rw [C.triple_ix, C.triple_sg]; exact hj⟩

/-- **Three parallel evaluations: size.** -/
theorem triple_size : C.triple.m = C.m ∧ C.triple.a = C.a ∧
    C.triple.gates.length = 3 * (C.gates.length + 2) :=
  ⟨rfl, rfl, C.triple_gates_length⟩

end SuccPos

end CF

end OpenProblems
