import OpenProblems.DescGraph.Graph
import Mathlib.Tactic.IntervalCases

/-!
# 014: small circuits give short descriptions

*Graph description complexity*, Theorem `graph:thm:circuit`: if the adjacency function of a graph
`G` on `n` vertices, on binary vertex indices, has a Boolean circuit of size `s` with bounded
fan-in, then `C_FO(G) = O(n log n + s)`.

**Circuits** (`Circuit k D s`). A circuit has `k` inputs and `s` gates. Wires `0, …, k - 1` are
the inputs and wire `k + g` is the output of gate `g`. Gate `g` reads `D` wires, all with smaller
indices, and applies an arbitrary Boolean function `fn g : (Fin D → Bool) → Bool`; so every gate
basis of fan-in at most `D` is covered, and the size is the number of gates. The output is one
wire. The adjacency function of a binary relation `E` on `Fin n` is computed on `m`-bit indices
if `C.eval (pairInput m i i') = true ↔ E i i'` for all `i, i' < n`, where `pairInput m i i'` lists
the low `m` bits of `i` and then those of `i'`.

**The sentence** (`circSentence`). Following the proof in the manuscript, it names the vertices
`a₀, …, a_{n-1}` with the naming of `OpenProblems.DescGraph.Upper` (cover and bit-partition
distinctness, `named_defines`) and uses `a₀, a₁` as truth values. For the coordinates `x, y` it
quantifies one variable per wire (`circFml`):
* the input wire of bit `j` of `x` equals `a₁` exactly if `x` is a name with bit `j` set, and it
  is `a₀` or `a₁` (`bitOK`, size `O(n)` per bit);
* every gate's truth table is enforced: for each input pattern `v`, some input wire differs from
  `a_v` or the output wire equals `a_{fn v}` (`gateOK`, size `2^D(2D + 5) + 2` per gate);
* the output wire equals `a₁`.

**Result** (`circuit_upper`): for `n ≥ 2` the sentence defines `(Fin n, E)` up to isomorphism
among all structures with a non-empty domain and has size at most
`(⌊log₂ n⌋ + 1)(2n + 7) + 2m(8n + 30) + 3n + 31 + circConst D · s`, where
`circConst D = 2(2^D(2D + 5) + 4)`. With `m ≤ ⌊log₂ n⌋ + 1` bits (enough for the indices below
`n`), this is at most `72 n (⌊log₂ n⌋ + 1) + circConst D · s` (`descAll_le_circuit_log`). For
`n ≤ 1` there is a defining sentence of size at most `129` (`small_upper`).

**Consequence** (`circuit_lower_family`): if graphs `G_k` on `2^k` vertices satisfy
`C_FO(G_k) ≥ (c/d) · 4^k / k` with `c ≥ 1` for all large `k`, then every family of circuits with
`2k` inputs and fan-in `D` computing their adjacency functions has
`s_k ≥ (c / (2 d circConst D)) · 4^k / k` for `k ≥ max(k₁, 476d + 10)`: a circuit lower bound
`Ω(2^{2k}/k)` at input length `2k`. For odd input lengths the manuscript ignores the final bit and
restricts circuits: fixing the last input of a circuit costs one gate (`Circuit.restrict`,
`Circuit.eval_restrict`), so circuits with `2k + 1` inputs that ignore the last one satisfy the
same bound with `s_k + 1` (`circuit_lower_family_odd`). That graphs constructed in polynomial time
give a language in `E = DTIME(2^{O(m)})` is a statement about running times and is not formalized.
-/

namespace OpenProblems

open Dissertation FO

namespace DescGraph

/-! ### Circuits -/

/-- A Boolean circuit with `k` inputs and `s` gates of fan-in `D`. Wire `w < k` is input `w` and
wire `k + g` is the output of gate `g`, which applies `fn g` to the wires `arg g 0, …,
arg g (D - 1)`, all below `k + g`. The output of the circuit is the wire `out`. -/
structure Circuit (k D s : ℕ) where
  /-- The wires read by each gate. -/
  arg : Fin s → Fin D → ℕ
  arg_lt : ∀ g j, arg g j < k + g
  /-- The Boolean function of each gate. -/
  fn : Fin s → (Fin D → Bool) → Bool
  /-- The output wire. -/
  out : ℕ
  out_lt : out < k + s

namespace Circuit

variable {k D s : ℕ}

/-- The value of wire `w` on the input `x`. -/
def wire (C : Circuit k D s) (x : Fin k → Bool) (w : ℕ) : Bool :=
  if h : w < k then x ⟨w, h⟩
  else if h' : w - k < s then
    C.fn ⟨w - k, h'⟩ fun j => C.wire x (C.arg ⟨w - k, h'⟩ j)
  else false
termination_by w
decreasing_by
  have := C.arg_lt ⟨w - k, h'⟩ j
  simp only at this
  omega

/-- The output of the circuit on the input `x`. -/
def eval (C : Circuit k D s) (x : Fin k → Bool) : Bool := C.wire x C.out

theorem wire_lt (C : Circuit k D s) (x : Fin k → Bool) {w : ℕ} (h : w < k) :
    C.wire x w = x ⟨w, h⟩ := by
  rw [wire, dite_eq_left h]

theorem wire_gate (C : Circuit k D s) (x : Fin k → Bool) (g : Fin s) :
    C.wire x (k + g) = C.fn g fun j => C.wire x (C.arg g j) := by
  have hg : k + (g : ℕ) - k < s := by simp
  rw [wire, dite_eq_right (by omega), dite_eq_left hg]
  have key : ∀ g' : Fin s, g' = g →
      (C.fn g' fun j => C.wire x (C.arg g' j)) = C.fn g fun j => C.wire x (C.arg g j) := by
    rintro _ rfl
    rfl
  exact key _ (Fin.ext (by simp))

end Circuit

/-- The input of the adjacency function: the low `m` bits of `i`, then those of `i'`. -/
def pairInput (m i i' : ℕ) : Fin (2 * m) → Bool :=
  fun w => if (w : ℕ) < m then Nat.testBit i w else Nat.testBit i' (w - m)

/-- The binary relation `E` as a structure over the graph vocabulary. -/
def binInterp {n : ℕ} (E : Fin n → Fin n → Prop) : graphVoc.Interp (Fin n) :=
  fun _ v => E (v 0) (v 1)

theorem gInterp_eq_binInterp {n : ℕ} (G : SimpleGraph (Fin n)) : gInterp G = binInterp G.Adj :=
  rfl

/-! ### The formula -/

variable {τ : Vocab} {D s : ℕ}

/-- The name `a₁` for `true` and `a₀` for `false`. -/
def bname (b : Bool) : ℕ := if b then 1 else 0

theorem bname_lt_two (b : Bool) : bname b < 2 := by
  cases b <;> simp [bname]

/-- The wire variable `u` holds bit `j` of the index of the coordinate `c`:
`(u ≠ a₁ ∨ ⋁_{bit j of i is 1} c = a_i) ∧ (u = a₁ ∨ ⋀_{bit j of i is 1} c ≠ a_i) ∧
(u = a₀ ∨ u = a₁)`. -/
noncomputable def bitOK (n u c j : ℕ) : Fml τ :=
  .and (.or (.neq u 1) (orF (bitNames n j true) fun i => .eq c i))
    (.and (.or (.eq u 1) (andF (bitNames n j true) fun i => .neq c i))
      (.or (.eq u 0) (.eq u 1)))

/-- The truth table of gate `g`, with wire `w` held by the variable `base + w`: for every input
pattern `v`, some input wire differs from `a_v` or the output wire equals `a_{fn v}`. -/
noncomputable def gateOK {k : ℕ} (base : ℕ) (C : Circuit k D s) (g : Fin s) : Fml τ :=
  andF Finset.univ fun v : Fin D → Bool =>
    .or (orF Finset.univ fun j : Fin D => .neq (base + C.arg g j) (bname (v j)))
      (.eq (base + (k + g)) (bname (C.fn g v)))

/-- The input wires hold the bits of the indices of the coordinates `x = n` and `y = n + 1`. -/
noncomputable def bitsFml (n m : ℕ) : Fml τ :=
  andF Finset.univ fun w : Fin (2 * m) =>
    bitOK n (n + 2 + w) (if (w : ℕ) < m then n else n + 1) (if (w : ℕ) < m then w else w - m)

/-- All gates respect their truth tables. -/
noncomputable def gatesFml (n m : ℕ) (C : Circuit (2 * m) D s) : Fml τ :=
  andF Finset.univ fun g : Fin s => gateOK (n + 2) C g

/-- The body of the circuit formula: inputs, gates, and output `a₁`. -/
noncomputable def circBody (n m : ℕ) (C : Circuit (2 * m) D s) : Fml τ :=
  .and (bitsFml n m) (.and (gatesFml n m C) (.eq (n + 2 + C.out) 1))

/-- `∃ wires (circBody)`: the circuit accepts the indices of the coordinates `x, y`. -/
noncomputable def circFml (n m : ℕ) (C : Circuit (2 * m) D s) : Fml τ :=
  exs (n + 2) (2 * m + s) (circBody n m C)

/-- The defining sentence built from the circuit. -/
noncomputable def circSentence (n m : ℕ) (C : Circuit (2 * m) D s) : Fml graphVoc :=
  named n fun _ => circFml n m C

/-! ### Semantics -/

section Semantics

variable {B : Type} {J : τ.Interp B}

theorem bname_eq_iff {t : ℕ → B} (h01 : t 0 ≠ t 1) {b b' : Bool} :
    t (bname b) = t (bname b') ↔ b = b' := by
  cases b <;> cases b' <;> simp [bname, h01, Ne.symm h01]

theorem holds_bitOK {n u c j : ℕ} {e : Fin n → B} (he : Function.Injective e) {t : ℕ → B}
    (ht : ∀ i : Fin n, t i = e i) {i₀ : Fin n} (hc : t c = e i₀) (h01 : t 0 ≠ t 1) :
    (bitOK n u c j : Fml τ).Holds J t ↔ t u = t (bname (Nat.testBit i₀ j)) := by
  have hor : (∃ i ∈ bitNames n j true, t c = t i) ↔ Nat.testBit i₀ j = true := by
    constructor
    · rintro ⟨i, hi, h⟩
      rw [hc, ht] at h
      have := he h
      subst this
      simpa [bitNames] using hi
    · intro h
      exact ⟨i₀, by simp [bitNames, h], by rw [hc, ht]⟩
  have hand : (∀ i ∈ bitNames n j true, t c ≠ t i) ↔ ¬ Nat.testBit i₀ j = true := by
    rw [← hor]
    push Not
    rfl
  simp only [bitOK, Fml.Holds, holds_orF, holds_andF]
  rw [hor, hand]
  cases hb : Nat.testBit i₀ j
  · show _ ↔ t u = t 0
    constructor
    · rintro ⟨h1, -, h3⟩
      rcases h1 with h1 | h1
      · rcases h3 with h3 | h3
        · exact h3
        · exact absurd h3 h1
      · exact absurd h1 (by simp)
    · intro h
      exact ⟨Or.inl (by rw [h]; exact h01), Or.inr (by simp), Or.inl h⟩
  · show _ ↔ t u = t 1
    constructor
    · rintro ⟨-, h2, -⟩
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd rfl h2
    · intro h
      exact ⟨Or.inr rfl, Or.inl h, Or.inr h⟩

theorem holds_gateOK {k base : ℕ} (C : Circuit k D s) (g : Fin s) {t : ℕ → B} (h01 : t 0 ≠ t 1)
    (vals : Fin D → Bool) (hin : ∀ j, t (base + C.arg g j) = t (bname (vals j))) :
    (gateOK base C g : Fml τ).Holds J t ↔ t (base + (k + g)) = t (bname (C.fn g vals)) := by
  simp only [gateOK, holds_andF, Finset.mem_univ, true_implies, Fml.Holds, holds_orF, true_and]
  constructor
  · intro h
    rcases h vals with ⟨j, hj⟩ | h
    · exact absurd (hin j) hj
    · exact h
  · intro h v
    by_cases hv : v = vals
    · subst hv
      exact Or.inr h
    · left
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
      refine ⟨j, ?_⟩
      rw [hin j]
      intro h'
      exact hj ((bname_eq_iff h01).1 h').symm

/-- Under the input and gate constraints every wire variable holds the value of its wire. -/
theorem wire_values {n m : ℕ} (C : Circuit (2 * m) D s) {e : Fin n → B}
    (he : Function.Injective e) {t : ℕ → B} (ht : ∀ i : Fin n, t i = e i) {i₀ i₁ : Fin n}
    (h0 : t n = e i₀) (h1 : t (n + 1) = e i₁) (h01 : t 0 ≠ t 1)
    (hbits : (bitsFml n m : Fml τ).Holds J t) (hgates : (gatesFml n m C : Fml τ).Holds J t) :
    ∀ w, w < 2 * m + s → t (n + 2 + w) = t (bname (C.wire (pairInput m i₀ i₁) w)) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwk : w < 2 * m
    · have hb := (holds_andF.1 hbits) ⟨w, hwk⟩ (Finset.mem_univ _)
      rw [C.wire_lt _ hwk]
      simp only [pairInput]
      by_cases hwm : w < m
      · simp only [hwm, ite_true] at hb ⊢
        exact (holds_bitOK he ht h0 h01).1 hb
      · simp only [hwm, ite_false] at hb ⊢
        exact (holds_bitOK he ht h1 h01).1 hb
    · obtain ⟨g, rfl⟩ : ∃ g : ℕ, w = 2 * m + g := ⟨w - 2 * m, by omega⟩
      have hg : g < s := by omega
      have hgate := (holds_andF.1 hgates) ⟨g, hg⟩ (Finset.mem_univ _)
      have hin : ∀ j, t (n + 2 + C.arg ⟨g, hg⟩ j) =
          t (bname (C.wire (pairInput m i₀ i₁) (C.arg ⟨g, hg⟩ j))) := by
        intro j
        have := C.arg_lt ⟨g, hg⟩ j
        exact ih _ (by simpa using this) (by simp at this; omega)
      have := (holds_gateOK C ⟨g, hg⟩ h01 _ hin).1 hgate
      have hw : C.wire (pairInput m i₀ i₁) (2 * m + g) =
          C.fn ⟨g, hg⟩ fun j => C.wire (pairInput m i₀ i₁) (C.arg ⟨g, hg⟩ j) :=
        C.wire_gate _ ⟨g, hg⟩
      rw [hw]
      simpa using this

theorem holds_circFml {n m : ℕ} (hn : 2 ≤ n) (C : Circuit (2 * m) D s) {e : Fin n → B}
    (he : Function.Injective e) {t : ℕ → B} (ht : ∀ i : Fin n, t i = e i) (i₀ i₁ : Fin n)
    (h0 : t n = e i₀) (h1 : t (n + 1) = e i₁) :
    (circFml n m C : Fml τ).Holds J t ↔ C.eval (pairInput m i₀ i₁) = true := by
  have h01 : t 0 ≠ t 1 := by
    have e0 := ht ⟨0, by omega⟩
    have e1 := ht ⟨1, by omega⟩
    simp only at e0 e1
    rw [e0, e1]
    intro h
    have := he h
    simp [Fin.ext_iff] at this
  set x := pairInput m i₀ i₁ with hx
  rw [circFml, holds_exs]
  constructor
  · rintro ⟨t', ht', hbody⟩
    have hlow : ∀ z, z < n + 2 → t' z = t z := fun z hz => ht' z (Or.inl hz)
    have ht'n : ∀ i : Fin n, t' i = e i := fun i => by rw [hlow i (by omega), ht]
    have h0' : t' n = e i₀ := by rw [hlow n (by omega), h0]
    have h1' : t' (n + 1) = e i₁ := by rw [hlow (n + 1) (by omega), h1]
    have h01' : t' 0 ≠ t' 1 := by rw [hlow 0 (by omega), hlow 1 (by omega)]; exact h01
    simp only [circBody, Fml.Holds] at hbody
    obtain ⟨hbits, hgates, hout⟩ := hbody
    have hv := wire_values C he ht'n h0' h1' h01' hbits hgates C.out C.out_lt
    rw [hout] at hv
    have : t' (bname true) = t' (bname (C.wire x C.out)) := by simpa [bname] using hv
    exact ((bname_eq_iff h01').1 this).symm
  · intro hacc
    let t' : ℕ → B := fun z =>
      if n + 2 ≤ z ∧ z < n + 2 + (2 * m + s) then t (bname (C.wire x (z - (n + 2)))) else t z
    have ht'1 : ∀ z, (z < n + 2 ∨ n + 2 + (2 * m + s) ≤ z) → t' z = t z := by
      intro z hz
      simp only [t']
      rw [ite_eq_right (by omega)]
    have ht'2 : ∀ w, w < 2 * m + s → t' (n + 2 + w) = t (bname (C.wire x w)) := by
      intro w hw
      simp only [t']
      rw [ite_eq_left (by omega)]
      congr 3
      omega
    have hlow : ∀ z, z < n + 2 → t' z = t z := fun z hz => ht'1 z (Or.inl hz)
    have hname : ∀ b : Bool, t' (bname b) = t (bname b) := fun b =>
      hlow _ (by have := bname_lt_two b; omega)
    have ht'n : ∀ i : Fin n, t' i = e i := fun i => by rw [hlow i (by omega), ht]
    have h0' : t' n = e i₀ := by rw [hlow n (by omega), h0]
    have h1' : t' (n + 1) = e i₁ := by rw [hlow (n + 1) (by omega), h1]
    have h01' : t' 0 ≠ t' 1 := by rw [hlow 0 (by omega), hlow 1 (by omega)]; exact h01
    refine ⟨t', ht'1, ?_⟩
    simp only [circBody, Fml.Holds]
    refine ⟨?_, ?_, ?_⟩
    · rw [bitsFml, holds_andF]
      intro w _
      have hw : (w : ℕ) < 2 * m + s := by omega
      by_cases hwm : (w : ℕ) < m
      · simp only [hwm, ite_true]
        rw [holds_bitOK he ht'n h0' h01', ht'2 w hw, hname, C.wire_lt _ w.isLt]
        simp [hx, pairInput, hwm]
      · simp only [hwm, ite_false]
        rw [holds_bitOK he ht'n h1' h01', ht'2 w hw, hname, C.wire_lt _ w.isLt]
        simp [hx, pairInput, hwm]
    · rw [gatesFml, holds_andF]
      intro g _
      have hin : ∀ j, t' (n + 2 + C.arg g j) = t' (bname (C.wire x (C.arg g j))) := by
        intro j
        have := C.arg_lt g j
        rw [ht'2 _ (by omega), hname]
      rw [holds_gateOK C g h01' _ hin, ht'2 _ (by omega), hname, C.wire_gate]
    · rw [ht'2 _ C.out_lt, hlow 1 (by omega)]
      have : C.wire x C.out = true := hacc
      rw [this]
      rfl

end Semantics

theorem free_bitOK {n u c j z : ℕ} (h : (bitOK n u c j : Fml τ).Free z) :
    z = u ∨ z = c ∨ z < n ∨ z ≤ 1 := by
  simp only [bitOK, Fml.Free] at h
  rcases h with (h | h) | (h | h) | h
  · omega
  · obtain ⟨i, -, h⟩ := free_orF h
    simp only [Fml.Free] at h
    have := i.isLt
    omega
  · omega
  · obtain ⟨i, -, h⟩ := free_andF h
    simp only [Fml.Free] at h
    have := i.isLt
    omega
  · omega

theorem free_circBody {n m z : ℕ} (C : Circuit (2 * m) D s)
    (h : (circBody n m C : Fml τ).Free z) : z < n + 2 + (2 * m + s) := by
  simp only [circBody, Fml.Free] at h
  rcases h with h | h | h
  · obtain ⟨w, -, h⟩ := free_andF h
    have := w.isLt
    rcases free_bitOK h with h | h | h | h
    · omega
    · split_ifs at h <;> omega
    · omega
    · omega
  · obtain ⟨g, -, h⟩ := free_andF h
    obtain ⟨v, -, h⟩ := free_andF h
    simp only [Fml.Free] at h
    rcases h with h | h
    · obtain ⟨j, -, h⟩ := free_orF h
      simp only [Fml.Free] at h
      have := C.arg_lt g j
      have := g.isLt
      have := bname_lt_two (v j)
      omega
    · have := g.isLt
      have := bname_lt_two (C.fn g v)
      omega
  · have := C.out_lt
    omega

theorem free_circFml {n m z : ℕ} (C : Circuit (2 * m) D s) (h : (circFml n m C : Fml τ).Free z) :
    z < n + 2 := by
  obtain ⟨hz, h⟩ := free_exs _ _ _ _ h
  have := free_circBody C h
  omega

/-! ### Size -/

theorem size_bitOK_le (n u c j : ℕ) : (bitOK n u c j : Fml τ).size ≤ 4 * n + 13 := by
  have hc : (bitNames n j true).card ≤ n := by
    calc (bitNames n j true).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  simp only [bitOK, Fml.size]
  rw [size_orF_const _ _ (c := 1) (fun _ _ => rfl), size_andF_const _ _ (c := 1) (fun _ _ => rfl)]
  omega

theorem size_gateOK {k : ℕ} (base : ℕ) (C : Circuit k D s) (g : Fin s) :
    (gateOK base C g : Fml τ).size = 2 ^ D * (2 * D + 5) + 2 := by
  rw [gateOK, size_andF_const _ _ (c := 2 * D + 4)]
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · intro v _
    simp only [Fml.size]
    rw [size_orF_const _ _ (c := 1) (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
    ring

theorem size_circFml_le (n m : ℕ) (C : Circuit (2 * m) D s) :
    (circFml n m C : Fml τ).size ≤
      2 * m * (4 * n + 14) + s * (2 ^ D * (2 * D + 5) + 3) + 2 * m + s + 7 := by
  have hbits : (bitsFml n m : Fml τ).size ≤ 2 * m * (4 * n + 14) + 2 := by
    rw [bitsFml, size_andF]
    calc ∑ w : Fin (2 * m), ((bitOK n (n + 2 + w) (if (w : ℕ) < m then n else n + 1)
          (if (w : ℕ) < m then w else w - m) : Fml τ).size + 1) + 2
        ≤ ∑ _w : Fin (2 * m), (4 * n + 14) + 2 := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun w _ => ?_) 2
          have := size_bitOK_le (τ := τ) n (n + 2 + w) (if (w : ℕ) < m then n else n + 1)
            (if (w : ℕ) < m then w else w - m)
          omega
      _ = 2 * m * (4 * n + 14) + 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hgates : (gatesFml n m C : Fml τ).size = s * (2 ^ D * (2 * D + 5) + 3) + 2 := by
    rw [gatesFml, size_andF_const _ _ (c := 2 ^ D * (2 * D + 5) + 2)
      (fun g _ => size_gateOK _ C g), Finset.card_univ, Fintype.card_fin]
  rw [circFml, size_exs, circBody]
  simp only [Fml.size]
  omega

/-- The constant of the gates: `2(2^D(2D + 5) + 4)`. -/
def circConst (D : ℕ) : ℕ := 2 * (2 ^ D * (2 * D + 5) + 4)

/-- **`graph:thm:circuit`.** Let `E` be a binary relation on `Fin n`, `n ≥ 2`, and let `C` be a
circuit with `2m` inputs, fan-in `D` and `s` gates computing its adjacency function on `m`-bit
indices. Then `circSentence n m C` defines `(Fin n, E)` up to isomorphism among all structures
with a non-empty domain, and its size is at most
`(⌊log₂ n⌋ + 1)(2n + 7) + 2m(8n + 30) + 3n + 31 + circConst D · s`. -/
theorem circuit_upper {n m : ℕ} (hn : 2 ≤ n) (E : Fin n → Fin n → Prop)
    (C : Circuit (2 * m) D s) (hC : ∀ i i' : Fin n, C.eval (pairInput m i i') = true ↔ E i i') :
    DefinesAmongAll (circSentence n m C) (binInterp E) ∧
      (circSentence n m C).size ≤
        (Nat.log 2 n + 1) * (2 * n + 7) + 2 * m * (8 * n + 30) + 3 * n + 31 + circConst D * s := by
  constructor
  · apply named_defines
    · intro R z h
      have := free_circFml C h
      simpa using this
    · intro B J e he R t ī ht htx
      have h0 : t n = e (ī 0) := by simpa using htx 0
      have h1 : t (n + 1) = e (ī 1) := by simpa using htx 1
      rw [holds_circFml hn C he ht (ī 0) (ī 1) h0 h1, hC]
      rfl
  · rw [circSentence, size_named (τ := graphVoc)]
    have h := size_circFml_le (τ := graphVoc) n m C
    simp only [Finset.univ_unique, Finset.sum_singleton]
    unfold circConst
    nlinarith

/-- `C_FO(G) = O(n log n + s)`: the description complexity of `(Fin n, E)` is at most
`(⌊log₂ n⌋ + 1)(2n + 7) + 2m(8n + 30) + 3n + 31 + circConst D · s`. -/
theorem descAll_le_circuit {n m : ℕ} (hn : 2 ≤ n) (E : Fin n → Fin n → Prop)
    (C : Circuit (2 * m) D s) (hC : ∀ i i' : Fin n, C.eval (pairInput m i i') = true ↔ E i i') :
    descAll (binInterp E) ≤
      (Nat.log 2 n + 1) * (2 * n + 7) + 2 * m * (8 * n + 30) + 3 * n + 31 + circConst D * s :=
  le_trans (descAll_le (circuit_upper hn E C hC).1) (circuit_upper hn E C hC).2

/-- With at most `⌊log₂ n⌋ + 1` bits per index: `C_FO ≤ 72 n (⌊log₂ n⌋ + 1) + circConst D · s`. -/
theorem descAll_le_circuit_log {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ Nat.log 2 n + 1)
    (E : Fin n → Fin n → Prop) (C : Circuit (2 * m) D s)
    (hC : ∀ i i' : Fin n, C.eval (pairInput m i i') = true ↔ E i i') :
    descAll (binInterp E) ≤ 72 * n * (Nat.log 2 n + 1) + circConst D * s := by
  refine le_trans (descAll_le_circuit hn E C hC) ?_
  set ℓ := Nat.log 2 n
  have h1 : 2 * m * (8 * n + 30) ≤ 2 * (ℓ + 1) * (8 * n + 30) := by gcongr
  have h2 : 3 * n + 31 ≤ (3 * n + 31) * (ℓ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

/-- The case `n ≤ 1` of the theorem: a defining sentence of size at most `129`. -/
theorem small_upper {n : ℕ} (hn : n ≤ 1) (I : graphVoc.Interp (Fin n)) :
    ∃ φ : Fml graphVoc, DefinesAmongAll φ I ∧ φ.size ≤ 129 := by
  refine ⟨descSentence n I, descSentence_defines I, ?_⟩
  have hlog : Nat.log 2 n = 0 := Nat.log_of_lt (by omega)
  have hb : bsize n = 1 := by
    unfold bsize
    rw [hlog]
    norm_num
  have hrel : relFml n I default = blockFml n 1 2 (I default) := by
    unfold relFml
    rw [ite_eq_left (le_refl 2), hb]
  have hsz := size_blockFml_le (τ := graphVoc) (n := n) (b := 1) (k := 2) (by norm_num)
    (by norm_num) (I default)
  show (named n (relFml n I)).size ≤ 129
  rw [size_named (τ := graphVoc)]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [hrel, hlog]
  interval_cases n <;> simp at hsz ⊢ <;> omega

/-! ### Circuit lower bounds from description lower bounds -/

theorem cube_le_two_pow {k : ℕ} (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have h2 : 10 * k ^ 2 ≤ k ^ 3 := by
        calc 10 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
          _ = k ^ 3 := by ring
      have h3 : 10 * k ≤ k ^ 2 := by nlinarith
      nlinarith
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := h1
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

/-- **The consequence of `graph:thm:circuit`, for one `k`.** Let `G` be a simple graph on `2^k`
vertices with `c · 4^k ≤ d · k · C_FO(G)`, `c ≥ 1`, and `k ≥ 476 d + 10`. Every circuit with `2k`
inputs, fan-in `D` and `s` gates computing the adjacency function of `G` on `k`-bit indices has
`c · 4^k ≤ 2 d · circConst D · k · s`. -/
theorem circuit_lower_at {c d k : ℕ} (hc : 0 < c) (hk : 476 * d + 10 ≤ k)
    (G : SimpleGraph (Fin (2 ^ k))) (hG : c * 4 ^ k ≤ d * k * descAll (gInterp G))
    (C : Circuit (2 * k) D s)
    (hC : ∀ i i' : Fin (2 ^ k), C.eval (pairInput k i i') = true ↔ G.Adj i i') :
    c * 4 ^ k ≤ 2 * d * circConst D * k * s := by
  have hn : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
  have hdesc := descAll_le_circuit hn G.Adj C hC
  rw [hlog, ← gInterp_eq_binInterp] at hdesc
  set N := 2 ^ k with hN
  set A := (k + 1) * (2 * N + 7) + 2 * k * (8 * N + 30) + 3 * N + 31 with hA
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hAle : A ≤ 119 * (k + 1) * N := by
    rw [hA]
    nlinarith
  have h4 : 4 ^ k = N * N := by
    rw [hN, ← mul_pow]
    norm_num
  have hcube := cube_le_two_pow (k := k) (by omega)
  have hkk : 238 * d * k * (k + 1) ≤ N := by
    have : 238 * d * k * (k + 1) ≤ k ^ 3 := by
      have hk3 : 476 * d ≤ k := by omega
      calc 238 * d * k * (k + 1) ≤ 238 * d * k * (2 * k) := by
            apply Nat.mul_le_mul_left; omega
        _ = 476 * d * k * k := by ring
        _ ≤ k * k * k := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact hk3
        _ = k ^ 3 := by ring
    omega
  have hdA : 2 * (d * k * A) ≤ c * 4 ^ k := by
    rw [h4]
    calc 2 * (d * k * A) ≤ 2 * (d * k * (119 * (k + 1) * N)) := by gcongr
      _ = 238 * d * k * (k + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right _ hkk
      _ ≤ c * (N * N) := Nat.le_mul_of_pos_left _ hc
  have h2 : c * 4 ^ k ≤ d * k * (A + circConst D * s) :=
    le_trans hG (Nat.mul_le_mul_left _ hdesc)
  have h3 : d * k * (A + circConst D * s) = d * k * A + d * k * (circConst D * s) := by ring
  rw [h3] at h2
  have : c * 4 ^ k ≤ 2 * (d * k * (circConst D * s)) := by omega
  calc c * 4 ^ k ≤ 2 * (d * k * (circConst D * s)) := this
    _ = 2 * d * circConst D * k * s := by ring

/-- **The consequence of `graph:thm:circuit`, even input lengths.** Let `G_k` be simple graphs on
`2^k` vertices with `c · 4^k ≤ d · k · C_FO(G_k)` for `k ≥ k₁`, where `c ≥ 1`, and let `C_k` be
circuits with `2k` inputs, fan-in `D` and `s_k` gates computing the adjacency functions of `G_k` on
`k`-bit indices. Then `c · 4^k ≤ 2 d · circConst D · k · s_k` for all `k ≥ max(k₁, 476 d + 10)`:
at input length `2k` the circuits have at least `(c / (2 d circConst D)) · 4^k / k` gates. -/
theorem circuit_lower_family {c d k₁ : ℕ} (hc : 0 < c) (G : ∀ k, SimpleGraph (Fin (2 ^ k)))
    (hG : ∀ k, k₁ ≤ k → c * 4 ^ k ≤ d * k * descAll (gInterp (G k))) (s : ℕ → ℕ)
    (C : ∀ k, Circuit (2 * k) D (s k))
    (hC : ∀ k (i i' : Fin (2 ^ k)), (C k).eval (pairInput k i i') = true ↔ (G k).Adj i i') :
    ∀ k, max k₁ (476 * d + 10) ≤ k → c * 4 ^ k ≤ 2 * d * circConst D * k * s k := fun k hk =>
  circuit_lower_at hc (le_of_max_le_right hk) (G k) (hG k (le_of_max_le_left hk)) (C k) (hC k)

/-! ### Odd input lengths: restriction -/

namespace Circuit

variable {k : ℕ}

theorem wire_ge (C : Circuit k D s) (x : Fin k → Bool) {w : ℕ} (h : k + s ≤ w) :
    C.wire x w = false := by
  rw [wire, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- **Restriction.** The circuit obtained from `C` by fixing its last input to `false`. Gate `0`
is the constant `false` and occupies the wire of the dropped input; gate `g + 1` is the old gate
`g`. All wire indices are unchanged, and the size grows by one. -/
def restrict (C : Circuit (k + 1) D s) (hk : 0 < k) : Circuit k D (s + 1) where
  arg := Fin.cases (fun _ => 0) C.arg
  arg_lt := by
    intro g j
    induction g using Fin.cases with
    | zero => simpa using hk
    | succ g =>
      simp only [Fin.cases_succ, Fin.val_succ]
      have := C.arg_lt g j
      omega
  fn := Fin.cases (fun _ => false) C.fn
  out := C.out
  out_lt := by
    have := C.out_lt
    omega

theorem wire_restrict (C : Circuit (k + 1) D s) (hk : 0 < k) (x : Fin k → Bool) :
    ∀ w, (C.restrict hk).wire x w = C.wire (Fin.snoc x false) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases lt_trichotomy w k with hw | rfl | hw
    · rw [wire_lt _ _ hw, wire_lt _ _ (by omega)]
      have : (⟨w, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨w, hw⟩ := rfl
      rw [this, Fin.snoc_castSucc]
    · have h1 := (C.restrict hk).wire_gate x 0
      simp only [Fin.val_zero, add_zero] at h1
      rw [h1, wire_lt _ _ (Nat.lt_succ_self w)]
      have : (⟨w, Nat.lt_succ_self w⟩ : Fin (w + 1)) = Fin.last w := rfl
      rw [this, Fin.snoc_last]
      rfl
    · by_cases hws : w < k + 1 + s
      · obtain ⟨g, rfl⟩ : ∃ g, w = k + 1 + g := ⟨w - (k + 1), by omega⟩
        have hg : g < s := by omega
        have h1 := (C.restrict hk).wire_gate x (Fin.succ ⟨g, hg⟩)
        have e : k + ((Fin.succ ⟨g, hg⟩ : Fin (s + 1)) : ℕ) = k + 1 + g := by
          simp only [Fin.val_succ]
          omega
        rw [e] at h1
        rw [h1, C.wire_gate _ ⟨g, hg⟩]
        simp only [restrict, Fin.cases_succ]
        congr 1
        funext j
        have := C.arg_lt ⟨g, hg⟩ j
        exact ih _ (by simpa using this)
      · rw [wire_ge _ _ (by omega), wire_ge _ _ (by omega)]

theorem eval_restrict (C : Circuit (k + 1) D s) (hk : 0 < k) (x : Fin k → Bool) :
    (C.restrict hk).eval x = C.eval (Fin.snoc x false) :=
  wire_restrict C hk x C.out

end Circuit

/-- **Odd input lengths.** In the setting of `circuit_lower_at`, every circuit with `2k + 1`
inputs, fan-in `D` and `s` gates that computes the adjacency function of `G` on the first `2k`
inputs and ignores the last one has `c · 4^k ≤ 2 d · circConst D · k · (s + 1)`. -/
theorem circuit_lower_at_odd {c d k : ℕ} (hc : 0 < c) (hk : 476 * d + 10 ≤ k)
    (G : SimpleGraph (Fin (2 ^ k))) (hG : c * 4 ^ k ≤ d * k * descAll (gInterp G))
    (C : Circuit (2 * k + 1) D s)
    (hC : ∀ (i i' : Fin (2 ^ k)) (b : Bool),
      C.eval (Fin.snoc (pairInput k i i') b) = true ↔ G.Adj i i') :
    c * 4 ^ k ≤ 2 * d * circConst D * k * (s + 1) := by
  have hk0 : 0 < 2 * k := by omega
  refine circuit_lower_at hc hk G hG (C.restrict hk0) fun i i' => ?_
  rw [Circuit.eval_restrict]
  exact hC i i' false

/-- **The consequence of `graph:thm:circuit`, odd input lengths.** In the setting of
`circuit_lower_family`, circuits with `2k + 1` inputs that compute the adjacency function of `G_k`
on the first `2k` inputs and ignore the last one have `c · 4^k ≤ 2 d · circConst D · k · (s_k + 1)`
for all `k ≥ max(k₁, 476 d + 10)`. -/
theorem circuit_lower_family_odd {c d k₁ : ℕ} (hc : 0 < c) (G : ∀ k, SimpleGraph (Fin (2 ^ k)))
    (hG : ∀ k, k₁ ≤ k → c * 4 ^ k ≤ d * k * descAll (gInterp (G k))) (s : ℕ → ℕ)
    (C : ∀ k, Circuit (2 * k + 1) D (s k))
    (hC : ∀ k (i i' : Fin (2 ^ k)) (b : Bool),
      (C k).eval (Fin.snoc (pairInput k i i') b) = true ↔ (G k).Adj i i') :
    ∀ k, max k₁ (476 * d + 10) ≤ k → c * 4 ^ k ≤ 2 * d * circConst D * k * (s k + 1) :=
  fun k hk => circuit_lower_at_odd hc (le_of_max_le_right hk) (G k) (hG k (le_of_max_le_left hk))
    (C k) (hC k)

end DescGraph

end OpenProblems
