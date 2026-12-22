import OpenProblems.Monadic.Basic
import Mathlib.Data.Finite.Prod

/-!
# Prenex sentences with a CNF matrix

002, Section "The lower bound", first paragraph: an equality-free monadic prenex sentence
`Q₁x₁ ⋯ Qₖxₖ θ` becomes an equisatisfiable prenex sentence with a CNF matrix,

  `∃u ∃v Q₁x₁ ⋯ Qₖxₖ ∃z₀ ⋯ ∃z_{m-1} (B(u) ∧ ¬B(v) ∧ B(z₀) ∧ ⋀ gate clauses)`,

with one existential variable `z_g` for each gate `g` of `θ` (numbered in preorder, the root is
`0`) and a fresh unary predicate `B` that gives the truth value `B(z_g)` of gate `g`. The two
leading witnesses `u, v` and the unit clauses `B(u)`, `¬B(v)` make both truth values of `B` occur.
A model of the original sentence is doubled to supply them: pulling the unary predicates back along
a surjection preserves equality-free sentences.

Here `B` is the predicate `0` and the original predicate `P` becomes `P + 1`. The variables of the
new sentence are `u = 0`, `v = 1`, `xᵢ = i + 2` and `z_g = k + 2 + g` (`gv k g`).
-/

universe u

namespace OpenProblems

namespace Monadic

/-- A literal: `P(xᵢ)` if `pos`, and `¬P(xᵢ)` otherwise. -/
structure Lit where
  pos : Bool
  P : ℕ
  i : ℕ

variable {A : Type u}

/-- Truth of a literal under the assignment `l`. -/
def Lit.eval (P : ℕ → A → Prop) (l : List A) (L : Lit) : Prop :=
  ∃ a, l[L.i]? = some a ∧ (P L.P a ↔ L.pos = true)

/-- A prenex sentence whose matrix is a conjunction of clauses (lists of literals). -/
structure CSent where
  /-- The quantifier prefix: `true` is `∃`, `false` is `∀`. -/
  pre : List Bool
  /-- The clauses. -/
  cls : List (List Lit)

namespace CSent

/-- Truth in the structure with the unary predicates `P`. -/
def Holds (ψ : CSent) (P : ℕ → A → Prop) : Prop :=
  evalPre ψ.pre (fun l => ∀ D ∈ ψ.cls, ∃ L ∈ D, L.eval P l)

/-- Every variable of every literal is quantified. -/
def Scoped (ψ : CSent) : Prop := ∀ D ∈ ψ.cls, ∀ L ∈ D, L.i < ψ.pre.length

/-- Satisfiability. -/
def Sat (ψ : CSent) : Prop := ∃ (A : Type) (_ : Nonempty A) (P : ℕ → A → Prop), ψ.Holds P

/-- Finite satisfiability. -/
def FinSat (ψ : CSent) : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (_ : Finite A) (P : ℕ → A → Prop), ψ.Holds P

end CSent

/-- The variable of gate `g`, after `u, v, x₀, …, x_{k-1}`. -/
def gv (k g : ℕ) : ℕ := k + 2 + g

/-- The literal `B(xⱼ)`. -/
def posB (j : ℕ) : Lit := ⟨true, 0, j⟩

/-- The literal `¬B(xⱼ)`. -/
def negB (j : ℕ) : Lit := ⟨false, 0, j⟩

/-- The clauses saying that `B(z_g)` is the value of the gate `g` (and recursively of the gates of
the subformulas), when the formula is placed at gate `g`. -/
def gates (k : ℕ) : QF → ℕ → List (List Lit)
  | .atom n i, g => [[negB (gv k g), ⟨true, n + 1, i + 2⟩], [posB (gv k g), ⟨false, n + 1, i + 2⟩]]
  | .neg φ, g =>
      [[posB (gv k g), posB (gv k (g + 1))], [negB (gv k g), negB (gv k (g + 1))]] ++
        gates k φ (g + 1)
  | .conj φ ψ, g =>
      [[negB (gv k g), posB (gv k (g + 1))], [negB (gv k g), posB (gv k (g + 1 + φ.nodes))],
        [posB (gv k g), negB (gv k (g + 1)), negB (gv k (g + 1 + φ.nodes))]] ++
        (gates k φ (g + 1) ++ gates k ψ (g + 1 + φ.nodes))
  | .disj φ ψ, g =>
      [[posB (gv k g), negB (gv k (g + 1))], [posB (gv k g), negB (gv k (g + 1 + φ.nodes))],
        [negB (gv k g), posB (gv k (g + 1)), posB (gv k (g + 1 + φ.nodes))]] ++
        (gates k φ (g + 1) ++ gates k ψ (g + 1 + φ.nodes))

/-- The prenex CNF sentence of 002, Section "The lower bound". -/
def toCNF (φ : PSent) : CSent where
  pre := true :: true :: (φ.pre ++ List.replicate φ.mat.nodes true)
  cls := [posB 0] :: [negB 1] :: [posB (gv φ.pre.length 0)] :: gates φ.pre.length φ.mat 0

/-! ### Truth of the literals -/

/-- `B` holds at the `j`-th value of the assignment. -/
def bt (P : ℕ → A → Prop) (l : List A) (j : ℕ) : Prop := ∃ a, l[j]? = some a ∧ P 0 a

theorem eval_posB {P : ℕ → A → Prop} {l : List A} {j : ℕ} :
    (posB j).eval P l ↔ bt P l j := by
  simp [Lit.eval, posB, bt]

theorem eval_negB {P : ℕ → A → Prop} {l : List A} {j : ℕ} (hj : j < l.length) :
    (negB j).eval P l ↔ ¬ bt P l j := by
  have hc : l[j]? = some l[j] := List.getElem?_eq_getElem hj
  simp [Lit.eval, negB, bt, hc]

theorem eval_lit_shift {P : ℕ → A → Prop} {l x : List A} {b : Bool} {n i : ℕ}
    (hx : l[i + 2]? = x[i]?) :
    (⟨b, n + 1, i + 2⟩ : Lit).eval P l ↔ ∃ a, x[i]? = some a ∧ (P (n + 1) a ↔ b = true) := by
  simp only [Lit.eval, hx]

/-! ### The gate clauses force the gate values -/

theorem gates_sound {P : ℕ → A → Prop} {k : ℕ} {l x : List A}
    (hx : ∀ i, i < k → l[i + 2]? = x[i]?) :
    ∀ {φ : QF} {g : ℕ}, φ.Scoped k → k + 2 + g + φ.nodes ≤ l.length →
      (∀ D ∈ gates k φ g, ∃ L ∈ D, L.eval P l) →
      (bt P l (gv k g) ↔ φ.eval (fun n a => P (n + 1) a) x)
  | .atom n i, g, hs, hlen, hcl => by
      simp only [QF.Scoped] at hs
      simp only [QF.nodes] at hlen
      have hz : gv k g < l.length := by simp only [gv]; omega
      have h1 := hcl [negB (gv k g), ⟨true, n + 1, i + 2⟩] (by simp [gates])
      have h2 := hcl [posB (gv k g), ⟨false, n + 1, i + 2⟩] (by simp [gates])
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left] at h1 h2
      rw [eval_negB hz, eval_lit_shift (hx i hs)] at h1
      rw [eval_posB, eval_lit_shift (hx i hs)] at h2
      simp only [QF.eval]
      have hi : i + 2 < l.length := by omega
      obtain ⟨c, hc⟩ : ∃ c, x[i]? = some c := by
        rw [← hx i hs]; exact ⟨_, List.getElem?_eq_getElem hi⟩
      simp only [hc, Option.some.injEq, exists_eq_left', Bool.true_eq_false, iff_false] at h1 h2 ⊢
      simp only [iff_true] at h1
      tauto
  | .neg φ, g, hs, hlen, hcl => by
      simp only [QF.Scoped] at hs
      simp only [QF.nodes] at hlen
      have hφ := φ.one_le_nodes
      have hz : gv k g < l.length := by simp only [gv]; omega
      have hz' : gv k (g + 1) < l.length := by simp only [gv]; omega
      have h1 := hcl [posB (gv k g), posB (gv k (g + 1))] (by simp [gates])
      have h2 := hcl [negB (gv k g), negB (gv k (g + 1))] (by simp [gates])
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left] at h1 h2
      rw [eval_posB, eval_posB] at h1
      rw [eval_negB hz, eval_negB hz'] at h2
      have ih := gates_sound hx (φ := φ) (g := g + 1) hs (by omega)
        (fun D hD => hcl D (by simp [gates, hD]))
      simp only [QF.eval]
      rw [← ih]
      tauto
  | .conj φ ψ, g, hs, hlen, hcl => by
      simp only [QF.Scoped] at hs
      simp only [QF.nodes] at hlen
      have hφ := φ.one_le_nodes
      have hψ := ψ.one_le_nodes
      have hz : gv k g < l.length := by simp only [gv]; omega
      have hz1 : gv k (g + 1) < l.length := by simp only [gv]; omega
      have hz2 : gv k (g + 1 + φ.nodes) < l.length := by
        have := ψ.one_le_nodes; simp only [gv]; omega
      have h1 := hcl [negB (gv k g), posB (gv k (g + 1))] (by simp [gates])
      have h2 := hcl [negB (gv k g), posB (gv k (g + 1 + φ.nodes))] (by simp [gates])
      have h3 := hcl [posB (gv k g), negB (gv k (g + 1)), negB (gv k (g + 1 + φ.nodes))]
        (by simp [gates])
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left] at h1 h2 h3
      rw [eval_negB hz, eval_posB] at h1 h2
      rw [eval_posB, eval_negB hz1, eval_negB hz2] at h3
      have ih1 := gates_sound hx (φ := φ) (g := g + 1) hs.1 (by omega)
        (fun D hD => hcl D (by simp [gates, hD]))
      have ih2 := gates_sound hx (φ := ψ) (g := g + 1 + φ.nodes) hs.2 (by omega)
        (fun D hD => hcl D (by simp [gates, hD]))
      simp only [QF.eval]
      rw [← ih1, ← ih2]
      tauto
  | .disj φ ψ, g, hs, hlen, hcl => by
      simp only [QF.Scoped] at hs
      simp only [QF.nodes] at hlen
      have hφ := φ.one_le_nodes
      have hψ := ψ.one_le_nodes
      have hz : gv k g < l.length := by simp only [gv]; omega
      have hz1 : gv k (g + 1) < l.length := by simp only [gv]; omega
      have hz2 : gv k (g + 1 + φ.nodes) < l.length := by
        have := ψ.one_le_nodes; simp only [gv]; omega
      have h1 := hcl [posB (gv k g), negB (gv k (g + 1))] (by simp [gates])
      have h2 := hcl [posB (gv k g), negB (gv k (g + 1 + φ.nodes))] (by simp [gates])
      have h3 := hcl [negB (gv k g), posB (gv k (g + 1)), posB (gv k (g + 1 + φ.nodes))]
        (by simp [gates])
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left] at h1 h2 h3
      rw [eval_posB, eval_negB hz1] at h1
      rw [eval_posB, eval_negB hz2] at h2
      rw [eval_negB hz, eval_posB, eval_posB] at h3
      have ih1 := gates_sound hx (φ := φ) (g := g + 1) hs.1 (by omega)
        (fun D hD => hcl D (by simp [gates, hD]))
      have ih2 := gates_sound hx (φ := ψ) (g := g + 1 + φ.nodes) hs.2 (by omega)
        (fun D hD => hcl D (by simp [gates, hD]))
      simp only [QF.eval]
      rw [← ih1, ← ih2]
      tauto

/-! ### Gate values satisfy the gate clauses -/

/-- The value of gate `j` when `φ` is placed at gate `g` and evaluated under `x`. -/
def gateVal (P : ℕ → A → Prop) (x : List A) : QF → ℕ → ℕ → Prop
  | .atom n i, _, _ => (QF.atom n i).eval P x
  | .neg φ, g, j => if j = g then ¬ φ.eval P x else gateVal P x φ (g + 1) j
  | .conj φ ψ, g, j =>
      if j = g then φ.eval P x ∧ ψ.eval P x
      else if j < g + 1 + φ.nodes then gateVal P x φ (g + 1) j
      else gateVal P x ψ (g + 1 + φ.nodes) j
  | .disj φ ψ, g, j =>
      if j = g then φ.eval P x ∨ ψ.eval P x
      else if j < g + 1 + φ.nodes then gateVal P x φ (g + 1) j
      else gateVal P x ψ (g + 1 + φ.nodes) j

theorem gateVal_self {P : ℕ → A → Prop} {x : List A} :
    ∀ (φ : QF) (g : ℕ), gateVal P x φ g g ↔ φ.eval P x
  | .atom n i, g => Iff.rfl
  | .neg φ, g => by simp [gateVal, QF.eval]
  | .conj φ ψ, g => by simp [gateVal, QF.eval]
  | .disj φ ψ, g => by simp [gateVal, QF.eval]

theorem gates_complete {P : ℕ → A → Prop} {k : ℕ} {l x : List A}
    (hx : ∀ i, i < k → l[i + 2]? = x[i]?) :
    ∀ {φ : QF} {g : ℕ}, φ.Scoped k → k + 2 + g + φ.nodes ≤ l.length →
      (∀ j, g ≤ j → j < g + φ.nodes →
        (bt P l (gv k j) ↔ gateVal (fun n a => P (n + 1) a) x φ g j)) →
      ∀ D ∈ gates k φ g, ∃ L ∈ D, L.eval P l
  | .atom n i, g, hs, hlen, hval => by
      simp only [QF.Scoped] at hs
      simp only [QF.nodes] at hlen
      have hz : gv k g < l.length := by simp only [gv]; omega
      have hg := hval g (Nat.le_refl g) (by simp [QF.nodes])
      simp only [gateVal, QF.eval] at hg
      have hi : i + 2 < l.length := by omega
      obtain ⟨c, hc⟩ : ∃ c, x[i]? = some c := by
        rw [← hx i hs]; exact ⟨_, List.getElem?_eq_getElem hi⟩
      simp only [hc, Option.some.injEq, exists_eq_left'] at hg
      intro D hD
      simp only [gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        rw [eval_negB hz, eval_lit_shift (hx i hs)]
        simp only [hc, Option.some.injEq, exists_eq_left', iff_true]
        tauto
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        rw [eval_posB, eval_lit_shift (hx i hs)]
        simp only [hc, Option.some.injEq, exists_eq_left', Bool.false_eq_true, iff_false]
        tauto
  | .neg φ, g, hs, hlen, hval => by
      simp only [QF.Scoped] at hs
      simp only [QF.nodes] at hlen
      have hφ := φ.one_le_nodes
      have hz : gv k g < l.length := by simp only [gv]; omega
      have hz' : gv k (g + 1) < l.length := by simp only [gv]; omega
      have h0 := hval g (Nat.le_refl g) (by simp only [QF.nodes]; omega)
      have h1 := hval (g + 1) (by omega) (by simp only [QF.nodes]; omega)
      simp only [gateVal, if_true] at h0
      simp only [gateVal, show g + 1 ≠ g by omega, if_false, gateVal_self] at h1
      intro D hD
      simp only [gates, List.cons_append, List.mem_cons, List.nil_append] at hD
      rcases hD with rfl | rfl | hD
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        rw [eval_posB, eval_posB]
        tauto
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        rw [eval_negB hz, eval_negB hz']
        tauto
      · refine gates_complete hx (φ := φ) (g := g + 1) hs (by omega) (fun j hj hj' => ?_) D hD
        rw [hval j (by omega) (by simp only [QF.nodes]; omega)]
        simp only [gateVal, show j ≠ g by omega, if_false]
  | .conj φ ψ, g, hs, hlen, hval => by
      simp only [QF.Scoped] at hs
      simp only [QF.nodes] at hlen
      have hψ := ψ.one_le_nodes
      have hφ := φ.one_le_nodes
      have hz : gv k g < l.length := by simp only [gv]; omega
      have hz1 : gv k (g + 1) < l.length := by simp only [gv]; omega
      have hz2 : gv k (g + 1 + φ.nodes) < l.length := by simp only [gv]; omega
      have h0 := hval g (Nat.le_refl g) (by simp only [QF.nodes]; omega)
      have h1 := hval (g + 1) (by omega) (by simp only [QF.nodes]; omega)
      have h2 := hval (g + 1 + φ.nodes) (by omega) (by simp only [QF.nodes]; omega)
      simp only [gateVal, if_true] at h0
      simp only [gateVal, show g + 1 ≠ g by omega, if_false,
        show g + 1 < g + 1 + φ.nodes by omega, if_true, gateVal_self] at h1
      simp only [gateVal, show g + 1 + φ.nodes ≠ g by omega, if_false,
        show ¬ (g + 1 + φ.nodes < g + 1 + φ.nodes) by omega, gateVal_self] at h2
      intro D hD
      simp only [gates, List.cons_append, List.mem_cons, List.nil_append, List.mem_append] at hD
      rcases hD with rfl | rfl | rfl | hD | hD
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        rw [eval_negB hz, eval_posB]
        tauto
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        rw [eval_negB hz, eval_posB]
        tauto
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        rw [eval_posB, eval_negB hz1, eval_negB hz2]
        tauto
      · refine gates_complete hx (φ := φ) (g := g + 1) hs.1 (by omega) (fun j hj hj' => ?_) D hD
        rw [hval j (by omega) (by simp only [QF.nodes]; omega)]
        simp only [gateVal, show j ≠ g by omega, if_false, show j < g + 1 + φ.nodes by omega,
          if_true]
      · refine gates_complete hx (φ := ψ) (g := g + 1 + φ.nodes) hs.2 (by omega)
          (fun j hj hj' => ?_) D hD
        rw [hval j (by omega) (by simp only [QF.nodes]; omega)]
        simp only [gateVal, show j ≠ g by omega, if_false,
          show ¬ (j < g + 1 + φ.nodes) by omega]
  | .disj φ ψ, g, hs, hlen, hval => by
      simp only [QF.Scoped] at hs
      simp only [QF.nodes] at hlen
      have hψ := ψ.one_le_nodes
      have hφ := φ.one_le_nodes
      have hz : gv k g < l.length := by simp only [gv]; omega
      have hz1 : gv k (g + 1) < l.length := by simp only [gv]; omega
      have hz2 : gv k (g + 1 + φ.nodes) < l.length := by simp only [gv]; omega
      have h0 := hval g (Nat.le_refl g) (by simp only [QF.nodes]; omega)
      have h1 := hval (g + 1) (by omega) (by simp only [QF.nodes]; omega)
      have h2 := hval (g + 1 + φ.nodes) (by omega) (by simp only [QF.nodes]; omega)
      simp only [gateVal, if_true] at h0
      simp only [gateVal, show g + 1 ≠ g by omega, if_false,
        show g + 1 < g + 1 + φ.nodes by omega, if_true, gateVal_self] at h1
      simp only [gateVal, show g + 1 + φ.nodes ≠ g by omega, if_false,
        show ¬ (g + 1 + φ.nodes < g + 1 + φ.nodes) by omega, gateVal_self] at h2
      intro D hD
      simp only [gates, List.cons_append, List.mem_cons, List.nil_append, List.mem_append] at hD
      rcases hD with rfl | rfl | rfl | hD | hD
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        rw [eval_posB, eval_negB hz1]
        tauto
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        rw [eval_posB, eval_negB hz2]
        tauto
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        rw [eval_negB hz, eval_posB, eval_posB]
        tauto
      · refine gates_complete hx (φ := φ) (g := g + 1) hs.1 (by omega) (fun j hj hj' => ?_) D hD
        rw [hval j (by omega) (by simp only [QF.nodes]; omega)]
        simp only [gateVal, show j ≠ g by omega, if_false, show j < g + 1 + φ.nodes by omega,
          if_true]
      · refine gates_complete hx (φ := ψ) (g := g + 1 + φ.nodes) hs.2 (by omega)
          (fun j hj hj' => ?_) D hD
        rw [hval j (by omega) (by simp only [QF.nodes]; omega)]
        simp only [gateVal, show j ≠ g by omega, if_false,
          show ¬ (j < g + 1 + φ.nodes) by omega]

/-! ### The conversion is correct -/

theorem toCNF_pre {φ : PSent} {Θ : List A → Prop} :
    evalPre (toCNF φ).pre Θ ↔
      ∃ u v, evalPre φ.pre
        (fun x => ∃ z, z.length = φ.mat.nodes ∧ Θ (u :: v :: (x ++ z))) := by
  simp only [toCNF, evalPre]
  refine exists_congr fun u => exists_congr fun v => ?_
  rw [evalPre_append]
  exact evalPre_congr fun x _ => evalPre_replicate_true

theorem getElem?_uvx {u v : A} {x z : List A} {i : ℕ} (hi : i < x.length) :
    (u :: v :: (x ++ z))[i + 2]? = x[i]? := by
  rw [show i + 2 = (i + 1) + 1 from rfl, List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.getElem?_append_left hi]

/-- A model of the CNF sentence is a model of the original sentence, on the same domain. -/
theorem holds_of_toCNF {φ : PSent} (hφ : φ.Scoped) {P : ℕ → A → Prop}
    (h : (toCNF φ).Holds P) : φ.Holds (fun n a => P (n + 1) a) := by
  rw [CSent.Holds, toCNF_pre] at h
  obtain ⟨u, v, h⟩ := h
  refine evalPre_mono (fun x hx hz => ?_) h
  obtain ⟨z, hz, hcl⟩ := hz
  have hlx : ∀ i, i < φ.pre.length → (u :: v :: (x ++ z))[i + 2]? = x[i]? :=
    fun i hi => getElem?_uvx (by omega)
  have hlen : φ.pre.length + 2 + 0 + φ.mat.nodes ≤ (u :: v :: (x ++ z)).length := by
    simp [hx, hz]; omega
  have hsound := gates_sound hlx hφ hlen (fun D hD => hcl D (by simp [toCNF, hD]))
  have hroot := hcl [posB (gv φ.pre.length 0)] (by simp [toCNF])
  simp only [List.mem_singleton, exists_eq_left] at hroot
  rw [eval_posB] at hroot
  exact hsound.1 hroot

/-- The doubled structure on `A × Bool`: `B` holds at `(a, b)` iff `b`, and the predicate `n + 1`
holds at `(a, b)` iff `P n a`. -/
def dbl (P : ℕ → A → Prop) : ℕ → A × Bool → Prop
  | 0, p => p.2 = true
  | n + 1, p => P n p.1

/-- A model of the original sentence, doubled, is a model of the CNF sentence. -/
theorem toCNF_holds_dbl {φ : PSent} (hφ : φ.Scoped) {P : ℕ → A → Prop} (a₀ : A)
    (h : φ.Holds P) : (toCNF φ).Holds (dbl P) := by
  classical
  rw [CSent.Holds, toCNF_pre]
  refine ⟨(a₀, true), (a₀, false), ?_⟩
  have h' : evalPre φ.pre (fun x : List (A × Bool) => φ.mat.eval P (x.map Prod.fst)) :=
    (evalPre_map (f := Prod.fst) (fun a => ⟨(a, true), rfl⟩)).2 h
  refine evalPre_mono (fun x hx hmat => ?_) h'
  let P' : ℕ → A × Bool → Prop := fun n p => dbl P (n + 1) p
  have hmat' : φ.mat.eval P' x := QF.eval_map Prod.fst |>.1 hmat
  let z : List (A × Bool) :=
    List.ofFn (fun j : Fin φ.mat.nodes => (a₀, decide (gateVal P' x φ.mat 0 j)))
  refine ⟨z, by simp [z], ?_⟩
  have hlx : ∀ i, i < φ.pre.length → ((a₀, true) :: (a₀, false) :: (x ++ z))[i + 2]? = x[i]? :=
    fun i hi => getElem?_uvx (by omega)
  have hlen : φ.pre.length + 2 + 0 + φ.mat.nodes ≤
      ((a₀, true) :: (a₀, false) :: (x ++ z)).length := by
    simp [z, hx]; omega
  have hval : ∀ j, 0 ≤ j → j < 0 + φ.mat.nodes →
      (bt (dbl P) ((a₀, true) :: (a₀, false) :: (x ++ z)) (gv φ.pre.length j) ↔
        gateVal P' x φ.mat 0 j) := by
    intro j _ hj
    have hget : ((a₀, true) :: (a₀, false) :: (x ++ z))[gv φ.pre.length j]? =
        some (a₀, decide (gateVal P' x φ.mat 0 j)) := by
      rw [show gv φ.pre.length j = (φ.pre.length + j + 1) + 1 by simp only [gv]; omega,
        List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_append_right (by omega), show φ.pre.length + j - x.length = j by omega]
      simp [z, List.getElem?_ofFn, show j < φ.mat.nodes by omega]
    simp [bt, hget, dbl]
  intro D hD
  simp only [toCNF, List.mem_cons] at hD
  rcases hD with rfl | rfl | rfl | hD
  · simp [eval_posB, bt, dbl]
  · simp [Lit.eval, negB, dbl]
  · simp only [List.mem_singleton, exists_eq_left]
    rw [eval_posB, hval 0 (Nat.le_refl 0) (by have := φ.mat.one_le_nodes; omega),
      gateVal_self]
    exact hmat'
  · exact gates_complete hlx hφ hlen hval D hD

theorem toCNF_sat {φ : PSent} (hφ : φ.Scoped) : (toCNF φ).Sat ↔ φ.Sat := by
  constructor
  · rintro ⟨A, hA, P, h⟩
    exact ⟨A, hA, _, holds_of_toCNF hφ h⟩
  · rintro ⟨A, ⟨a₀⟩, P, h⟩
    exact ⟨A × Bool, ⟨(a₀, true)⟩, dbl P, toCNF_holds_dbl hφ a₀ h⟩

theorem toCNF_finSat {φ : PSent} (hφ : φ.Scoped) : (toCNF φ).FinSat ↔ φ.FinSat := by
  constructor
  · rintro ⟨A, hA, hfin, P, h⟩
    exact ⟨A, hA, hfin, _, holds_of_toCNF hφ h⟩
  · rintro ⟨A, ⟨a₀⟩, hfin, P, h⟩
    exact ⟨A × Bool, ⟨(a₀, true)⟩, inferInstance, dbl P, toCNF_holds_dbl hφ a₀ h⟩

/-! ### Shape of the CNF sentence -/

theorem gates_vars {k : ℕ} :
    ∀ {φ : QF} {g : ℕ}, φ.Scoped k → ∀ D ∈ gates k φ g, ∀ L ∈ D, L.i < k + 2 + g + φ.nodes
  | .atom n i, g, hs, D, hD, L, hL => by
      simp only [QF.Scoped] at hs
      simp only [gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl <;>
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL <;>
        rcases hL with rfl | rfl <;> simp [negB, posB, gv, QF.nodes] <;> omega
  | .neg φ, g, hs, D, hD, L, hL => by
      simp only [QF.Scoped] at hs
      have hφ := φ.one_le_nodes
      simp only [gates, List.cons_append, List.mem_cons, List.nil_append] at hD
      rcases hD with rfl | rfl | hD
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl <;> simp [posB, gv, QF.nodes] <;> omega
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl <;> simp [negB, gv, QF.nodes] <;> omega
      · have := gates_vars (φ := φ) (g := g + 1) hs D hD L hL
        simp only [QF.nodes]; omega
  | .conj φ ψ, g, hs, D, hD, L, hL => by
      simp only [QF.Scoped] at hs
      have hφ := φ.one_le_nodes
      have hψ := ψ.one_le_nodes
      simp only [gates, List.cons_append, List.mem_cons, List.nil_append, List.mem_append] at hD
      rcases hD with rfl | rfl | rfl | hD | hD
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl <;> simp [negB, posB, gv, QF.nodes] <;> omega
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl <;> simp [negB, posB, gv, QF.nodes] <;> omega
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl <;> simp [negB, posB, gv, QF.nodes] <;> omega
      · have := gates_vars (φ := φ) (g := g + 1) hs.1 D hD L hL
        simp only [QF.nodes]; omega
      · have := gates_vars (φ := ψ) (g := g + 1 + φ.nodes) hs.2 D hD L hL
        simp only [QF.nodes]; omega
  | .disj φ ψ, g, hs, D, hD, L, hL => by
      simp only [QF.Scoped] at hs
      have hφ := φ.one_le_nodes
      have hψ := ψ.one_le_nodes
      simp only [gates, List.cons_append, List.mem_cons, List.nil_append, List.mem_append] at hD
      rcases hD with rfl | rfl | rfl | hD | hD
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl <;> simp [negB, posB, gv, QF.nodes] <;> omega
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl <;> simp [negB, posB, gv, QF.nodes] <;> omega
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl <;> simp [negB, posB, gv, QF.nodes] <;> omega
      · have := gates_vars (φ := φ) (g := g + 1) hs.1 D hD L hL
        simp only [QF.nodes]; omega
      · have := gates_vars (φ := ψ) (g := g + 1 + φ.nodes) hs.2 D hD L hL
        simp only [QF.nodes]; omega

theorem toCNF_scoped {φ : PSent} (hφ : φ.Scoped) : (toCNF φ).Scoped := by
  intro D hD L hL
  have hn := φ.mat.one_le_nodes
  simp only [toCNF, List.mem_cons] at hD
  simp only [toCNF, List.length_cons, List.length_append, List.length_replicate]
  rcases hD with rfl | rfl | rfl | hD
  · simp only [List.mem_singleton] at hL; subst hL; simp [posB]
  · simp only [List.mem_singleton] at hL; subst hL; simp [negB]
  · simp only [List.mem_singleton] at hL; subst hL; simp [posB, gv]; omega
  · have := gates_vars hφ D hD L hL
    omega

theorem gates_length {k : ℕ} : ∀ {φ : QF} {g : ℕ}, (gates k φ g).length ≤ 3 * φ.nodes
  | .atom n i, g => by simp [gates, QF.nodes]
  | .neg φ, g => by
      have := gates_length (k := k) (φ := φ) (g := g + 1)
      simp only [gates, List.length_append, List.length_cons, List.length_nil, QF.nodes]; omega
  | .conj φ ψ, g => by
      have h1 := gates_length (k := k) (φ := φ) (g := g + 1)
      have h2 := gates_length (k := k) (φ := ψ) (g := g + 1 + φ.nodes)
      simp only [gates, List.length_append, List.length_cons, List.length_nil, QF.nodes]; omega
  | .disj φ ψ, g => by
      have h1 := gates_length (k := k) (φ := φ) (g := g + 1)
      have h2 := gates_length (k := k) (φ := ψ) (g := g + 1 + φ.nodes)
      simp only [gates, List.length_append, List.length_cons, List.length_nil, QF.nodes]; omega

theorem gates_clause_length {k : ℕ} :
    ∀ {φ : QF} {g : ℕ}, ∀ D ∈ gates k φ g, D.length ≤ 3
  | .atom n i, g, D, hD => by
      simp only [gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl <;> simp
  | .neg φ, g, D, hD => by
      simp only [gates, List.cons_append, List.mem_cons, List.nil_append] at hD
      rcases hD with rfl | rfl | hD
      · simp
      · simp
      · exact gates_clause_length (φ := φ) (g := g + 1) D hD
  | .conj φ ψ, g, D, hD => by
      simp only [gates, List.cons_append, List.mem_cons, List.nil_append, List.mem_append] at hD
      rcases hD with rfl | rfl | rfl | hD | hD
      · simp
      · simp
      · simp
      · exact gates_clause_length (φ := φ) (g := g + 1) D hD
      · exact gates_clause_length (φ := ψ) (g := g + 1 + φ.nodes) D hD
  | .disj φ ψ, g, D, hD => by
      simp only [gates, List.cons_append, List.mem_cons, List.nil_append, List.mem_append] at hD
      rcases hD with rfl | rfl | rfl | hD | hD
      · simp
      · simp
      · simp
      · exact gates_clause_length (φ := φ) (g := g + 1) D hD
      · exact gates_clause_length (φ := ψ) (g := g + 1 + φ.nodes) D hD

theorem toCNF_length (φ : PSent) :
    (toCNF φ).pre.length = φ.pre.length + φ.mat.nodes + 2 ∧
      (toCNF φ).cls.length ≤ 3 * φ.mat.nodes + 3 ∧ ∀ D ∈ (toCNF φ).cls, D.length ≤ 3 := by
  refine ⟨by simp [toCNF], ?_, ?_⟩
  · have := gates_length (k := φ.pre.length) (φ := φ.mat) (g := 0)
    simp only [toCNF, List.length_cons]; omega
  · intro D hD
    simp only [toCNF, List.mem_cons] at hD
    rcases hD with rfl | rfl | rfl | hD
    · simp
    · simp
    · simp
    · exact gates_clause_length D hD

end Monadic

end OpenProblems