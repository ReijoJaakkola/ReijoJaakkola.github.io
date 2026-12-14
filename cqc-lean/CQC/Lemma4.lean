import CQC.Labels

/-!
# Lemma 4: extending the tape observations

All arguments use only the Shannon inequalities (`IsPoly`) and the Ahlswede–Körner extension
property (`AKClosed`, the content of Lemma 3 of the paper, which we take as a hypothesis on a
class `K` of set functions).
-/

open Finset

namespace CQC
open Obs Idx

variable {α : Type*} [DecidableEq α]

/-- The Ahlswede–Körner extension property of a class of set functions (Lemma 3): for every
member `h`, subtuples `U, V`, and a label `a` outside them, there is a member `h'` that agrees
with `h` on all sets not containing `a` and such that `H(a | U) = 0` and
`H(B | a) = H(B | V)` for all `B ⊆ U`. -/
def AKClosed (K : (Finset α → ℝ) → Prop) : Prop :=
  ∀ h, K h → ∀ (U V : Finset α) (a : α), a ∉ U → a ∉ V →
    ∃ h', K h' ∧ (∀ T : Finset α, (∀ x ∈ T, x ≠ a) → h' T = h T) ∧
      H h' {a} U = 0 ∧ ∀ B ⊆ U, H h' B {a} = H h' B V

/-- `h'` agrees with `h` on all sets all of whose labels satisfy `P`. -/
def AgreeOn (h h' : Finset α → ℝ) (P : α → Prop) : Prop :=
  ∀ T : Finset α, (∀ x ∈ T, P x) → h' T = h T

theorem AgreeOn.refl (h : Finset α → ℝ) (P : α → Prop) : AgreeOn h h P := fun _ _ => rfl

theorem AgreeOn.trans {h h' h'' : Finset α → ℝ} {P Q R : α → Prop} (h1 : AgreeOn h h' P)
    (h2 : AgreeOn h' h'' Q) (hR : ∀ x, R x → P x ∧ Q x) : AgreeOn h h'' R := by
  intro T hT
  rw [h2 T (fun x hx => (hR x (hT x hx)).2), h1 T (fun x hx => (hR x (hT x hx)).1)]

theorem AgreeOn.mono {h h' : Finset α → ℝ} {P Q : α → Prop} (h1 : AgreeOn h h' P)
    (hQ : ∀ x, Q x → P x) : AgreeOn h h' Q := fun T hT => h1 T fun x hx => hQ x (hT x hx)

theorem AgreeOn.H {h h' : Finset α → ℝ} {P : α → Prop} (hag : AgreeOn h h' P)
    {A B : Finset α} (hA : ∀ x ∈ A, P x) (hB : ∀ x ∈ B, P x) : CQC.H h' A B = CQC.H h A B :=
  H_congr_of_agree hag hA hB

theorem AgreeOn.MI {h h' : Finset α → ℝ} {P : α → Prop} (hag : AgreeOn h h' P)
    {A B C : Finset α} (hA : ∀ x ∈ A, P x) (hB : ∀ x ∈ B, P x) (hC : ∀ x ∈ C, P x) :
    CQC.MI h' A B C = CQC.MI h A B C :=
  MI_congr_of_agree hag hA hB hC

/-- Discharge subset goals between explicit unions of singletons. -/
macro "sub_tac" : tactic =>
  `(tactic| (intro x hx; simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢; tauto))

variable {Sym : Type} [DecidableEq Sym] [Fintype Sym]

/-! ### Individual terms of `δ` -/

section DeltaTerms

variable (S : RuleSystem Sym) {h : Finset (Obs Sym) → ℝ} (hp : IsPoly h)
include hp

theorem Code.val_nonneg (c : Code) : 0 ≤ c.val h := by
  cases c <;> simp only [Code.val] <;> (try split_ifs) <;>
    first | exact le_refl 0 | exact hp.H_nonneg _ _ | exact hp.MI_nonneg _ _ _

theorem Code2.val_nonneg (a : Sym) (c : Code2) : 0 ≤ c.val h a := by
  cases c <;> simp only [Code2.val] <;> (try split_ifs) <;>
    first | exact le_refl 0 | exact hp.H_nonneg _ _ | exact hp.MI_nonneg _ _ _

theorem ruleTerm_nonneg (i : Idx) (ρ : Rule Sym) : 0 ≤ ruleTerm h i ρ := hp.H_nonneg _ _

theorem liveTerm_nonneg (i : Idx) (a : Sym) : 0 ≤ liveTerm h i a := hp.H_nonneg _ _

private theorem sums_nonneg :
    0 ≤ ∑ c : Code, c.val h ∧ 0 ≤ ∑ a : Sym, ∑ c : Code2, c.val h a ∧
      0 ≤ ∑ i : Idx, ∑ ρ ∈ S.rules, ruleTerm h i ρ ∧
      0 ≤ ∑ i : Idx, ∑ a ∈ univ.filter (fun a => S.live a = true), liveTerm h i a :=
  ⟨sum_nonneg fun c _ => Code.val_nonneg hp c,
    sum_nonneg fun a _ => sum_nonneg fun c _ => Code2.val_nonneg hp a c,
    sum_nonneg fun i _ => sum_nonneg fun ρ _ => ruleTerm_nonneg hp i ρ,
    sum_nonneg fun i _ => sum_nonneg fun a _ => liveTerm_nonneg hp i a⟩

theorem val_le_delta (c : Code) : c.val h ≤ delta S h := by
  have h1 : c.val h ≤ ∑ c : Code, c.val h :=
    single_le_sum (fun c _ => Code.val_nonneg hp c) (mem_univ c)
  have := sums_nonneg S hp
  unfold delta; linarith [this.2.1, this.2.2.1, this.2.2.2]

theorem val2_le_delta (a : Sym) (c : Code2) : c.val h a ≤ delta S h := by
  have h1 : c.val h a ≤ ∑ c : Code2, c.val h a :=
    single_le_sum (fun c _ => Code2.val_nonneg hp a c) (mem_univ c)
  have h2 : ∑ c : Code2, c.val h a ≤ ∑ a : Sym, ∑ c : Code2, c.val h a :=
    single_le_sum (f := fun a => ∑ c : Code2, c.val h a)
      (fun a _ => sum_nonneg fun c _ => Code2.val_nonneg hp a c) (mem_univ a)
  have := sums_nonneg S hp
  unfold delta; linarith [this.1, this.2.2.1, this.2.2.2]

theorem delta_nonneg : 0 ≤ delta S h :=
  le_trans (Code.val_nonneg hp (Code.W1 (true, 0))) (val_le_delta S hp _)

theorem ruleTerm_le_delta {i : Idx} {ρ : Rule Sym} (hρ : ρ ∈ S.rules) :
    ruleTerm h i ρ ≤ delta S h := by
  have h1 : ruleTerm h i ρ ≤ ∑ ρ ∈ S.rules, ruleTerm h i ρ :=
    single_le_sum (fun ρ _ => ruleTerm_nonneg hp i ρ) hρ
  have h2 : ∑ ρ ∈ S.rules, ruleTerm h i ρ ≤ ∑ i : Idx, ∑ ρ ∈ S.rules, ruleTerm h i ρ :=
    single_le_sum (f := fun i => ∑ ρ ∈ S.rules, ruleTerm h i ρ)
      (fun i _ => sum_nonneg fun ρ _ => ruleTerm_nonneg hp i ρ) (mem_univ i)
  have := sums_nonneg S hp
  unfold delta; linarith [this.1, this.2.1, this.2.2.2]

theorem liveTerm_le_delta {i : Idx} {a : Sym} (ha : S.live a = true) :
    liveTerm h i a ≤ delta S h := by
  have hmem : a ∈ univ.filter (fun a => S.live a = true) := by simp [ha]
  have h1 : liveTerm h i a ≤ ∑ a ∈ univ.filter (fun a => S.live a = true), liveTerm h i a :=
    single_le_sum (fun a _ => liveTerm_nonneg hp i a) hmem
  have h2 : ∑ a ∈ univ.filter (fun a => S.live a = true), liveTerm h i a ≤
      ∑ i : Idx, ∑ a ∈ univ.filter (fun a => S.live a = true), liveTerm h i a :=
    single_le_sum (f := fun i => ∑ a ∈ univ.filter (fun a => S.live a = true), liveTerm h i a)
      (fun i _ => sum_nonneg fun a _ => liveTerm_nonneg hp i a) (mem_univ i)
  have := sums_nonneg S hp
  unfold delta; linarith [this.1, this.2.1, this.2.2.1]

end DeltaTerms

/-! ### List I as a predicate -/

/-- The list I bounds with error `δ0`. -/
structure ListI (h : Finset (Obs Sym) → ℝ) (δ0 : ℝ) : Prop where
  XX : ∀ i j : Idx, i ≠ j → MI h {X i} {X j} ∅ ≤ δ0
  EXX : ∀ i j : Idx, i ≠ j → H h {E i j} ({X i} ∪ {X j}) ≤ δ0
  EX : ∀ i j : Idx, i ≠ j → MI h {E i j} {X i} ∅ ≤ δ0
  XZ1 : ∀ i j : Idx, i ≠ j → H h {X j} ({X i} ∪ {Z i j}) ≤ δ0
  XZ2 : ∀ i j : Idx, i ≠ j → H h {X i} ({X j} ∪ {Z i j}) ≤ δ0
  ZX : ∀ i j : Idx, i ≠ j → MI h {Z i j} {X j} ∅ ≤ δ0
  ZXX : ∀ i j k : Idx, Distinct3 i j k → MI h {Z i j} ({X i} ∪ {X k}) ∅ ≤ δ0
  ZZ : ∀ i j k : Idx, Distinct3 i j k →
    MI h ({Z i j} ∪ {X j}) ({Z i k} ∪ {X k}) {X i} ≤ δ0
  ZE1 : ∀ i j k : Idx, Distinct3 i j k → H h {Z i k} ({Z i j} ∪ {E j k}) ≤ δ0
  ZE2 : ∀ i j k : Idx, Distinct3 i j k → H h {Z k j} ({Z i j} ∪ {E i k}) ≤ δ0

/-- Labels that are not tape observations. -/
def NotD (x : Obs Sym) : Prop := ∀ i a r, x ≠ D i a r

theorem ListI.transfer {h h' : Finset (Obs Sym) → ℝ} {δ0 : ℝ} {P : Obs Sym → Prop}
    (hI : ListI h δ0) (hag : AgreeOn h h' P) (hP : ∀ x, NotD x → P x) : ListI h' δ0 := by
  have pX : ∀ i, P (X i) := fun i => hP _ (by intro _ _ _; simp)
  have pE : ∀ i j, P (E i j) := fun i j => hP _ (by intro _ _ _; simp)
  have pZ : ∀ i j, P (Z i j) := fun i j => hP _ (by intro _ _ _; simp)
  constructor
  · intro i j hij; rw [hag.MI (by simp [pX]) (by simp [pX]) (by simp)]
    exact hI.XX i j hij
  · intro i j hij; rw [hag.H (by simp [pE]) (by simp [pX])]
    exact hI.EXX i j hij
  · intro i j hij; rw [hag.MI (by simp [pE]) (by simp [pX]) (by simp)]
    exact hI.EX i j hij
  · intro i j hij; rw [hag.H (by simp [pX]) (by simp [pX, pZ])]
    exact hI.XZ1 i j hij
  · intro i j hij; rw [hag.H (by simp [pX]) (by simp [pX, pZ])]
    exact hI.XZ2 i j hij
  · intro i j hij; rw [hag.MI (by simp [pZ]) (by simp [pX]) (by simp)]
    exact hI.ZX i j hij
  · intro i j k hd; rw [hag.MI (by simp [pZ]) (by simp [pX]) (by simp)]
    exact hI.ZXX i j k hd
  · intro i j k hd
    rw [hag.MI (by simp [pX, pZ]) (by simp [pX, pZ]) (by simp [pX])]
    exact hI.ZZ i j k hd
  · intro i j k hd; rw [hag.H (by simp [pZ]) (by simp [pZ, pE])]
    exact hI.ZE1 i j k hd
  · intro i j k hd; rw [hag.H (by simp [pZ]) (by simp [pZ, pE])]
    exact hI.ZE2 i j k hd

theorem listI_of_delta (S : RuleSystem Sym) {h : Finset (Obs Sym) → ℝ} (hp : IsPoly h) :
    ListI h (delta S h) := by
  constructor
  · intro i j hij; simpa [Code.val, hij] using val_le_delta S hp (Code.XX i j)
  · intro i j hij; simpa [Code.val, hij] using val_le_delta S hp (Code.EXX i j)
  · intro i j hij; simpa [Code.val, hij] using val_le_delta S hp (Code.EX i j)
  · intro i j hij; simpa [Code.val, hij] using val_le_delta S hp (Code.XZ1 i j)
  · intro i j hij; simpa [Code.val, hij] using val_le_delta S hp (Code.XZ2 i j)
  · intro i j hij; simpa [Code.val, hij] using val_le_delta S hp (Code.ZX i j)
  · intro i j k hd; simpa [Code.val, hd] using val_le_delta S hp (Code.ZXX i j k)
  · intro i j k hd; simpa [Code.val, hd] using val_le_delta S hp (Code.ZZ i j k)
  · intro i j k hd; simpa [Code.val, hd] using val_le_delta S hp (Code.ZE1 i j k)
  · intro i j k hd; simpa [Code.val, hd] using val_le_delta S hp (Code.ZE2 i j k)

/-! ### The bounds of list II -/

/-- First display of list II at position `r` for symbol `a`, with bound `e`. -/
def B1 (h : Finset (Obs Sym) → ℝ) (a : Sym) (r : ℕ) (e : ℝ) : Prop :=
  (∀ i, H h {D i a r} {X i} ≤ e) ∧ (∀ i j, i ≠ j → H h {D j a r} ({E i j} ∪ {D i a r}) ≤ e)

/-- Second display of list II between positions `r` and `r + 1`, with bound `e`. -/
def B2 (h : Finset (Obs Sym) → ℝ) (a : Sym) (r : ℕ) (e : ℝ) : Prop :=
  ∀ i j, i ≠ j → H h {D i a (r + 1)} ({Z i j} ∪ {D j a r}) ≤ e ∧
    H h {D j a r} ({Z i j} ∪ {D i a (r + 1)}) ≤ e

theorem B1.transfer {h h' : Finset (Obs Sym) → ℝ} {P : Obs Sym → Prop} {a : Sym} {r : ℕ} {e : ℝ}
    (hB : B1 h a r e) (hag : AgreeOn h h' P) (hP : ∀ x, NotD x → P x)
    (hD : ∀ i, P (D i a r)) : B1 h' a r e := by
  have pX : ∀ i, P (X i) := fun i => hP _ (by intro _ _ _; simp)
  have pE : ∀ i j, P (E i j) := fun i j => hP _ (by intro _ _ _; simp)
  constructor
  · intro i; rw [hag.H (by simp [hD]) (by simp [pX])]; exact hB.1 i
  · intro i j hij; rw [hag.H (by simp [hD]) (by simp [pE, hD])]
    exact hB.2 i j hij

theorem B2.transfer {h h' : Finset (Obs Sym) → ℝ} {P : Obs Sym → Prop} {a : Sym} {r : ℕ} {e : ℝ}
    (hB : B2 h a r e) (hag : AgreeOn h h' P) (hP : ∀ x, NotD x → P x)
    (hD : ∀ i, P (D i a r)) (hD' : ∀ i, P (D i a (r + 1))) : B2 h' a r e := by
  have pZ : ∀ i j, P (Z i j) := fun i j => hP _ (by intro _ _ _; simp)
  intro i j hij
  rw [hag.H (by simp [hD']) (by simp [pZ, hD]),
    hag.H (by simp [hD]) (by simp [pZ, hD'])]
  exact hB i j hij

/-! ### One extension step (inequalities (5)–(8)) -/

section OneStep

variable {h : Finset (Obs Sym) → ℝ} (hp : IsPoly h) {δ0 e : ℝ} (hI : ListI h δ0)
  {a : Sym} {r : ℕ} (hB : B1 h a r e) (hδe : δ0 ≤ e) (hδ0 : 0 ≤ δ0)
include hp hI hB hδe hδ0

theorem MI_Z_X {i p : Idx} (hpi : p ≠ i) : MI h {Z i p} {X i} ∅ ≤ δ0 := by
  obtain ⟨s, hsi, hsp⟩ := Idx.exists_third i p
  have z1 := hI.ZXX i p s ⟨hpi.symm, hsi.symm, hsp.symm⟩
  have z2 := hp.MI_mono_left {X i} {X s} {Z i p}
  ac_norm; linarith

/-- Inequality (5). -/
theorem ineq5 {i p : Idx} (hpi : p ≠ i) :
    H h {D p a r} ∅ - 4 * e ≤ MI h {X i} ({Z i p} ∪ {D p a r}) ∅ ∧
      MI h {X i} ({Z i p} ∪ {D p a r}) ∅ ≤ H h {D p a r} ∅ + e := by
  have zx := hI.ZX i p hpi.symm
  have xz1 := hI.XZ1 i p hpi.symm
  have d1 := hB.1 p
  have a1 := hp.MI_le_var {D p a r} {X p} {Z i p}
  have b1 := hp.H_trans {D p a r} {X p} ({X i} ∪ {Z i p})
  have n1 := hp.MI_nonneg {X i} {Z i p} ∅
  have n2 := hp.MI_nonneg {D p a r} {Z i p} ∅
  have z := MI_Z_X hp hI hB hδe hδ0 hpi
  have n3 := hp.H_nonneg {D p a r} ({X i} ∪ {Z i p})
  ac_norm; constructor <;> linarith

/-- Inequality (6). -/
theorem ineq6 {i p q : Idx} (hpi : p ≠ i) (hqi : q ≠ i) (hpq : p ≠ q) :
    MI h ({Z i p} ∪ {D p a r}) ({Z i q} ∪ {D q a r}) {X i} ≤ 3 * e := by
  have m1 := hp.MI_le3 ({Z i p} ∪ {D p a r}) ({Z i p} ∪ {X p}) ({Z i q} ∪ {D q a r})
    ({Z i q} ∪ {X q}) {X i}
  have c1 := hp.H_common {Z i p} {D p a r} {X p}
  have c2 := hp.H_common {Z i q} {D q a r} {X q}
  have zz := hI.ZZ i p q ⟨hpi.symm, hqi.symm, hpq⟩
  have d1 := hB.1 p
  have d2 := hB.1 q
  ac_norm; linarith

/-- Inequality (7). -/
theorem ineq7 {i p q : Idx} (hpi : p ≠ i) (hqi : q ≠ i) (hpq : p ≠ q) :
    MI h {X i} ({Z i p} ∪ {D p a r}) ({Z i q} ∪ {D q a r}) ≤ 12 * e := by
  -- `H(Z_ip) ≥ H(X_p) - 2δ`
  have s1 := hp.H_step {X p} {Z i p} {X i}
  have s2 := hp.H_le_H_empty {Z i p} {X i}
  have s3 := hI.XX p i hpi
  have s4 := hI.XZ1 i p hpi.symm
  -- `H(E_qp) ≤ H(X_p) + 2δ`
  have t1 := hp.H_step {E q p} {X p} {X q}
  have t2 := hp.H_le_H_empty {X p} {X q}
  have t3 := hI.EXX q p hpq.symm
  have t4 := hI.EX q p hpq.symm
  -- `I(Z_ip ; D_p) ≤ 2e`
  have u1 := hp.MI_le_var {D p a r} {X p} {Z i p}
  have u2 := hI.ZX i p hpi.symm
  have u3 := hB.1 p
  -- `H(V_p | V_q) ≤ H(X_p) + 4e`
  have v1 := hp.H_pair_le {Z i p} {D p a r} ({Z i q} ∪ {D q a r}) {E q p}
  have v2 := hp.H_anti (A := {Z i p}) (B := {Z i q} ∪ {E q p})
    (B' := {Z i q} ∪ {D q a r} ∪ {E q p}) (by sub_tac)
  have v3 := hI.ZE1 i q p ⟨hqi.symm, hpi.symm, hpq.symm⟩
  have v4 := hp.H_anti (A := {D p a r}) (B := {E q p} ∪ {D q a r})
    (B' := {Z i q} ∪ {D q a r} ∪ {E q p}) (by sub_tac)
  have v5 := hB.2 q p hpq.symm
  -- (5) and (6)
  have w1 := (ineq5 hp hI hB hδe hδ0 hpi).2
  have w2 := ineq6 hp hI hB hδe hδ0 hpi hqi hpq
  ac_norm; linarith

end OneStep

/-- The bounds (8) for a new observation `A = D_i(a, r+1)`. -/
def P8 (h : Finset (Obs Sym) → ℝ) (a : Sym) (r : ℕ) (e : ℝ) (i : Idx) : Prop :=
  H h {D i a (r + 1)} {X i} ≤ 3 * e ∧ ∀ p, p ≠ i →
    H h {D i a (r + 1)} ({Z i p} ∪ {D p a r}) ≤ 27 * e ∧
      H h {D p a r} ({Z i p} ∪ {D i a (r + 1)}) ≤ 47 * e

/-- One application of the extension property gives (8). -/
theorem lemma4_index {h : Finset (Obs Sym) → ℝ} (hp : IsPoly h) {δ0 e : ℝ} (hI : ListI h δ0)
    {a : Sym} {r : ℕ} (hB : B1 h a r e) (hδe : δ0 ≤ e) (hδ0 : 0 ≤ δ0)
    {i j k : Idx} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (hA : H h {D i a (r + 1)} ({X i} ∪ ({Z i j} ∪ {D j a r})) = 0)
    (hAK : ∀ B ⊆ {X i} ∪ ({Z i j} ∪ {D j a r}),
      H h B {D i a (r + 1)} = H h B ({Z i k} ∪ {D k a r})) :
    P8 h a r e i := by
  have hU := hAK ({X i} ∪ ({Z i j} ∪ {D j a r})) subset_rfl
  have fX := AK_formula hA hU (hAK {X i} (by sub_tac))
  have fV := AK_formula hA hU (hAK ({Z i j} ∪ {D j a r}) (by sub_tac))
  have f0 := AK_formula hA hU (hAK ∅ (empty_subset _))
  have e6 := ineq6 hp hI hB hδe hδ0 hji hki hjk
  have e7 := ineq7 hp hI hB hδe hδ0 hki hji hjk.symm
  -- `H(A | X_i) ≤ 3e` and `H(A | V_j) ≤ 12e`
  have hAX : H h {D i a (r + 1)} {X i} ≤ 3 * e := by
    rw [fX]; ac_norm; linarith
  have hAV : H h {D i a (r + 1)} ({Z i j} ∪ {D j a r}) ≤ 12 * e := by
    rw [fV]; ac_norm; linarith
  refine ⟨hAX, fun p hpi => ?_⟩
  -- `H(A | V_p) ≤ 27e`
  have hAVp : H h {D i a (r + 1)} ({Z i p} ∪ {D p a r}) ≤ 27 * e := by
    by_cases hpj : p = j
    · subst hpj; linarith
    · have q1 := hp.H_le_quad {D i a (r + 1)} {X i} ({Z i p} ∪ {D p a r}) ({Z i j} ∪ {D j a r})
      have q2 := ineq7 hp hI hB hδe hδ0 hji hpi (Ne.symm hpj)
      linarith
  refine ⟨hAVp, ?_⟩
  -- `H(A) ≥ d_p - 16e`
  have hA0 : H h {D p a r} ∅ - 16 * e ≤ H h {D i a (r + 1)} ∅ := by
    have m1 := hp.MI_mono_left {X i} ({Z i j} ∪ {D j a r}) ({Z i k} ∪ {D k a r})
    have m2 := (ineq5 hp hI hB hδe hδ0 hpi).1
    rw [f0]
    by_cases hpk : p = k
    · subst hpk; ac_norm; linarith
    · have m3 := hp.MI_le_chain {X i} ({Z i p} ∪ {D p a r}) ({Z i k} ∪ {D k a r})
      have m4 := ineq7 hp hI hB hδe hδ0 hpi hki hpk
      ac_norm; linarith
  have z1 := hp.MI_le_var {D i a (r + 1)} {X i} {Z i p}
  have z2 := MI_Z_X hp hI hB hδe hδ0 hpi
  have z3 := hp.H_le_H_empty {D p a r} {Z i p}
  ac_norm; linarith

/-- The cross bound `H(A_p | E_ip A_i) ≤ 83e`. -/
theorem lemma4_cross {h : Finset (Obs Sym) → ℝ} (hp : IsPoly h) {δ0 e : ℝ} (hI : ListI h δ0)
    (hδe : δ0 ≤ e) {a : Sym} {r : ℕ} (h8 : ∀ i, P8 h a r e i) {i p : Idx} (hip : i ≠ p) :
    H h {D p a (r + 1)} ({E i p} ∪ {D i a (r + 1)}) ≤ 83 * e := by
  obtain ⟨j, hji, hjp⟩ := Idx.exists_third i p
  have c1 := hp.H_trans {D p a (r + 1)} ({D j a r} ∪ {Z p j})
    ({E i p} ∪ {D i a (r + 1)} ∪ {Z i j})
  have c2 := hp.H_union_le {D j a r} {Z p j} ({E i p} ∪ {D i a (r + 1)} ∪ {Z i j})
  have c3 := hp.H_anti (A := {D j a r}) (B := {Z i j} ∪ {D i a (r + 1)})
    (B' := {E i p} ∪ {D i a (r + 1)} ∪ {Z i j}) (by sub_tac)
  have c4 := ((h8 i).2 j hji).2
  have c5 := hp.H_anti (A := {Z p j}) (B := {Z i j} ∪ {E i p})
    (B' := {E i p} ∪ {D i a (r + 1)} ∪ {Z i j}) (by sub_tac)
  have c6 := hI.ZE2 i j p ⟨hji.symm, hip, hjp⟩
  have c7 := ((h8 p).2 j hjp).1
  have c8 := hp.H_remove {D p a (r + 1)} ({E i p} ∪ {D i a (r + 1)}) {Z i j} ({X i} ∪ {X p})
  have c9 := hI.ZXX i j p ⟨hji.symm, hip, hjp⟩
  have d1 := hp.H_union_le {D p a (r + 1)} ({E i p} ∪ {D i a (r + 1)}) ({X i} ∪ {X p})
  have d2 := hp.H_union_le {E i p} {D i a (r + 1)} ({X i} ∪ {X p})
  have d3 := hI.EXX i p hip
  have d4 := hp.H_anti (A := {D p a (r + 1)}) (B := {X p}) (B' := {X i} ∪ {X p}) (by sub_tac)
  have d5 := hp.H_anti (A := {D i a (r + 1)}) (B := {X i}) (B' := {X i} ∪ {X p}) (by sub_tac)
  have d6 := (h8 i).1
  have d7 := (h8 p).1
  ac_norm; linarith

/-! ### Iterating the extension -/

section Iterate

variable {K : (Finset (Obs Sym) → ℝ) → Prop} (hK : AKClosed K) (hKp : ∀ h, K h → IsPoly h)
include hK hKp

/-- Processing a list of indices for a fixed symbol and level. -/
theorem lemma4_indices {δ0 e : ℝ} {a : Sym} {r : ℕ} (hδe : δ0 ≤ e) (hδ0 : 0 ≤ δ0) :
    ∀ (li : List Idx), li.Nodup → ∀ h, K h → ListI h δ0 → B1 h a r e →
      ∃ h', K h' ∧ AgreeOn h h' (fun x => ∀ k, x ≠ D k a (r + 1)) ∧ ListI h' δ0 ∧
        B1 h' a r e ∧ ∀ i ∈ li, P8 h' a r e i := by
  intro li
  induction li with
  | nil =>
    intro _ h hKh hI hB
    exact ⟨h, hKh, AgreeOn.refl _ _, hI, hB, by simp⟩
  | cons i li ih =>
    intro hnd h hKh hI hB
    obtain ⟨h1, hK1, hag1, hI1, hB1, h81⟩ := ih (List.nodup_cons.mp hnd).2 h hKh hI hB
    have hnot : i ∉ li := (List.nodup_cons.mp hnd).1
    obtain ⟨j, k, hji, hki, hjk⟩ := Idx.exists_two i
    obtain ⟨h2, hK2, hag2, hA, hAK⟩ := hK h1 hK1 ({X i} ∪ ({Z i j} ∪ {D j a r}))
      ({Z i k} ∪ {D k a r}) (D i a (r + 1)) (by simp) (by simp)
    have hag2' : AgreeOn h1 h2 (fun x => x ≠ D i a (r + 1)) := hag2
    have hI2 : ListI h2 δ0 := hI1.transfer hag2' (by intro x hx; exact hx _ _ _)
    have hB2 : B1 h2 a r e := hB1.transfer hag2' (by intro x hx; exact hx _ _ _)
      (by intro i'; simp)
    have h8i := lemma4_index (hKp h2 hK2) hI2 hB2 hδe hδ0 hji hki hjk hA hAK
    refine ⟨h2, hK2, hag1.trans hag2' (fun x hx => ⟨hx, hx i⟩), hI2, hB2, ?_⟩
    intro i' hi'
    rcases List.mem_cons.mp hi' with rfl | hi'
    · exact h8i
    · have hne : i' ≠ i := fun h => hnot (h ▸ hi')
      obtain ⟨p1, p2⟩ := h81 i' hi'
      refine ⟨?_, fun p hp' => ?_⟩
      · rw [hag2'.H (by simp [hne]) (by simp)]; exact p1
      · obtain ⟨q1, q2⟩ := p2 p hp'
        refine ⟨?_, ?_⟩
        · rw [hag2'.H (by simp [hne]) (by simp)]; exact q1
        · rw [hag2'.H (by simp) (by simp [hne])]; exact q2

/-- One symbol, one level: from `B1` at level `r` with bound `e` to `B1` at level `r+1`
and `B2` between `r` and `r+1`, both with bound `100 e`. -/
theorem lemma4_symbol {δ0 e : ℝ} {a : Sym} {r : ℕ} (hδe : δ0 ≤ e) (hδ0 : 0 ≤ δ0)
    (h : Finset (Obs Sym) → ℝ) (hKh : K h) (hI : ListI h δ0) (hB : B1 h a r e) :
    ∃ h', K h' ∧ AgreeOn h h' (fun x => ∀ k, x ≠ D k a (r + 1)) ∧
      B1 h' a (r + 1) (100 * e) ∧ B2 h' a r (100 * e) := by
  obtain ⟨h', hK', hag, hI', _, h8⟩ := lemma4_indices hK hKp hδe hδ0 (univ : Finset Idx).toList
    (Finset.nodup_toList _) h hKh hI hB
  have h8' : ∀ i, P8 h' a r e i := fun i => h8 i (by simp)
  have he : 0 ≤ e := le_trans hδ0 hδe
  refine ⟨h', hK', hag, ⟨fun i => ?_, fun i p hip => ?_⟩, fun i j hij => ?_⟩
  · have := (h8' i).1; linarith
  · have := lemma4_cross (hKp h' hK') hI' hδe h8' hip; linarith
  · obtain ⟨q1, q2⟩ := (h8' i).2 j (Ne.symm hij)
    constructor <;> linarith

/-- The bounds of Lemma 4 through position `N` with error `δ0`. -/
def L4Bounds (h : Finset (Obs Sym) → ℝ) (δ0 : ℝ) (N : ℕ) : Prop :=
  ∀ a : Sym, (∀ r ≤ N, B1 h a r (100 ^ r * δ0)) ∧ (∀ r < N, B2 h a r (100 ^ (r + 1) * δ0))

/-- Processing a list of symbols at level `N → N + 1`. -/
theorem lemma4_symbols {δ0 : ℝ} {N : ℕ} (hδ0 : 0 ≤ δ0) :
    ∀ (l : List Sym), l.Nodup → ∀ h, K h → ListI h δ0 → L4Bounds h δ0 N →
      ∃ h', K h' ∧ AgreeOn h h' (fun x => x.pos ≤ N) ∧ ListI h' δ0 ∧ L4Bounds h' δ0 N ∧
        ∀ a ∈ l, B1 h' a (N + 1) (100 ^ (N + 1) * δ0) ∧ B2 h' a N (100 ^ (N + 1) * δ0) := by
  intro l
  induction l with
  | nil =>
    intro _ h hKh hI hb
    exact ⟨h, hKh, AgreeOn.refl _ _, hI, hb, by simp⟩
  | cons a l ih =>
    intro hnd h hKh hI hb
    obtain ⟨h1, hK1, hag1, hI1, hb1, hl1⟩ := ih (List.nodup_cons.mp hnd).2 h hKh hI hb
    have hnot : a ∉ l := (List.nodup_cons.mp hnd).1
    have hδe : δ0 ≤ 100 ^ N * δ0 := le_mul_of_one_le_left hδ0 (one_le_pow₀ (by norm_num))
    obtain ⟨h2, hK2, hag2, hB1', hB2'⟩ :=
      lemma4_symbol hK hKp hδe hδ0 h1 hK1 hI1 ((hb1 a).1 N le_rfl)
    have hP : ∀ x : Obs Sym, NotD x → ∀ k, x ≠ D k a (N + 1) := fun x hx k => hx k a (N + 1)
    refine ⟨h2, hK2, hag1.trans hag2 ?_, hI1.transfer hag2 hP, ?_, ?_⟩
    · intro x hx
      refine ⟨hx, fun k hk => ?_⟩
      subst hk; simp [Obs.pos] at hx
    · intro b
      refine ⟨fun r hr => ((hb1 b).1 r hr).transfer hag2 hP ?_,
        fun r hr => ((hb1 b).2 r hr).transfer hag2 hP ?_ ?_⟩
      · intro i k; simp; omega
      · intro i k; simp; omega
      · intro i k; simp; omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [pow_succ', mul_assoc]; exact ⟨hB1', hB2'⟩
      · have hne : b ≠ a := fun h => hnot (h ▸ hb)
        obtain ⟨q1, q2⟩ := hl1 b hb
        refine ⟨q1.transfer hag2 hP ?_, q2.transfer hag2 hP ?_ ?_⟩
        · intro i k; simp [hne]
        · intro i k; simp
        · intro i k; simp [hne]

end Iterate

/-- **Lemma 4.** Every member of an `AKClosed` class of polymatroids can be extended, without
changing any coordinate involving only positions `≤ 2`, to observations `D_i(a, r)` for all
`r ≤ N` satisfying the bounds `100^r δ` and `100^(r+1) δ`. -/
theorem lemma4 (S : RuleSystem Sym) {K : (Finset (Obs Sym) → ℝ) → Prop} (hK : AKClosed K)
    (hKp : ∀ h, K h → IsPoly h) {h : Finset (Obs Sym) → ℝ} (hKh : K h) :
    ∀ N, 2 ≤ N → ∃ h', K h' ∧ AgreeOn h h' (fun x => x.pos ≤ 2) ∧
      L4Bounds h' (delta S h) N := by
  have hp := hKp h hKh
  have hδ0 := delta_nonneg S hp
  have hI := listI_of_delta S hp
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨h, hKh, AgreeOn.refl _ _, fun a => ⟨fun r hr => ⟨fun i => ?_, fun i j hij => ?_⟩,
      fun r hr i j hij => ⟨?_, ?_⟩⟩⟩
    · have h1 := val2_le_delta S hp a (Code2.D1 ⟨r, by omega⟩ i)
      have h2 : delta S h ≤ 100 ^ r * delta S h := le_mul_of_one_le_left hδ0 (one_le_pow₀ (by norm_num))
      exact le_trans h1 h2
    · have h1 := val2_le_delta S hp a (Code2.D2 ⟨r, by omega⟩ i j)
      simp only [Code2.val, ne_eq, hij, not_false_eq_true, ite_true] at h1
      have h2 : delta S h ≤ 100 ^ r * delta S h := le_mul_of_one_le_left hδ0 (one_le_pow₀ (by norm_num))
      exact le_trans h1 h2
    · have h1 := val2_le_delta S hp a (Code2.D3 ⟨r, by omega⟩ i j)
      simp only [Code2.val, ne_eq, hij, not_false_eq_true, ite_true] at h1
      have h2 : delta S h ≤ 100 ^ (r + 1) * delta S h :=
        le_mul_of_one_le_left hδ0 (one_le_pow₀ (by norm_num))
      exact le_trans h1 h2
    · have h1 := val2_le_delta S hp a (Code2.D4 ⟨r, by omega⟩ i j)
      simp only [Code2.val, ne_eq, hij, not_false_eq_true, ite_true] at h1
      have h2 : delta S h ≤ 100 ^ (r + 1) * delta S h :=
        le_mul_of_one_le_left hδ0 (one_le_pow₀ (by norm_num))
      exact le_trans h1 h2
  | succ N hN ih =>
    obtain ⟨h1, hK1, hag1, hb1⟩ := ih
    have hI1 : ListI h1 (delta S h) := hI.transfer hag1 (by
      intro x hx; cases x <;> simp [Obs.pos] at hx ⊢ <;> exact absurd rfl (hx _ _ _))
    obtain ⟨h2, hK2, hag2, _, hb2, hnew⟩ := lemma4_symbols hK hKp hδ0 (univ : Finset Sym).toList
      (Finset.nodup_toList _) h1 hK1 hI1 hb1
    refine ⟨h2, hK2, hag1.trans hag2 (fun x hx => ⟨hx, by omega⟩), fun a => ⟨fun r hr => ?_,
      fun r hr => ?_⟩⟩
    · rcases Nat.lt_or_ge r (N + 1) with hlt | hge
      · exact (hb2 a).1 r (by omega)
      · obtain rfl : r = N + 1 := by omega
        exact (hnew a (by simp)).1
    · rcases Nat.lt_or_ge r N with hlt | hge
      · exact (hb2 a).2 r hlt
      · obtain rfl : r = N := by omega
        exact (hnew a (by simp)).2

end CQC
