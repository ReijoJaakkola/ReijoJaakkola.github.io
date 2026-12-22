import OpenProblems.PBML.Syntax
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Theorem `mod:th:arity`, lower bound: one accessibility relation of variable arity

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:arity`, first two
paragraphs. Binary `ML(¬, ∩)` with relation symbols `R₀, …, R_{m-1}` (signature `bin m`) reduces
to `PML(p, ¬, ∩)` with one `(m + 2)`-ary symbol `S` (signature `one m`):

* `Rⱼ` becomes `pʲ S` in the Boolean relation terms (`trT`);
* `⟨T⟩ψ` becomes `⟨T*⟩(O ∧ ψ̂, D₁, …, D_m)` for fresh propositions `O = 0` and `Dᵢ = i`; the old
  propositions are shifted by `m + 1` (`tr`);
* the output is `O ∧ ⟨U⟩(⊤, D₁, …, D_m) ∧ φ̂` with `U = ¬(S ∩ ¬S)` (`red`).

Forward direction (`sat_red_of_sat`): the worlds of the binary model form `O`, new worlds `dᵢ`
form the singletons `Dᵢ`, and `pʲ S` holds of `(x, y, d₁, …, d_m)` exactly when `Rⱼ(x, y)`
(`fwd`). Distinct `(x, y, j)` give distinct native `S`-tuples, since the position of `d₁` determines
the shift (`rot_base_inj`).

Converse (`sat_of_sat_red`): for `x, y ∈ O`, `L(x, y)` is the set of truth vectors of
`(pʲ S)_{j < m}` on `(x, y, d₁, …, d_m)` as `dᵢ ∈ Dᵢ` vary. The binary model lives on
`O × {0, 1}^m`; the bits of `((x, u), (y, v))` are `v` if `v ∈ L(x, y)` and a fixed member of
`L(x, y)` otherwise (`bwd`), so the realized vectors are exactly `L(x, y)`.

`arity_lower`: the output is in `PML(p, ¬, ∩)` over one symbol of arity `m + 2`, has length at most
`(m + 3)(|φ| + 5)`, and is satisfiable (finitely satisfiable) iff `φ` is. The input consists of
the formula and its `m` relation symbols, so the bound is polynomial; a formula mentioning
`m` symbols has at least `m` nodes once its symbols are numbered from `0`. The manuscript assumes
`m ≥ 1`; the construction also covers `m = 0`. The NExpTime-hardness of binary `ML(¬, ∩)` is not
stated.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model)

namespace Arity

/-- The source signature: `m` binary symbols `R₀, …, R_{m-1}`. -/
abbrev bin (m : ℕ) : Sig := ⟨Fin m, fun _ => 0⟩

/-- The target signature: one symbol `S` of arity `m + 2`. -/
abbrev one (m : ℕ) : Sig := ⟨Unit, fun _ => m⟩

/-- The operators of `ML(¬, ∩)`. -/
def opsNegInter (o : TOp) : Prop := o = .neg ∨ o = .inter

/-- The operators of `PML(p, ¬, ∩)`. -/
def opsPNegInter (o : TOp) : Prop := o = .p ∨ o = .neg ∨ o = .inter

variable {m : ℕ}

open Classical

/-- `pᵏ T`. -/
def pw {σ : Sig} {n : ℕ} : ℕ → Term σ n → Term σ n
  | 0, T => T
  | k + 1, T => .p (pw k T)

/-- The symbol `S`. -/
def S : Term (one m) m := .atom ()

/-- The translation `T ↦ T*` of relation terms: `Rⱼ ↦ pʲ S`. The other operators do not occur in
`ML(¬, ∩)`; they are mapped arbitrarily. -/
def trT : {k : ℕ} → Term (bin m) k → Term (one m) m
  | _, .atom R => pw R.val S
  | _, .diag => S
  | _, .eqc _ _ => S
  | _, .p T => trT T
  | _, .s T => trT T
  | _, .neg T => .neg (trT T)
  | _, .inter T U => .inter (trT T) (trT U)

/-- The proposition `O`. -/
def O : Fml (one m) := .prop 0

/-- The proposition `Dᵢ₊₁`. -/
def D (i : Fin m) : Fml (one m) := .prop (i.val + 1)

/-- The arguments `(O ∧ ψ̂, D₁, …, D_m)`. -/
def targs (ψ : Fml (one m)) : Fin (m + 1) → Fml (one m) :=
  Fin.cons (.conj O ψ) D

/-- The translation of formulas. -/
def tr : Fml (bin m) → Fml (one m)
  | .prop P => .prop (P + m + 1)
  | .neg φ => .neg (tr φ)
  | .conj φ ψ => .conj (tr φ) (tr ψ)
  | .dia T args => .dia (trT T) (targs (tr (args 0)))

/-- `U = ¬(S ∩ ¬S)`. -/
def U : Term (one m) m := .neg (.inter S (.neg S))

/-- `⊤ = ¬(O ∧ ¬O)`. -/
def top : Fml (one m) := .neg (.conj O (.neg O))

/-- **The reduction**: `O ∧ ⟨U⟩(⊤, D₁, …, D_m) ∧ φ̂`. -/
def red (φ : Fml (bin m)) : Fml (one m) :=
  .conj O (.conj (.dia U (Fin.cons top D)) (tr φ))

/-! ### Terms -/

theorem ofNat_succ (n k : ℕ) : Fin.ofNat (n + 2) (k + 1) = Fin.ofNat (n + 2) k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one, Nat.add_mod k 1,
    Nat.mod_eq_of_lt (show 1 < n + 2 by omega)]

theorem ofNat_zero (n : ℕ) : Fin.ofNat (n + 2) 0 = 0 := rfl

theorem sem_pw {σ : Sig} {n : ℕ} {W : Type*} (M : Model σ W) (T : Term σ n) :
    ∀ (k : ℕ) (b : Fin (n + 2) → W),
      b ∈ (pw k T).sem M ↔ (fun i => b (i + Fin.ofNat (n + 2) k)) ∈ T.sem M
  | 0, b => by simp only [pw, ofNat_zero, add_zero]
  | k + 1, b => by
    simp only [pw, Term.sem, Set.mem_setOf_eq]
    rw [sem_pw M T k]
    have : (fun i => (b ∘ finRotate (n + 2)) (i + Fin.ofNat (n + 2) k)) =
        (fun i => b (i + Fin.ofNat (n + 2) (k + 1))) := by
      funext i
      rw [Function.comp_apply, finRotate_apply, ofNat_succ, add_assoc]
    rw [this]

/-- Evaluation of a Boolean combination of the `Rⱼ` on a vector of truth values. -/
def evalB (v : Fin m → Bool) : {k : ℕ} → Term (bin m) k → Prop
  | _, .atom R => v R = true
  | _, .diag => False
  | _, .eqc _ _ => False
  | _, .p T => evalB v T
  | _, .s T => evalB v T
  | _, .neg T => ¬ evalB v T
  | _, .inter T U => evalB v T ∧ evalB v U

theorem pair_eq {W : Type*} (b : Fin 2 → W) : ![b 0, b 1] = b := by
  funext i
  fin_cases i <;> rfl

/-- A binary term of `ML(¬, ∩)` is evaluated through the truth values of the `Rⱼ`. -/
theorem sem_iff_evalB {W : Type*} (M : Model (bin m) W) :
    ∀ {k : ℕ} (T : Term (bin m) k), T.Uses opsNegInter → ∀ b : Fin (k + 2) → W,
      b ∈ T.sem M ↔ evalB (fun j => decide (![b 0, b 1] ∈ M.rel j)) T := by
  intro k T
  induction T with
  | atom R =>
    intro _ b
    simp only [Term.sem, evalB, decide_eq_true_eq]
    rw [pair_eq]
  | diag => intro h; exact absurd h (by simp [Term.Uses, opsNegInter])
  | eqc i j => intro h; exact absurd h (by simp [Term.Uses, opsNegInter])
  | p T _ => intro h; exact absurd h.1 (by simp [opsNegInter])
  | s T _ => intro h; exact absurd h.1 (by simp [opsNegInter])
  | neg T ih =>
    intro h b
    simp only [Term.sem, Set.mem_compl_iff, evalB, ih h.2 b]
  | inter T U ihT ihU =>
    intro h b
    simp only [Term.sem, Set.mem_inter_iff, evalB, ihT h.2.1 b, ihU h.2.2 b]

/-- A translated term is evaluated through the truth values of the `pʲ S`. -/
theorem sem_trT_iff {V : Type*} (N : Model (one m) V) :
    ∀ {k : ℕ} (T : Term (bin m) k), T.Uses opsNegInter → ∀ c : Fin (m + 2) → V,
      c ∈ (trT T).sem N ↔ evalB (fun j => decide (c ∈ (pw j.val S).sem N)) T := by
  intro k T
  induction T with
  | atom R =>
    intro _ c
    simp only [trT, evalB, decide_eq_true_eq]
  | diag => intro h; exact absurd h (by simp [Term.Uses, opsNegInter])
  | eqc i j => intro h; exact absurd h (by simp [Term.Uses, opsNegInter])
  | p T _ => intro h; exact absurd h.1 (by simp [opsNegInter])
  | s T _ => intro h; exact absurd h.1 (by simp [opsNegInter])
  | neg T ih =>
    intro h c
    simp only [trT, Term.sem, Set.mem_compl_iff, evalB, ih h.2 c]
  | inter T U ihT ihU =>
    intro h c
    simp only [trT, Term.sem, Set.mem_inter_iff, evalB, ihT h.2.1 c, ihU h.2.2 c]

/-- Terms of `ML(¬, ∩)` are binary. -/
theorem index_eq_zero : ∀ {k : ℕ} (T : Term (bin m) k), T.Uses opsNegInter → k = 0
  | _, .atom _, _ => rfl
  | _, .diag, h => absurd h (by simp [Term.Uses, opsNegInter])
  | _, .eqc _ _, h => absurd h (by simp [Term.Uses, opsNegInter])
  | _, .p _, h => absurd h.1 (by simp [opsNegInter])
  | _, .s _, h => absurd h.1 (by simp [opsNegInter])
  | _, .neg T, h => index_eq_zero T h.2
  | _, .inter T _, h => index_eq_zero T h.2.1

theorem sat_targs {V : Type*} (N : Model (one m) V) (ψ : Fml (one m)) (c : Fin (m + 2) → V) :
    (∀ j, (targs ψ j).Sat N (c j.succ)) ↔
      (c 1 ∈ N.val 0 ∧ ψ.Sat N (c 1)) ∧ ∀ i : Fin m, c i.succ.succ ∈ N.val (i.val + 1) := by
  rw [Fin.forall_fin_succ]
  simp only [targs, Fin.cons_zero, Fin.cons_succ, Fml.Sat, O, D, Fin.succ_zero_eq_one]

/-! ### From a binary model to the polyadic one -/

section Forward

variable {W : Type*}

/-- The tuple `(x, y, d₁, …, d_m)`. -/
def fwdBase (x y : W) : Fin (m + 2) → W ⊕ Fin m :=
  Fin.cons (Sum.inl x) (Fin.cons (Sum.inl y) Sum.inr)

/-- The polyadic model: the worlds as `O`, new singletons `Dᵢ`, and `pʲ S` true of
`(x, y, d₁, …, d_m)` exactly when `Rⱼ(x, y)`. -/
def fwd (M : Model (bin m) W) : Model (one m) (W ⊕ Fin m) where
  rel _ := {c | ∃ (j : Fin m) (x y : W), ![x, y] ∈ M.rel j ∧
    c = fun i => fwdBase x y (i + Fin.ofNat (m + 2) j.val)}
  val P := match P with
    | 0 => Set.range Sum.inl
    | P + 1 => if h : P < m then {Sum.inr ⟨P, h⟩} else Sum.inl '' M.val (P - m)

theorem fwdBase_eq_inr {x y : W} {k : Fin (m + 2)} {i : Fin m} (h : fwdBase x y k = Sum.inr i) :
    k = i.succ.succ := by
  induction k using Fin.cases with
  | zero => simp [fwdBase] at h
  | succ k =>
    induction k using Fin.cases with
    | zero => simp [fwdBase] at h
    | succ k => simp only [fwdBase, Fin.cons_succ, Sum.inr.injEq] at h; rw [h]

/-- Distinct `(x, y, j)` give distinct native `S`-tuples. -/
theorem rot_base_inj {x y x' y' : W} {j j' : Fin m}
    (h : (fun i => fwdBase x y (i + Fin.ofNat (m + 2) j.val)) =
      (fun i => fwdBase x' y' (i + Fin.ofNat (m + 2) j'.val))) :
    j = j' ∧ x = x' ∧ y = y' := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  set J : Fin (m + 2) := Fin.ofNat (m + 2) j.val with hJ
  set J' : Fin (m + 2) := Fin.ofNat (m + 2) j'.val with hJ'
  have h2 : ((⟨0, hm⟩ : Fin m).succ.succ : Fin (m + 2)) - J + J = (⟨0, hm⟩ : Fin m).succ.succ := by
    abel
  have hk := congrFun h (((⟨0, hm⟩ : Fin m).succ.succ : Fin (m + 2)) - J)
  rw [h2] at hk
  have hk' : fwdBase x' y' ((⟨0, hm⟩ : Fin m).succ.succ - J + J') = Sum.inr ⟨0, hm⟩ := by
    rw [← hk]; simp only [fwdBase, Fin.cons_succ]
  have hJJ : J = J' := by
    have := fwdBase_eq_inr hk'
    have h3 : (⟨0, hm⟩ : Fin m).succ.succ - J + J' - (⟨0, hm⟩ : Fin m).succ.succ = 0 := by
      rw [this]; abel
    have h4 : J' - J = 0 := by rw [← h3]; abel
    exact (sub_eq_zero.1 h4).symm
  have hjj : j = j' := by
    apply Fin.ext
    have h5 := congrArg Fin.val hJJ
    have hj1 := j.isLt
    have hj2 := j'.isLt
    simp only [hJ, hJ', Fin.val_ofNat] at h5
    rwa [Nat.mod_eq_of_lt (show j.val < m + 2 by omega),
      Nat.mod_eq_of_lt (show j'.val < m + 2 by omega)] at h5
  rw [← hJJ] at h
  have e0 := congrFun h (0 - J)
  have e1 := congrFun h (1 - J)
  simp only [sub_add_cancel] at e0 e1
  simp only [fwdBase, Fin.cons_zero, Fin.cons_one, Sum.inl.injEq] at e0 e1
  exact ⟨hjj, e0, e1⟩

theorem mem_pw_fwd (M : Model (bin m) W) (x y : W) (j : Fin m) :
    fwdBase x y ∈ (pw j.val S).sem (fwd M) ↔ ![x, y] ∈ M.rel j := by
  rw [sem_pw]
  simp only [S, Term.sem, fwd, Set.mem_setOf_eq]
  constructor
  · rintro ⟨j', x', y', hR, hc⟩
    obtain ⟨rfl, rfl, rfl⟩ := rot_base_inj hc
    exact hR
  · intro hR
    exact ⟨j, x, y, hR, rfl⟩

theorem fwd_val_D (M : Model (bin m) W) (i : Fin m) (v : W ⊕ Fin m) :
    v ∈ (fwd M).val (i.val + 1) ↔ v = Sum.inr i := by
  simp [fwd, i.isLt]

theorem fwd_val_O (M : Model (bin m) W) (v : W ⊕ Fin m) :
    v ∈ (fwd M).val 0 ↔ ∃ x, v = Sum.inl x := by
  simp [fwd, eq_comm]

theorem fwd_val_shift (M : Model (bin m) W) (P : ℕ) (x : W) :
    Sum.inl x ∈ (fwd M).val (P + m + 1) ↔ x ∈ M.val P := by
  simp [fwd]

/-- **Truth lemma** for the forward model. -/
theorem fwd_truth (M : Model (bin m) W) :
    ∀ φ : Fml (bin m), φ.Uses opsNegInter → ∀ x : W, (tr φ).Sat (fwd M) (Sum.inl x) ↔ φ.Sat M x := by
  intro φ
  induction φ with
  | prop P => intro _ x; exact fwd_val_shift M P x
  | neg φ ih => intro h x; simp only [tr, Fml.Sat, ih h x]
  | conj φ ψ ihφ ihψ => intro h x; simp only [tr, Fml.Sat, ihφ h.1 x, ihψ h.2 x]
  | @dia k T args ih =>
    intro h x
    obtain rfl := index_eq_zero T h.1
    simp only [tr, Fml.Sat]
    constructor
    · rintro ⟨c, hc, h0, hargs⟩
      rw [sat_targs] at hargs
      obtain ⟨⟨hO, hψ⟩, hD⟩ := hargs
      obtain ⟨y, hy⟩ := (fwd_val_O M _).1 hO
      have hcb : c = fwdBase x y := by
        funext k
        induction k using Fin.cases with
        | zero => simpa [fwdBase] using h0
        | succ k =>
          induction k using Fin.cases with
          | zero => simpa [fwdBase] using hy
          | succ i => simpa [fwdBase] using (fwd_val_D M i _).1 (hD i)
      subst hcb
      rw [hy] at hψ
      refine ⟨![x, y], ?_, rfl, fun j => ?_⟩
      · rw [sem_iff_evalB M T h.1]
        rw [sem_trT_iff (fwd M) T h.1] at hc
        have hfun : (fun j : Fin m => decide (fwdBase x y ∈ (pw j.val S).sem (fwd M))) =
            fun j => decide (![![x, y] 0, ![x, y] 1] ∈ M.rel j) := by
          funext j
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          exact decide_eq_decide.2 (mem_pw_fwd M x y j)
        rwa [hfun] at hc
      · have hj : j = 0 := Fin.fin_one_eq_zero j
        subst hj
        exact (ih 0 (h.2 0) y).1 hψ
    · rintro ⟨b, hb, h0, hargs⟩
      refine ⟨fwdBase x (b 1), ?_, by simp [fwdBase], ?_⟩
      · rw [sem_trT_iff (fwd M) T h.1]
        rw [sem_iff_evalB M T h.1, h0] at hb
        have hfun : (fun j : Fin m => decide (fwdBase x (b 1) ∈ (pw j.val S).sem (fwd M))) =
            fun j => decide (![x, b 1] ∈ M.rel j) := by
          funext j
          exact decide_eq_decide.2 (mem_pw_fwd M x (b 1) j)
        rw [hfun]
        exact hb
      · rw [sat_targs]
        refine ⟨⟨(fwd_val_O M _).2 ⟨b 1, by simp [fwdBase]⟩, ?_⟩, fun i => ?_⟩
        · have h1 : fwdBase (m := m) x (b 1) 1 = Sum.inl (b 1) := by simp [fwdBase]
          rw [h1]
          exact (ih 0 (h.2 0) (b 1)).2 (hargs 0)
        · exact (fwd_val_D M i _).2 (by simp [fwdBase])

theorem sat_red_of_sat (M : Model (bin m) W) {φ : Fml (bin m)} (hφ : φ.Uses opsNegInter) {w : W}
    (hw : φ.Sat M w) : (red φ).Sat (fwd M) (Sum.inl w) := by
  refine ⟨(fwd_val_O M _).2 ⟨w, rfl⟩, ⟨fwdBase w w, ?_, by simp [fwdBase], fun j => ?_⟩,
    (fwd_truth M φ hφ w).2 hw⟩
  · simp [U, S, Term.sem]
  · induction j using Fin.cases with
    | zero => simp [top, O, Fml.Sat]
    | succ i => exact (fwd_val_D M i _).2 (by simp [fwdBase])

end Forward

/-! ### From the polyadic model back to a binary one -/

section Backward

variable {V : Type*} (N : Model (one m) V)

/-- The tuple `(x, y, d₁, …, d_m)`. -/
def tup (x y : V) (d : Fin m → V) : Fin (m + 2) → V := Fin.cons x (Fin.cons y d)

/-- The truth values of `pʲ S` on a tuple. -/
noncomputable def bits (c : Fin (m + 2) → V) : Fin m → Bool :=
  fun j => decide (c ∈ (pw j.val S).sem N)

/-- The markers `dᵢ ∈ Dᵢ`. -/
def Good (d : Fin m → V) : Prop := ∀ i, d i ∈ N.val (i.val + 1)

/-- `L(x, y)`: the realized truth vectors. -/
def L (x y : V) : Set (Fin m → Bool) := {v | ∃ d, Good N d ∧ bits N (tup x y d) = v}

open Classical in
/-- The bits of `((x, u), (y, v))`: `v` if `v ∈ L(x, y)`, a fixed member of `L(x, y)` otherwise. -/
noncomputable def sel (hne : ∃ d, Good N d) (x y : V) (v : Fin m → Bool) : Fin m → Bool :=
  if v ∈ L N x y then v else bits N (tup x y (Classical.choose hne))

theorem sel_mem (hne : ∃ d, Good N d) (x y : V) (v : Fin m → Bool) : sel N hne x y v ∈ L N x y := by
  unfold sel
  split_ifs with h
  · exact h
  · exact ⟨_, Classical.choose_spec hne, rfl⟩

theorem sel_of_mem (hne : ∃ d, Good N d) {x y : V} {v : Fin m → Bool} (h : v ∈ L N x y) :
    sel N hne x y v = v := by
  unfold sel
  rw [ite_eq_left_iff]
  intro hn
  exact absurd h hn

/-- The binary model on `O × {0, 1}^m`. -/
noncomputable def bwd (hne : ∃ d, Good N d) :
    Model (bin m) ({x : V // x ∈ N.val 0} × (Fin m → Bool)) where
  rel j := {b | sel N hne (b 0).1.1 (b 1).1.1 (b 1).2 j = true}
  val P := {z | z.1.1 ∈ N.val (P + m + 1)}

/-- **Truth lemma** for the backward model. -/
theorem bwd_truth (hne : ∃ d, Good N d) :
    ∀ φ : Fml (bin m), φ.Uses opsNegInter →
      ∀ z : {x : V // x ∈ N.val 0} × (Fin m → Bool), φ.Sat (bwd N hne) z ↔ (tr φ).Sat N z.1.1 := by
  intro φ
  induction φ with
  | prop P => intro _ z; rfl
  | neg φ ih => intro h z; simp only [tr, Fml.Sat, ih h z]
  | conj φ ψ ihφ ihψ => intro h z; simp only [tr, Fml.Sat, ihφ h.1 z, ihψ h.2 z]
  | @dia k T args ih =>
    intro h z
    obtain rfl := index_eq_zero T h.1
    simp only [tr, Fml.Sat]
    constructor
    · rintro ⟨b, hb, h0, hargs⟩
      rw [sem_iff_evalB _ T h.1] at hb
      have hsel : (fun j => decide (![b 0, b 1] ∈ (bwd N hne).rel j)) =
          sel N hne (b 0).1.1 (b 1).1.1 (b 1).2 := by
        funext j
        simp [bwd]
      rw [hsel, h0] at hb
      obtain ⟨d, hd, hbits⟩ := sel_mem N hne z.1.1 (b 1).1.1 (b 1).2
      refine ⟨tup z.1.1 (b 1).1.1 d, ?_, by simp [tup], ?_⟩
      · rw [sem_trT_iff N T h.1]
        rw [← hbits] at hb
        exact hb
      · rw [sat_targs]
        simp only [tup, Fin.cons_one, Fin.cons_zero, Fin.cons_succ]
        refine ⟨⟨(b 1).1.2, ?_⟩, fun i => hd i⟩
        exact (ih 0 (h.2 0) (b 1)).1 (hargs 0)
    · rintro ⟨c, hc, h0, hargs⟩
      rw [sat_targs] at hargs
      obtain ⟨⟨hO, hψ⟩, hD⟩ := hargs
      rw [sem_trT_iff N T h.1] at hc
      have hct : c = tup z.1.1 (c 1) fun i => c i.succ.succ := by
        funext k
        induction k using Fin.cases with
        | zero => simpa [tup] using h0
        | succ k =>
          induction k using Fin.cases with
          | zero => simp [tup]
          | succ i => simp [tup]
      set v := bits N c with hv
      have hvL : v ∈ L N z.1.1 (c 1) := ⟨fun i => c i.succ.succ, hD, by rw [hv, ← hct]⟩
      let z' : {x : V // x ∈ N.val 0} × (Fin m → Bool) := (⟨c 1, hO⟩, v)
      refine ⟨![z, z'], ?_, rfl, fun j => ?_⟩
      · rw [sem_iff_evalB _ T h.1]
        have hfun : (fun j => decide (![![z, z'] 0, ![z, z'] 1] ∈ (bwd N hne).rel j)) = v := by
          funext j
          simp [bwd, z', sel_of_mem N hne hvL]
        rw [hfun]
        exact hc
      · have hj : j = 0 := Fin.fin_one_eq_zero j
        subst hj
        exact (ih 0 (h.2 0) z').2 hψ

theorem sat_of_sat_red {φ : Fml (bin m)} (hφ : φ.Uses opsNegInter) {v₀ : V}
    (h : (red φ).Sat N v₀) :
    ∃ hne : ∃ d, Good N d, ∃ z : {x : V // x ∈ N.val 0} × (Fin m → Bool),
      φ.Sat (bwd N hne) z := by
  obtain ⟨hO, ⟨c, -, -, hargs⟩, htr⟩ := h
  have hne : ∃ d, Good N d := ⟨fun i => c i.succ.succ, fun i => hargs i.succ⟩
  exact ⟨hne, (⟨v₀, hO⟩, fun _ => false), (bwd_truth N hne φ hφ _).2 htr⟩

end Backward

/-! ### Size and fragment -/

theorem size_pw {σ : Sig} {n : ℕ} (T : Term σ n) : ∀ k, (pw k T).size = T.size + k
  | 0 => rfl
  | k + 1 => by simp only [pw, Term.size, size_pw T k]; omega

theorem size_trT : ∀ {k : ℕ} (T : Term (bin m) k), (trT T).size ≤ (m + 1) * T.size
  | _, .atom R => by
    simp only [trT, size_pw, S, Term.size]
    have := R.isLt
    nlinarith
  | _, .diag => by simp [trT, S, Term.size]
  | _, .eqc _ _ => by simp [trT, S, Term.size]
  | _, .p T => by
    have := size_trT T
    simp only [trT, Term.size]
    nlinarith
  | _, .s T => by
    have := size_trT T
    simp only [trT, Term.size]
    nlinarith
  | _, .neg T => by
    have := size_trT T
    simp only [trT, Term.size]
    nlinarith
  | _, .inter T U => by
    have := size_trT T
    have := size_trT U
    simp only [trT, Term.size]
    nlinarith

theorem size_targs (ψ : Fml (one m)) : ∑ j, (targs ψ j).size = ψ.size + 1 + 1 + m := by
  rw [Fin.sum_univ_succ]
  simp [targs, O, D, Fml.size]
  omega

theorem size_tr : ∀ φ : Fml (bin m), (tr φ).size ≤ (m + 3) * φ.size
  | .prop _ => by simp [tr, Fml.size]
  | .neg φ => by
    have := size_tr φ
    simp only [tr, Fml.size]
    nlinarith
  | .conj φ ψ => by
    have := size_tr φ
    have := size_tr ψ
    simp only [tr, Fml.size]
    nlinarith
  | .dia T args => by
    have h1 := size_trT T
    have h2 := size_tr (args 0)
    have h3 : (args 0).size ≤ ∑ j, (args j).size :=
      Finset.single_le_sum (f := fun j => (args j).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ 0)
    simp only [tr, Fml.size, size_targs]
    nlinarith

theorem size_red (φ : Fml (bin m)) : (red φ).size ≤ (m + 3) * (φ.size + 5) := by
  have h := size_tr φ
  have hs : ∑ j, ((Fin.cons top D : Fin (m + 1) → Fml (one m)) j).size = 5 + m := by
    rw [Fin.sum_univ_succ]
    simp [top, O, D, Fml.size]
  simp only [red, Fml.size, hs, U, S, Term.size, O]
  nlinarith

theorem uses_pw {σ : Sig} {n : ℕ} {T : Term σ n} (hT : T.Uses opsPNegInter) :
    ∀ k, (pw k T).Uses opsPNegInter
  | 0 => hT
  | k + 1 => ⟨Or.inl rfl, uses_pw hT k⟩

theorem uses_trT : ∀ {k : ℕ} (T : Term (bin m) k), T.Uses opsNegInter → (trT T).Uses opsPNegInter
  | _, .atom R, _ => uses_pw (T := S) (by simp [S, Term.Uses]) R.val
  | _, .diag, h => absurd h (by simp [Term.Uses, opsNegInter])
  | _, .eqc _ _, h => absurd h (by simp [Term.Uses, opsNegInter])
  | _, .p _, h => absurd h.1 (by simp [opsNegInter])
  | _, .s _, h => absurd h.1 (by simp [opsNegInter])
  | _, .neg T, h => ⟨Or.inr (Or.inl rfl), uses_trT T h.2⟩
  | _, .inter T U, h => ⟨Or.inr (Or.inr rfl), uses_trT T h.2.1, uses_trT U h.2.2⟩

theorem uses_tr : ∀ φ : Fml (bin m), φ.Uses opsNegInter → (tr φ).Uses opsPNegInter
  | .prop _, _ => trivial
  | .neg φ, h => uses_tr φ h
  | .conj φ ψ, h => ⟨uses_tr φ h.1, uses_tr ψ h.2⟩
  | .dia T args, h => by
    refine ⟨uses_trT T h.1, fun j => ?_⟩
    induction j using Fin.cases with
    | zero => exact ⟨trivial, uses_tr (args 0) (h.2 0)⟩
    | succ i => trivial

/-- **Theorem `mod:th:arity`, lower bound.** For a formula `φ` of binary `ML(¬, ∩)` over the
symbols `R₀, …, R_{m-1}`, `red φ` is a formula of `PML(p, ¬, ∩)` over one `(m + 2)`-ary symbol, of
length at most `(m + 3)(|φ| + 5)`, and it is satisfiable, respectively finitely satisfiable, iff
`φ` is. -/
theorem arity_lower (φ : Fml (bin m)) (hφ : φ.Uses opsNegInter) :
    (red φ).Uses opsPNegInter ∧ (red φ).size ≤ (m + 3) * (φ.size + 5) ∧
      (Satisfiable.{u} (red φ) ↔ Satisfiable.{u} φ) ∧
      (FinSatisfiable (red φ) ↔ FinSatisfiable φ) := by
  refine ⟨⟨trivial, ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), trivial, Or.inr (Or.inl rfl),
    trivial⟩, fun j => ?_⟩, uses_tr φ hφ⟩, size_red φ, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · induction j using Fin.cases with
    | zero => trivial
    | succ i => trivial
  · rintro ⟨V, -, N, v₀, h⟩
    obtain ⟨hne, z, hz⟩ := sat_of_sat_red N hφ h
    exact ⟨_, ⟨z⟩, bwd N hne, z, hz⟩
  · rintro ⟨W, -, M, w, hw⟩
    exact ⟨W ⊕ Fin m, ⟨Sum.inl w⟩, fwd M, _, sat_red_of_sat M hφ hw⟩
  · rintro ⟨V, hV, N, v₀, h⟩
    obtain ⟨hne, z, hz⟩ := sat_of_sat_red N hφ h
    classical
    exact ⟨_, inferInstance, bwd N hne, z, hz⟩
  · rintro ⟨W, hW, M, w, hw⟩
    exact ⟨W ⊕ Fin m, inferInstance, fwd M, _, sat_red_of_sat M hφ hw⟩

end Arity

end PBML

end OpenProblems
