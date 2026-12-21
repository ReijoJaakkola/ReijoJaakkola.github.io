import Dissertation.UGF1.Model
import Mathlib.Data.Fintype.Prod

/-!
# UGF₁ (manuscript 005): separating eliminated pairs

§3.3–3.4 of 005:

* type separators (Definition `int:def:pairsep`, `IsSep`);
* the formulas `D^i_π`, `H^i`, `Θ^i_T` (equations `int:eq:D`, `int:eq:H`, `int:eq:thetaT`);
* Lemmas `int:lem:live` (second part), `int:lem:round`, `int:lem:visibility`, `int:lem:pairsep`;
* Proposition `int:prop:separator`.

Separators are `τ`-formulas over the common symbols `S0`, written in a fixed pool of `w`
variables `0, …, w-1`, where `w` bounds the guards of the chase requirements. A separator for a
pair is given for every free variable `x < w` of the pool (`IsSep`). In `Θ_T(v)` the positions of
`T` use the variables `v, v+1, …` of the pool, counted cyclically (`pv`).

**Reading of `𝒯`.** In 005's equation `int:eq:delta`, `𝒯` is the set of admissible, uniformly
`σ₀`-live, nonsingleton left tables that witness the failed constraint with first type `π`. Here
`𝒯` is also restricted to tables whose 1-types are all admissible (`∈ Π_L`), since `D^i_{π_j}` is
only meaningful for `π_j ∈ Π_L`. 005 uses `𝒯` only for tables realized in models of `φ_L`, whose
1-types are admissible, so the restriction loses nothing. Visibility (Lemma
`int:lem:visibility`) is stated for such tables.

**The failing constraint.** When a pair is defective, `leftSep` uses a chosen failing left chase
requirement (`Classical.choose`). A right failure is handled by exchanging the sides and negating,
as 005 says after Lemma `int:lem:round`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

variable {τ : Vocab}

/-! ### Unary formulas over the common symbols -/

/-- A UGF₁ formula over `S0` with at most the free variable `x`. -/
def Unary (S0 : Finset τ.Sym) (x : ℕ) (φ : Fml τ ℕ) : Prop :=
  φ.IsUGF1 ∧ φ.freeVars ⊆ {x} ∧ φ.syms ⊆ ↑S0

theorem boolComb_syms {V : Type} {P : Fml τ V → Prop} {S : Set τ.Sym}
    (hP : ∀ ψ, P ψ → ψ.syms ⊆ S) {φ : Fml τ V} (h : BoolComb P φ) : φ.syms ⊆ S := by
  induction h with
  | base hp => exact hP _ hp
  | neg _ ih => exact ih
  | conj _ _ ih1 ih2 => exact Set.union_subset ih1 ih2

section Unary

variable {S0 : Finset τ.Sym} {x : ℕ}

theorem Unary.piece {φ : Fml τ ℕ} (h : Unary S0 x φ) : Piece {x} φ :=
  piece_of_card_le_one h.1 h.2.1 ((Finset.card_le_card h.2.1).trans (by simp))

theorem unary_of_boolComb {φ : Fml τ ℕ} (hb : BoolComb (Unary S0 x) φ) : Unary S0 x φ := by
  have hp : BoolComb (Piece {x}) φ := hb.mono fun ψ h => h.piece
  exact ⟨isUGF1_of_boolComb hp, hp.freeVars_subset, boolComb_syms (fun ψ h => h.2.2) hb⟩

theorem unary_eq : Unary S0 x (eq x x) :=
  ⟨isUGF1_atom trivial, by simp [freeVars], by simp [syms]⟩

theorem unary_conjL {l : List (Fml τ ℕ)} (h : ∀ φ ∈ l, Unary S0 x φ) : Unary S0 x (conjL x l) :=
  unary_of_boolComb (boolComb_bigConj (.base unary_eq) l fun φ hφ => .base (h φ hφ))

theorem unary_disjL {l : List (Fml τ ℕ)} (h : ∀ φ ∈ l, Unary S0 x φ) : Unary S0 x (disjL x l) :=
  unary_of_boolComb (boolComb_bigDisj (.neg (.base unary_eq)) l fun φ hφ => .base (h φ hφ))

theorem unary_disj {φ ψ : Fml τ ℕ} (h1 : Unary S0 x φ) (h2 : Unary S0 x ψ) :
    Unary S0 x (disj φ ψ) :=
  unary_of_boolComb (boolComb_disj (.base h1) (.base h2))

theorem unary_neg {φ : Fml τ ℕ} (h : Unary S0 x φ) : Unary S0 x (neg φ) :=
  unary_of_boolComb (.neg (.base h))

theorem unary_of_sentence {φ : Fml τ ℕ} (h1 : φ.IsUGF1) (h2 : φ.IsSentence)
    (h3 : φ.syms ⊆ ↑S0) : Unary S0 x φ :=
  ⟨h1, by rw [show φ.freeVars = ∅ from h2]; exact Finset.empty_subset _, h3⟩

/-- `E x. φ` for unary `φ` is a UGF₁ sentence over `S0`. -/
theorem exU_ok {φ : Fml τ ℕ} (h : Unary S0 x φ) :
    (exU x φ).IsUGF1 ∧ (exU x φ).IsSentence ∧ (exU x φ).syms ⊆ ↑S0 := by
  refine ⟨isUGF1_exU h.1 h.2.1, freeVars_exU h.2.1, ?_⟩
  show (∅ ∪ φ.syms : Set τ.Sym) ⊆ ↑S0
  rw [Set.empty_union]
  exact h.2.2

theorem syms_botS (y : ℕ) : (botS y : Fml τ ℕ).syms = ∅ := by
  simp [botS, topS, exU, syms]

theorem syms_topS (y : ℕ) : (topS y : Fml τ ℕ).syms = ∅ := by
  simp [topS, exU, syms]

theorem disjS_ok {l : List (Fml τ ℕ)} (h : ∀ φ ∈ l, φ.IsUGF1 ∧ φ.IsSentence ∧ φ.syms ⊆ ↑S0) :
    (disjS x l).IsUGF1 ∧ (disjS x l).IsSentence ∧ (disjS x l).syms ⊆ ↑S0 := by
  obtain ⟨h1, h2⟩ := isUGF1_disjS (x := x) l fun φ hφ => ⟨(h φ hφ).1, (h φ hφ).2.1⟩
  exact ⟨h1, h2, syms_bigDisj (by rw [syms_botS]; exact Set.empty_subset _) l
    fun φ hφ => (h φ hφ).2.2⟩

theorem conjS_ok {l : List (Fml τ ℕ)} (h : ∀ φ ∈ l, φ.IsUGF1 ∧ φ.IsSentence ∧ φ.syms ⊆ ↑S0) :
    (conjS x l).IsUGF1 ∧ (conjS x l).IsSentence ∧ (conjS x l).syms ⊆ ↑S0 := by
  obtain ⟨h1, h2⟩ := isUGF1_conjS (x := x) l fun φ hφ => ⟨(h φ hφ).1, (h φ hφ).2.1⟩
  exact ⟨h1, h2, syms_bigConj (by rw [syms_topS]; exact Set.empty_subset _) l
    fun φ hφ => (h φ hφ).2.2⟩

end Unary

/-! ### The variable pool -/

/-- Position `j` of the variable pool of size `w`, counted cyclically from `v`. -/
def pv (w v j : ℕ) : ℕ := if v + j < w then v + j else v + j - w

theorem pv_lt {w v j : ℕ} (hv : v < w) (hj : j < w) : pv w v j < w := by
  unfold pv
  split_ifs <;> omega

theorem pv_zero {w v : ℕ} (hv : v < w) : pv w v 0 = v := by
  simp [pv, hv]

theorem pv_inj {w v j j' : ℕ} (hv : v < w) (hj : j < w) (hj' : j' < w)
    (h : pv w v j = pv w v j') : j = j' := by
  unfold pv at h
  split_ifs at h <;> omega

/-- The variable of position `j` of a table at `v`. -/
def xv (w v : ℕ) {k : ℕ} (j : Fin (k + 1)) : ℕ := pv w v j

theorem xv_zero {w v k : ℕ} (hv : v < w) : xv w v (0 : Fin (k + 1)) = v := pv_zero hv

theorem xv_lt {w v k : ℕ} (hv : v < w) (hk : k + 1 ≤ w) (j : Fin (k + 1)) : xv w v j < w :=
  pv_lt hv (by have := j.2; omega)

theorem xv_inj {w v k : ℕ} (hv : v < w) (hk : k + 1 ≤ w) :
    Function.Injective (xv w v : Fin (k + 1) → ℕ) := fun j j' h =>
  Fin.ext (pv_inj hv (by have := j.2; omega) (by have := j'.2; omega) h)

theorem image_comp_surj {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ] {f : α → β}
    (hf : Function.Surjective f) (g : β → γ) :
    Finset.univ.image (g ∘ f) = Finset.univ.image g := by
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨f a, rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, rfl⟩

namespace Setup

variable (S : Setup τ)

/-! ### Type separators -/

/-- A family of candidate separators: a formula for each pair and each variable. -/
abbrev SepFam (τ : Vocab) := Pair τ → ℕ → Fml τ ℕ

/-- **005, Definition `int:def:pairsep`.** `δ` is a type separator for `p`, in every variable `x`
of the pool. -/
def IsSep (p : Pair τ) (δ : ℕ → Fml τ ℕ) : Prop :=
  ∀ x < S.w, Unary S.S0 x (δ x) ∧
    (∀ (A : Type u) (J : (extV τ ℕ).Interp A) (s : ℕ → A), S.nL.HoldsAll J →
      tp1 J S.σL (s x) = p.1 → Sat (reduct J) (δ x) s) ∧
    (∀ (A : Type u) (J : (extV τ ℕ).Interp A) (s : ℕ → A), S.nR.HoldsAll J →
      tp1 J S.σR (s x) = p.2 → ¬ Sat (reduct J) (δ x) s)

/-- Separators for all pairs of admissible 1-types outside `Z`. -/
def SepsOK (Z : Finset (Pair τ)) (sep : SepFam τ) : Prop :=
  ∀ p : Pair τ, p.1 ∈ S.piL → p.2 ∈ S.piR → p ∉ Z → S.IsSep.{u} p (sep p)

variable {S}

/-- Exchanging the sides turns a type separator into its negation for the reversed pair. -/
theorem IsSep.swap {p : Pair τ} {δ : ℕ → Fml τ ℕ} (h : S.IsSep.{u} p δ) :
    S.swap.IsSep.{u} p.swap fun x => neg (δ x) := fun x hx =>
  ⟨unary_neg (h x hx).1, fun A J s hJ hs => (h x hx).2.2 A J s hJ hs,
    fun A J s hJ hs hsat => hsat ((h x hx).2.1 A J s hJ hs)⟩

theorem IsSep.of_swap {p : Pair τ} {δ : ℕ → Fml τ ℕ} (h : S.swap.IsSep.{u} p.swap δ) :
    S.IsSep.{u} p fun x => neg (δ x) := fun x hx =>
  ⟨unary_neg (h x hx).1, fun A J s hJ hs => (h x hx).2.2 A J s hJ hs,
    fun A J s hJ hs hsat => hsat ((h x hx).2.1 A J s hJ hs)⟩

theorem sepsOK_swap {Z : Finset (Pair τ)} {sep : SepFam τ} (h : S.SepsOK.{u} Z sep) :
    S.swap.SepsOK.{u} (swapZ Z) fun q x => neg (sep q.swap x) := by
  intro q h1 h2 hq
  have := IsSep.swap (h q.swap h2 h1 fun h' => hq (mem_swapZ.2 h'))
  rwa [Prod.swap_swap] at this

theorem swapZ_subset {Z : Finset (Pair τ)} (hZ : Z ⊆ S.Z0) : swapZ Z ⊆ S.swap.Z0 := by
  rw [← S.swapZ_Z0]
  intro q hq
  exact mem_swapZ.2 (hZ (mem_swapZ.1 hq))

/-! ### `D` and `H` -/

variable (S)

/-- `D^i_π(x)` (equation `int:eq:D`). -/
noncomputable def Dsep (Z : Finset (Pair τ)) (sep : SepFam τ) (π : Finset (extV τ ℕ).Sym)
    (x : ℕ) : Fml τ ℕ :=
  conjL x ((S.piR.filter fun π' => (π, π') ∉ Z).toList.map fun π' => sep (π, π') x)

/-- `dom Z`. -/
noncomputable def dom (Z : Finset (Pair τ)) : Finset (Finset (extV τ ℕ).Sym) := Z.image Prod.fst

/-- `H^i` (equation `int:eq:H`). -/
noncomputable def Hsep (Z : Finset (Pair τ)) (sep : SepFam τ) : Fml τ ℕ :=
  disjS 0 ((S.piL.filter fun π => π ∉ dom Z).toList.map fun π => exU 0 (S.Dsep Z sep π 0))

variable {S}

theorem w_pos (hS : S.OK) : 0 < S.w := hS.w1

theorem Dsep_unary {Z : Finset (Pair τ)} {sep : SepFam τ} (hsep : S.SepsOK.{u} Z sep)
    {π : Finset (extV τ ℕ).Sym} (hπ : π ∈ S.piL) {x : ℕ} (hx : x < S.w) :
    Unary S.S0 x (S.Dsep Z sep π x) := by
  refine unary_conjL fun φ hφ => ?_
  obtain ⟨π', hπ', rfl⟩ := List.mem_map.1 hφ
  rw [Finset.mem_toList, Finset.mem_filter] at hπ'
  exact (hsep (π, π') hπ hπ'.1 hπ'.2 x hx).1

theorem Hsep_ok (hS : S.OK) {Z : Finset (Pair τ)} {sep : SepFam τ} (hsep : S.SepsOK.{u} Z sep) :
    (S.Hsep Z sep).IsUGF1 ∧ (S.Hsep Z sep).IsSentence ∧ (S.Hsep Z sep).syms ⊆ ↑S.S0 := by
  refine disjS_ok fun φ hφ => ?_
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hφ
  rw [Finset.mem_toList, Finset.mem_filter] at hπ
  exact exU_ok (Dsep_unary hsep hπ.1 (w_pos hS))

/-- **005, Lemma `int:lem:round` (i).** -/
theorem round_i {Z : Finset (Pair τ)} {sep : SepFam τ} (hsep : S.SepsOK.{u} Z sep) {x : ℕ}
    (hx : x < S.w) {A : Type u} {J : (extV τ ℕ).Interp A} (hJ : S.nL.HoldsAll J) {s : ℕ → A}
    {π : Finset (extV τ ℕ).Sym} (hπ : π ∈ S.piL) (htp : tp1 J S.σL (s x) = π) :
    Sat (reduct J) (S.Dsep Z sep π x) s := by
  rw [Dsep, sat_conjL]
  intro φ hφ
  obtain ⟨π', hπ', rfl⟩ := List.mem_map.1 hφ
  rw [Finset.mem_toList, Finset.mem_filter] at hπ'
  exact (hsep (π, π') hπ hπ'.1 hπ'.2 x hx).2.1 A J s hJ htp

/-- **005, Lemma `int:lem:round` (ii).** -/
theorem round_ii (hS : S.OK) {Z : Finset (Pair τ)} {sep : SepFam τ} (hsep : S.SepsOK.{u} Z sep)
    {x : ℕ} (hx : x < S.w) {A : Type u} {J : (extV τ ℕ).Interp A} (hJ : S.nR.HoldsAll J)
    {s : ℕ → A} {π : Finset (extV τ ℕ).Sym} (hπ : π ∈ S.piL)
    (hD : Sat (reduct J) (S.Dsep Z sep π x) s) : (π, tp1 J S.σR (s x)) ∈ Z := by
  by_contra hno
  rw [Dsep, sat_conjL] at hD
  have hπ' := tp_mem_piR hS hJ (s x)
  exact (hsep (π, _) hπ hπ' hno x hx).2.2 A J s hJ rfl
    (hD _ (List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hπ', hno⟩), rfl⟩))

/-- **005, Lemma `int:lem:round` (iii)**, first assertion. -/
theorem round_iii_R (hS : S.OK) {Z : Finset (Pair τ)} {sep : SepFam τ}
    (hsep : S.SepsOK.{u} Z sep) {A : Type u} {J : (extV τ ℕ).Interp A} (hJ : S.nR.HoldsAll J)
    (s : ℕ → A) : ¬ Sat (reduct J) (S.Hsep Z sep) s := by
  rw [Hsep, sat_disjS]
  rintro ⟨φ, hφ, hsat⟩
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hφ
  rw [Finset.mem_toList, Finset.mem_filter] at hπ
  obtain ⟨t, ht⟩ := sat_exU.1 hsat
  have := round_ii hS hsep (w_pos hS) hJ hπ.1 ht
  exact hπ.2 (Finset.mem_image.2 ⟨_, this, rfl⟩)

/-- **005, Lemma `int:lem:round` (iii)**, second assertion. -/
theorem round_iii_L (hS : S.OK) {Z : Finset (Pair τ)} {sep : SepFam τ}
    (hsep : S.SepsOK.{u} Z sep) {A : Type u} {J : (extV τ ℕ).Interp A} (hJ : S.nL.HoldsAll J)
    (a : A) (ha : tp1 J S.σL a ∉ dom Z) (s : ℕ → A) : Sat (reduct J) (S.Hsep Z sep) s := by
  rw [Hsep, sat_disjS]
  refine ⟨_, List.mem_map.2 ⟨tp1 J S.σL a,
    Finset.mem_toList.2 (Finset.mem_filter.2 ⟨tp_mem_piL hS hJ a, ha⟩), rfl⟩, ?_⟩
  refine sat_exU.2 ⟨fun _ => a, ?_⟩
  exact round_i hsep (w_pos hS) hJ (tp_mem_piL hS hJ a)
    (by rw [upd_of_mem (Finset.mem_singleton_self 0)])

/-! ### Lemma `int:lem:live` and visibility -/

/-- **005, Lemma `int:lem:live`**, first assertion: if a guard is true under an assignment whose
support on the guard's variables has at least two elements, then that support is uniformly live:
the guard is a relational atom, and its tuple has exactly that support. -/
theorem live_of_guard {σ' : Vocab} {V : Type} [DecidableEq V] {α : Fml σ' V} (hα : α.IsAtomic)
    {A : Type u} {I : σ'.Interp A} {s : V → A} (hsat : Sat I α s)
    (h2 : 2 ≤ (α.freeVars.image s).card) :
    ∃ R ∈ α.syms, ∃ t : Fin (σ'.arity R) → A, I R t ∧
      Finset.univ.image t = α.freeVars.image s := by
  cases α with
  | rel R xs =>
    refine ⟨R, Set.mem_singleton R, s ∘ xs, hsat, ?_⟩
    ext a
    simp only [freeVars, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨xs i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  | eq x y =>
    exfalso
    have hxy : s x = s y := hsat
    have hsub : (({x, y} : Finset V).image s) ⊆ {s x} := by
      intro a ha
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ha
      obtain ⟨z, hz | hz, rfl⟩ := ha
      · rw [hz]
        exact Finset.mem_singleton_self _
      · rw [hz, ← hxy]
        exact Finset.mem_singleton_self _
    have hc := Finset.card_le_card hsub
    simp only [freeVars, Finset.card_singleton] at h2 hc
    omega
  | neg _ => exact absurd hα (by simp [IsAtomic])
  | conj _ _ => exact absurd hα (by simp [IsAtomic])
  | ex _ _ => exact absurd hα (by simp [IsAtomic])

/-- **005, Lemma `int:lem:live`**, second assertion: a nonsingleton table whose atoms are all
diagonal satisfies every universal requirement under every assignment onto its positions. -/
theorem adm_of_diag {n : NF (extV τ ℕ) ℕ} (hn : n.Good) {k : ℕ} (hk : 1 ≤ k)
    {t : Tab (extV τ ℕ) (k + 1)} (ht : ∀ q ∈ t, ∃ j, q.2 = fun _ => j) : Adm n t := by
  intro r hr s hs hm
  obtain ⟨-, -, -, -, -, -, -, hγa, -⟩ := hn.2.2 r hr
  have hγ : Sat (tI t) r.γ s := (sat_unReq_mat.1 hm).2.2.1
  revert hs hγ
  generalize r.γ = γ at hγa ⊢
  intro hs hγ
  cases γ with
  | eq u v =>
    obtain ⟨w0, hw0, e0⟩ := hs 0
    obtain ⟨w1, hw1, e1⟩ := hs ⟨1, by omega⟩
    simp only [freeVars, Finset.mem_insert, Finset.mem_singleton] at hw0 hw1
    have hγ' : s u = s v := hγ
    have : s w0 = s w1 := by
      rcases hw0 with rfl | rfl <;> rcases hw1 with rfl | rfl
      · rfl
      · exact hγ'
      · exact hγ'.symm
      · rfl
    rw [e0, e1] at this
    exact absurd (congrArg Fin.val this) (by simp)
  | rel R zs =>
    obtain ⟨j, hj⟩ := ht _ hγ
    have hj' : s ∘ zs = fun _ => j := hj
    obtain ⟨w', hw', e'⟩ := hs (if j = 0 then ⟨1, by omega⟩ else 0)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw'
    have : s (zs i) = j := congrFun hj' i
    rw [this] at e'
    split_ifs at e' with h0
    · rw [h0] at e'
      exact absurd (congrArg Fin.val e') (by simp)
    · exact h0 e'
  | neg _ => exact absurd hγa (by simp [IsAtomic])
  | conj _ _ => exact absurd hγa (by simp [IsAtomic])
  | ex _ _ => exact absurd hγa (by simp [IsAtomic])

variable (S)

/-- A positive full-support atom over the common symbols. -/
def posAtom {k : ℕ} (t : Tab (extV τ ℕ) (k + 1))
    (q : Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)) : Prop :=
  q.1 ∈ S.S0 ∧ Function.Surjective q.2 ∧
    (⟨Sum.inl q.1, q.2⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (k + 1)) ∈ t

/-- **005, Definition `int:def:live`**, for nonsingleton tables: the full-support component
contains a positive literal over `σ₀`. -/
def Live {k : ℕ} (t : Tab (extV τ ℕ) (k + 1)) : Prop := 1 ≤ k ∧ ∃ q, S.posAtom t q

variable {S}

/-- Compatibility of the two 1-types of a pair, on one position. -/
theorem compat_one {Z : Finset (Pair τ)} (hZ : Z ⊆ S.Z0) {p : Pair τ} (hp : p ∈ Z) :
    S.Compat Z (k := 0) (oneT p.1) (oneT p.2) := by
  have hZ0 := hZ hp
  obtain ⟨⟨h1, h2⟩, -⟩ := S.mem_Z0.1 hZ0
  obtain ⟨hs1, ha1⟩ := mem_piOf.1 h1
  obtain ⟨hs2, ha2⟩ := mem_piOf.1 h2
  refine ⟨oneT_subset_atoms hs1, oneT_subset_atoms hs2, ha1, ha2, ?_, ?_⟩
  · show ∀ q : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin 1, q.1 ∈ S.σ0 →
      (q ∈ oneT p.1 ↔ q ∈ oneT p.2)
    intro q hq
    rw [mem_oneT, mem_oneT]
    exact S.Z0_agree hZ0 hq
  · show ∀ j : Fin 1, (typ S.σL (oneT p.1) j, typ S.σR (oneT p.2) j) ∈ Z
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [typ_oneT hs1, typ_oneT hs2]
    exact hp

/-- The right table with given diagonal 1-types and no full-support atoms. -/
noncomputable def diagTab {k : ℕ} (part : Fin (k + 1) → Finset (extV τ ℕ).Sym) :
    Tab (extV τ ℕ) (k + 1) :=
  Finset.univ.biUnion fun j => (part j).image fun R => ⟨R, fun _ => j⟩

theorem mem_diagTab {k : ℕ} {part : Fin (k + 1) → Finset (extV τ ℕ).Sym}
    {q : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (k + 1)} :
    q ∈ diagTab part ↔ ∃ j, q.1 ∈ part j ∧ q.2 = fun _ => j := by
  obtain ⟨R, f⟩ := q
  simp only [diagTab, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j, R', hR', h⟩
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    exact ⟨j, hR', (eq_of_heq h2).symm⟩
  · rintro ⟨j, hR, hf⟩
    have hf' : f = fun _ => j := hf
    exact ⟨j, R, hR, by rw [hf']⟩

theorem typ_diagTab (har : ∀ R, 0 < (extV τ ℕ).arity R) {σ : Finset (extV τ ℕ).Sym} {k : ℕ}
    {part : Fin (k + 1) → Finset (extV τ ℕ).Sym} (hp : ∀ j, part j ⊆ σ) (j : Fin (k + 1)) :
    typ σ (diagTab part) j = part j := by
  ext R
  rw [mem_typ, mem_diagTab]
  constructor
  · rintro ⟨-, j', hR, hf⟩
    have : j = j' := congrFun hf ⟨0, har R⟩
    rw [this]
    exact hR
  · intro hR
    exact ⟨hp j hR, j, hR, rfl⟩

/-- **005, Lemma `int:lem:visibility`.** Let a left chase requirement `r` fail at `p ∈ Z`. Every
admissible left witness for `r` with first type `p.1` and admissible 1-types either contains a
1-type outside `dom Z`, or is nonsingleton and uniformly `σ₀`-live. -/
theorem visibility (hS : S.OK) {Z : Finset (Pair τ)} (hZ : Z ⊆ S.Z0) {p : Pair τ} (hp : p ∈ Z)
    {r : ExReq (extV τ ℕ) ℕ}
    (hfail : ¬ ∃ (k : ℕ) (tL tR : Tab (extV τ ℕ) (k + 1)), S.Compat Z tL tR ∧
      typ S.σL tL 0 = p.1 ∧ typ S.σR tR 0 = p.2 ∧ Wit r tL)
    {k : ℕ} {t : Tab (extV τ ℕ) (k + 1)} (hsub : t ⊆ atoms S.σL (k + 1)) (hadm : Adm S.nL t)
    (h0 : typ S.σL t 0 = p.1) (hw : Wit r t) :
    (∃ j, typ S.σL t j ∉ dom Z) ∨ S.Live t := by
  by_contra hno
  rw [not_or, not_exists] at hno
  obtain ⟨hdom, hnl⟩ := hno
  simp only [not_not] at hdom
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- a singleton witness merges with `p.2`
    have ht : t = oneT p.1 := by rw [eq_oneT hsub, h0]
    subst ht
    exact hfail ⟨0, oneT p.1, oneT p.2, compat_one hZ hp, h0, typ_oneT (mem_piOf.1
      (S.mem_Z0.1 (hZ hp)).1.2).1, hw⟩
  · -- choose partners, with `p.2` at the first position
    have hpart : ∀ j, ∃ π', (typ S.σL t j, π') ∈ Z := fun j => by
      obtain ⟨q, hq, hq1⟩ := Finset.mem_image.1 (hdom j)
      exact ⟨q.2, by rw [← hq1]; exact hq⟩
    let part : Fin (k + 1) → Finset (extV τ ℕ).Sym :=
      fun j => if j = 0 then p.2 else (hpart j).choose
    have hpartZ : ∀ j, (typ S.σL t j, part j) ∈ Z := fun j => by
      by_cases hj : j = 0
      · subst hj
        simp only [part, if_pos rfl]
        rw [h0]
        exact hp
      · simp only [part, if_neg hj]
        exact (hpart j).choose_spec
    have hpartR : ∀ j, part j ⊆ S.σR := fun j =>
      (mem_piOf.1 (S.mem_Z0.1 (hZ (hpartZ j))).1.2).1
    have htyp := typ_diagTab hS.arν hpartR
    apply hfail
    refine ⟨k, t, diagTab part, ⟨hsub, fun q hq => ?_, hadm, adm_of_diag hS.R.good hk
      fun q hq => ?_, fun q hq => ?_, fun j => ?_⟩, h0, ?_, hw⟩
    · obtain ⟨j, hj, hf⟩ := mem_diagTab.1 hq
      exact mem_atoms.2 ⟨hpartR j hj, Or.inl ⟨j, hf⟩⟩
    · obtain ⟨j, -, hf⟩ := mem_diagTab.1 hq
      exact ⟨j, hf⟩
    · obtain ⟨R, f⟩ := q
      by_cases hc : ∃ j, f = fun _ => j
      · obtain ⟨j, rfl⟩ := hc
        have hag := S.Z0_agree (hZ (hpartZ j)) hq
        have e1 : (⟨R, fun _ => j⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (k + 1))
            ∈ t ↔ R ∈ typ S.σL t j := by
          rw [mem_typ]
          exact ⟨fun h => ⟨hS.h0L hq, h⟩, fun h => h.2⟩
        have e2 : (⟨R, fun _ => j⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (k + 1))
            ∈ diagTab part ↔ R ∈ part j := by
          rw [← htyp j, mem_typ]
          exact ⟨fun h => ⟨hS.h0R hq, h⟩, fun h => h.2⟩
        rw [e1, e2]
        exact hag
      · constructor
        · intro hmem
          obtain ⟨R₀, hR₀, rfl⟩ := S.mem_σ0.1 hq
          have hsurj : Function.Surjective f := (mem_atoms.1 (hsub hmem)).2.resolve_left hc
          exact (hnl ⟨hk, ⟨R₀, f⟩, hR₀, hsurj, hmem⟩).elim
        · intro hmem
          obtain ⟨j, -, hf⟩ := mem_diagTab.1 hmem
          exact absurd ⟨j, hf⟩ hc
    · rw [htyp j]
      exact hpartZ j
    · rw [htyp 0]
      simp only [part, if_pos rfl]

/-! ### The formula `Θ_T` -/

/-- A left table with its number of non-first positions. -/
abbrev LT (τ : Vocab) := Σ k : ℕ, Tab (extV τ ℕ) (k + 1)

variable (S)

/-- The full-support tuples over `S0` on `k + 1` positions. -/
noncomputable def fsAtoms (k : ℕ) : Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)) :=
  S.S0.sigma fun _ => Finset.univ.filter fun f => Function.Surjective f

/-- The positive common full-support atoms of `T`: the positive part of `ρ₀`. -/
noncomputable def cfs (T : LT τ) : Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (T.1 + 1)) :=
  (S.fsAtoms T.1).filter fun q =>
    (⟨Sum.inl q.1, q.2⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (T.1 + 1)) ∈ T.2

/-- The guard `γ_T` of `Θ_T`: a positive atom of `ρ₀`, chosen from `ρ₀` alone. Tables with the
same common full-support part get the same guard (used for Theorem `int:thm:common`). -/
noncomputable def gam (T : LT τ) (v : ℕ) : Fml τ ℕ :=
  if h : (S.cfs T).Nonempty then rel h.choose.1 (xv S.w v ∘ h.choose.2) else eq v v

/-- A literal of `ρ₀`, the common full-support part of `T`. -/
noncomputable def lit (T : LT τ) (v : ℕ) (q : Σ R : τ.Sym, Fin (τ.arity R) → Fin (T.1 + 1)) :
    Fml τ ℕ :=
  if q ∈ S.cfs T then rel q.1 (xv S.w v ∘ q.2) else neg (rel q.1 (xv S.w v ∘ q.2))

/-- The distinctness conjuncts `x_j ≠ x_ℓ`. -/
noncomputable def dist (w v k : ℕ) : List (Fml τ ℕ) :=
  ((Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter fun q => q.1 < q.2).toList.map
    fun q => neg (eq (xv w v q.1) (xv w v q.2))

/-- The matrix of `Θ_T` after the guard. -/
noncomputable def thetaBody (Z : Finset (Pair τ)) (sep : SepFam τ) (T : LT τ) (v : ℕ) :
    Fml τ ℕ :=
  conjL v ((S.fsAtoms T.1).toList.map (S.lit T v) ++ dist S.w v T.1 ++
    (Finset.univ : Finset (Fin (T.1 + 1))).toList.map
      fun j => S.Dsep Z sep (typ S.σL T.2 j) (xv S.w v j))

/-- The bound variables `x₂, …, x_k` of `Θ_T`. -/
noncomputable def ysT (T : LT τ) (v : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin (T.1 + 1) => j ≠ 0).image (xv S.w v)

/-- `Θ^i_T(v)` (equation `int:eq:thetaT`). -/
noncomputable def theta (Z : Finset (Pair τ)) (sep : SepFam τ) (T : LT τ) (v : ℕ) : Fml τ ℕ :=
  ex (S.ysT T v) (conj (S.gam T v) (S.thetaBody Z sep T v))

variable {S}

theorem mem_cfs {T : LT τ} {q : Σ R : τ.Sym, Fin (τ.arity R) → Fin (T.1 + 1)} :
    q ∈ S.cfs T ↔ (q.1 ∈ S.S0 ∧ Function.Surjective q.2) ∧
      (⟨Sum.inl q.1, q.2⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (T.1 + 1)) ∈
        T.2 := by
  simp only [cfs, fsAtoms, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and]

theorem cfs_nonempty {T : LT τ} : (S.cfs T).Nonempty ↔ ∃ q, S.posAtom T.2 q := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cfs.1 hq
    exact ⟨q, h1, h2, h3⟩
  · rintro ⟨q, h1, h2, h3⟩
    exact ⟨q, mem_cfs.2 ⟨⟨h1, h2⟩, h3⟩⟩

theorem gam_eq {T : LT τ} {v : ℕ} (h : (S.cfs T).Nonempty) :
    S.gam T v = rel h.choose.1 (xv S.w v ∘ h.choose.2) := dif_pos h

theorem sat_lit {T : LT τ} {v : ℕ} {q : Σ R : τ.Sym, Fin (τ.arity R) → Fin (T.1 + 1)}
    {A : Type u} {J : (extV τ ℕ).Interp A} {g : ℕ → A} :
    Sat (reduct J) (S.lit T v q) g ↔ (J (Sum.inl q.1) (g ∘ (xv S.w v ∘ q.2)) ↔ q ∈ S.cfs T) := by
  unfold lit
  split_ifs with h
  · exact ⟨fun h1 => ⟨fun _ => h, fun _ => h1⟩, fun h1 => h1.2 h⟩
  · exact ⟨fun h1 => ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 h⟩, fun h1 h2 => h (h1.1 h2)⟩

theorem sat_dist {w v k : ℕ} {A : Type u} {I : τ.Interp A} {g : ℕ → A} :
    (∀ φ ∈ (dist w v k : List (Fml τ ℕ)), Sat I φ g) ↔
      ∀ j l : Fin (k + 1), j < l → g (xv w v j) ≠ g (xv w v l) := by
  constructor
  · intro h j l hjl
    exact h _ (List.mem_map.2 ⟨(j, l), Finset.mem_toList.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hjl⟩), rfl⟩)
  · intro h φ hφ
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
    rw [Finset.mem_toList, Finset.mem_filter] at hq
    exact h q.1 q.2 hq.2

/-- The conditions expressed by the matrix of `Θ_T` under an assignment `g`. -/
theorem sat_body {Z : Finset (Pair τ)} {sep : SepFam τ} {T : LT τ} {v : ℕ} {A : Type u}
    {J : (extV τ ℕ).Interp A} {g : ℕ → A} :
    Sat (reduct J) (S.thetaBody Z sep T v) g ↔
      (∀ q ∈ S.fsAtoms T.1, (J (Sum.inl q.1) (g ∘ (xv S.w v ∘ q.2)) ↔ q ∈ S.cfs T)) ∧
      (∀ j l : Fin (T.1 + 1), j < l → g (xv S.w v j) ≠ g (xv S.w v l)) ∧
      ∀ j, Sat (reduct J) (S.Dsep Z sep (typ S.σL T.2 j) (xv S.w v j)) g := by
  rw [thetaBody, sat_conjL]
  simp only [List.mem_append]
  constructor
  · intro h
    refine ⟨fun q hq => sat_lit.1 (h _ (Or.inl (Or.inl (List.mem_map.2
      ⟨q, Finset.mem_toList.2 hq, rfl⟩)))), sat_dist.1 fun φ hφ => h φ (Or.inl (Or.inr hφ)),
      fun j => h _ (Or.inr (List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ j), rfl⟩))⟩
  · rintro ⟨h1, h2, h3⟩ φ ((hφ | hφ) | hφ)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
      exact sat_lit.2 (h1 q (Finset.mem_toList.1 hq))
    · exact sat_dist.2 h2 φ hφ
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      exact h3 j

/-- Values for the positions of `T` can be given to the bound variables of `Θ_T`. -/
theorem exists_upd_xv {T : LT τ} {v : ℕ} (hv : v < S.w) (hk : T.1 + 1 ≤ S.w) {A : Type u}
    {s : ℕ → A} {c : Fin (T.1 + 1) → A} (hc0 : c 0 = s v) :
    ∃ t : ℕ → A, ∀ j, upd (S.ysT T v) t s (xv S.w v j) = c j := by
  refine ⟨fun y => if h : ∃ j, xv S.w v j = y then c h.choose else s y, fun j => ?_⟩
  by_cases hj : j = 0
  · subst hj
    have hnot : xv S.w v (0 : Fin (T.1 + 1)) ∉ S.ysT T v := by
      intro hmem
      obtain ⟨j', hj', he⟩ := Finset.mem_image.1 hmem
      exact (Finset.mem_filter.1 hj').2 (xv_inj hv hk he)
    rw [upd_of_not_mem hnot, xv_zero hv, hc0]
  · have hmem : xv S.w v j ∈ S.ysT T v :=
      Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
    have h' : ∃ j', xv S.w v j' = xv S.w v j := ⟨j, rfl⟩
    rw [upd_of_mem hmem]
    simp only [dif_pos h']
    rw [xv_inj hv hk h'.choose_spec]

theorem upd_ysT_v {T : LT τ} {v : ℕ} (hv : v < S.w) (hk : T.1 + 1 ≤ S.w) {A : Type u}
    {s t : ℕ → A} : upd (S.ysT T v) t s v = s v := by
  have hnot : v ∉ S.ysT T v := by
    intro hmem
    obtain ⟨j', hj', he⟩ := Finset.mem_image.1 hmem
    have he' : xv S.w v j' = xv S.w v (0 : Fin (T.1 + 1)) := by rw [xv_zero hv]; exact he
    exact (Finset.mem_filter.1 hj').2 (xv_inj hv hk he')
  exact upd_of_not_mem hnot

/-- The syntax of `Θ_T`: a UGF₁ formula over `S0` with at most the free variable `v`. -/
theorem theta_unary (hS : S.OK) {Z : Finset (Pair τ)} {sep : SepFam τ}
    (hsep : S.SepsOK.{u} Z sep) {T : LT τ} (hlive : S.Live T.2) (hk : T.1 + 1 ≤ S.w)
    (htypes : ∀ j, typ S.σL T.2 j ∈ S.piL) {v : ℕ} (hv : v < S.w) :
    Unary S.S0 v (S.theta Z sep T v) := by
  obtain ⟨-, hex⟩ := hlive
  have hne : (S.cfs T).Nonempty := cfs_nonempty.2 hex
  set q0 := hne.choose with hq0
  obtain ⟨⟨hq0S, hq0s⟩, -⟩ := mem_cfs.1 hne.choose_spec
  set XV : Finset ℕ := Finset.univ.image (xv S.w v : Fin (T.1 + 1) → ℕ) with hXV
  have hgam : S.gam T v = rel q0.1 (xv S.w v ∘ q0.2) := gam_eq hne
  have hfvg : (S.gam T v).freeVars = XV := by
    rw [hgam]
    exact image_comp_surj hq0s _
  have hvX : v ∈ XV := Finset.mem_image.2 ⟨0, Finset.mem_univ _, xv_zero hv⟩
  have hxvX : ∀ j, xv S.w v j ∈ XV := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  -- the matrix is a Boolean combination of pieces over `XV`
  have hb : BoolComb (Piece XV) (S.thetaBody Z sep T v) := by
    refine boolComb_bigConj (.base (piece_eq hvX hvX)) _ fun φ hφ => ?_
    simp only [List.mem_append] at hφ
    rcases hφ with (hφ | hφ) | hφ
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
      have hq' := Finset.mem_sigma.1 (Finset.mem_toList.1 hq)
      have hsurj : Function.Surjective q.2 := (Finset.mem_filter.1 hq'.2).2
      have hp : Piece XV (rel q.1 (xv S.w v ∘ q.2) : Fml τ ℕ) :=
        ⟨isUGF1_atom trivial, (image_comp_surj hsurj _).le,
          Or.inr (Or.inr ⟨q.1, _, rfl, image_comp_surj hsurj _⟩)⟩
      unfold lit
      split_ifs
      · exact .base hp
      · exact .neg (.base hp)
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
      exact .neg (.base (piece_eq (hxvX _) (hxvX _)))
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      have hu := Dsep_unary hsep (htypes j) (xv_lt hv hk j)
      exact .base (piece_of_card_le_one hu.1 (hu.2.1.trans (Finset.singleton_subset_iff.2
        (hxvX j))) ((Finset.card_le_card hu.2.1).trans (by simp)))
  have hfvb := hb.freeVars_subset
  have hys : S.ysT T v ⊆ XV := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact hxvX j
  have hfv : (S.theta Z sep T v).freeVars ⊆ {v} := by
    intro y hy
    simp only [theta, freeVars, Finset.mem_sdiff, Finset.mem_union] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hyX : y ∈ XV := hy1.elim (fun h => hfvg ▸ h) (fun h => hfvb h)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hyX
    by_cases hj : j = 0
    · rw [hj, xv_zero hv]
      exact Finset.mem_singleton_self v
    · exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩)
        hy2
  refine ⟨?_, hfv, ?_⟩
  · show (ex (S.ysT T v) (conj (S.gam T v) (S.thetaBody Z sep T v))).IsUGF1
    rw [hgam]
    have hb' : BoolComb (Piece (rel q0.1 (xv S.w v ∘ q0.2) : Fml τ ℕ).freeVars)
        (S.thetaBody Z sep T v) := by
      rw [← hgam, hfvg]
      exact hb
    have hys' : S.ysT T v ⊆ (rel q0.1 (xv S.w v ∘ q0.2) : Fml τ ℕ).freeVars := by
      rw [← hgam, hfvg]
      exact hys
    have hfv' : (ex (S.ysT T v) (conj (rel q0.1 (xv S.w v ∘ q0.2))
        (S.thetaBody Z sep T v))).freeVars ⊆ {v} := by
      rw [← hgam]
      exact hfv
    exact isUGF1_block trivial hb' hys' ((Finset.card_le_card hfv').trans (by simp))
  · show (S.gam T v).syms ∪ (S.thetaBody Z sep T v).syms ⊆ ↑S.S0
    refine Set.union_subset ?_ ?_
    · rw [hgam]
      exact Set.singleton_subset_iff.2 hq0S
    · refine syms_bigConj (by simp [syms]) _ fun φ hφ => ?_
      simp only [List.mem_append] at hφ
      rcases hφ with (hφ | hφ) | hφ
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
        have hq' := Finset.mem_sigma.1 (Finset.mem_toList.1 hq)
        unfold lit
        split_ifs
        · exact Set.singleton_subset_iff.2 hq'.1
        · exact Set.singleton_subset_iff.2 hq'.1
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
        simp [syms]
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
        exact (Dsep_unary hsep (htypes j) (xv_lt hv hk j)).2.2

/-! ### The separators of a round -/

variable (S)

/-- All left tables with at most `w` positions. -/
noncomputable def allT : Finset (LT τ) :=
  (Finset.range S.w).sigma fun k => (atoms S.σL (k + 1)).powerset

/-- `𝒯` of equation `int:eq:delta`, restricted to tables with admissible 1-types (see the module
docstring). -/
noncomputable def vis (r : ExReq (extV τ ℕ) ℕ) (π : Finset (extV τ ℕ).Sym) : Finset (LT τ) :=
  S.allT.filter fun T => Adm S.nL T.2 ∧ S.Live T.2 ∧ typ S.σL T.2 0 = π ∧ Wit r T.2 ∧
    ∀ j, typ S.σL T.2 j ∈ S.piL

/-- `δ_{π,π'}` for a pair defective because of a left chase requirement (equation
`int:eq:delta`). -/
noncomputable def leftSep (Z : Finset (Pair τ)) (sep : SepFam τ) (p : Pair τ) (v : ℕ) :
    Fml τ ℕ :=
  if h : S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v ((S.vis h.choose p.1).image fun T => S.theta Z sep T v).toList)
  else eq v v

variable {S}

theorem mem_vis {r : ExReq (extV τ ℕ) ℕ} {π : Finset (extV τ ℕ).Sym} {T : LT τ} :
    T ∈ S.vis r π ↔ (T.1 < S.w ∧ T.2 ⊆ atoms S.σL (T.1 + 1)) ∧ Adm S.nL T.2 ∧ S.Live T.2 ∧
      typ S.σL T.2 0 = π ∧ Wit r T.2 ∧ ∀ j, typ S.σL T.2 j ∈ S.piL := by
  simp only [vis, allT, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_powerset]

/-- **Truth on the left** (proof of Lemma `int:lem:pairsep`). -/
theorem leftSep_true (hS : S.OK) {Z : Finset (Pair τ)} (hZ : Z ⊆ S.Z0) {sep : SepFam τ}
    (hsep : S.SepsOK.{u} Z sep) {p : Pair τ} (hp : p ∈ Z) (hd : S.leftDef Z p) {v : ℕ}
    (hv : v < S.w) {A : Type u} {J : (extV τ ℕ).Interp A} (hJ : S.nL.HoldsAll J) {s : ℕ → A}
    (hs : tp1 J S.σL (s v) = p.1) : Sat (reduct J) (S.leftSep Z sep p v) s := by
  rw [leftSep, dif_pos hd, sat_disj]
  obtain ⟨hr, hact, hfail⟩ := hd.choose_spec
  have hact' : Active hd.choose (tp1 J S.σL (s v)) := by rw [hs]; exact hact
  obtain ⟨k, b, hb, hb0, hw, hk⟩ := exists_realized_witness hS hJ hr (s v) hact'
  have htypes : ∀ j, typ S.σL (realTable J S.σL b) j = tp1 J S.σL (b j) := typ_realTable b
  have hT0 : typ S.σL (realTable J S.σL b) 0 = p.1 := by rw [htypes, hb0, hs]
  have hpi : ∀ j, typ S.σL (realTable J S.σL b) j ∈ S.piL := fun j => by
    rw [htypes]
    exact tp_mem_piL hS hJ _
  rcases visibility hS hZ hp hfail (realTable_subset b) (adm_realTable hS.L hJ hb) hT0 hw with
    ⟨j, hj⟩ | hlive
  · left
    exact round_iii_L hS hsep hJ (b j) (by rw [← htypes]; exact hj) s
  · right
    have hkw : k + 1 ≤ S.w := hk.trans (hS.wL _ hr)
    rw [sat_disjL]
    refine ⟨S.theta Z sep ⟨k, realTable J S.σL b⟩ v, Finset.mem_toList.2 (Finset.mem_image.2
      ⟨⟨k, realTable J S.σL b⟩, mem_vis.2 ⟨⟨show k < S.w by omega, realTable_subset b⟩,
        adm_realTable hS.L hJ hb, hlive, hT0, hw, hpi⟩, rfl⟩), ?_⟩
    obtain ⟨t, ht⟩ := exists_upd_xv (T := ⟨k, realTable J S.σL b⟩) hv hkw
      (c := b) (s := s) hb0
    refine ⟨t, ?_⟩
    set g := upd (S.ysT ⟨k, realTable J S.σL b⟩ v) t s with hg
    have hgb : ∀ {m : ℕ} (f : Fin m → Fin (k + 1)), g ∘ (xv S.w v ∘ f) = b ∘ f := fun f =>
      funext fun i => ht (f i)
    obtain ⟨-, hex⟩ := hlive
    have hne : (S.cfs ⟨k, realTable J S.σL b⟩).Nonempty := cfs_nonempty.2 hex
    refine sat_conj.2 ⟨?_, sat_body.2 ⟨fun q hq => ?_, fun j l hjl => ?_, fun j => ?_⟩⟩
    · rw [gam_eq hne]
      show J (Sum.inl hne.choose.1) (g ∘ (xv S.w v ∘ hne.choose.2))
      rw [hgb]
      exact (mem_realTable.1 (mem_cfs.1 hne.choose_spec).2).2
    · rw [hgb, mem_cfs, mem_realTable]
      have hq' := Finset.mem_sigma.1 hq
      have hsurj : Function.Surjective q.2 := (Finset.mem_filter.1 hq'.2).2
      have hR : (Sum.inl q.1 : (extV τ ℕ).Sym) ∈ S.σL :=
        hS.h0L (S.mem_σ0.2 ⟨q.1, hq'.1, rfl⟩)
      exact ⟨fun h => ⟨⟨hq'.1, hsurj⟩, ⟨hR, Or.inr hsurj⟩, h⟩, fun h => h.2.2⟩
    · show g (xv S.w v j) ≠ g (xv S.w v l)
      rw [ht, ht]
      exact fun h => (ne_of_lt hjl) (hb h)
    · refine round_i hsep (xv_lt hv hkw j) hJ (hpi j) ?_
      show tp1 J S.σL (g (xv S.w v j)) = typ S.σL (realTable J S.σL b) j
      rw [ht, htypes]

/-- **Falsity on the right** (proof of Lemma `int:lem:pairsep`). -/
theorem leftSep_false (hS : S.OK) {Z : Finset (Pair τ)} (hZ : Z ⊆ S.Z0) {sep : SepFam τ}
    (hsep : S.SepsOK.{u} Z sep) {p : Pair τ} (hd : S.leftDef Z p) {v : ℕ}
    (hv : v < S.w) {A : Type u} {J : (extV τ ℕ).Interp A} (hJ : S.nR.HoldsAll J) {s : ℕ → A}
    (hs : tp1 J S.σR (s v) = p.2) : ¬ Sat (reduct J) (S.leftSep Z sep p v) s := by
  rw [leftSep, dif_pos hd, sat_disj]
  obtain ⟨-, -, hfail⟩ := hd.choose_spec
  rintro (hH | hT)
  · exact round_iii_R hS hsep hJ s hH
  · rw [sat_disjL] at hT
    obtain ⟨φ, hφ, hsat⟩ := hT
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hφ)
    obtain ⟨⟨hkw, hsub⟩, hadm, -, hT0, hw, hpi⟩ := mem_vis.1 hT
    have hk : T.1 + 1 ≤ S.w := hkw
    obtain ⟨t, ht⟩ := sat_ex.1 hsat
    set g := upd (S.ysT T v) t s with hg
    obtain ⟨-, hbody⟩ := sat_conj.1 ht
    obtain ⟨hlits, hdist, hD⟩ := sat_body.1 hbody
    let c : Fin (T.1 + 1) → A := fun j => g (xv S.w v j)
    have hc0 : c 0 = s v := by
      show g (xv S.w v 0) = s v
      rw [xv_zero hv, hg, upd_ysT_v hv hk]
    have hinj : Function.Injective c := by
      intro j l h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hdist j l hlt h
      · exact hdist l j hlt h.symm
    have hZj : ∀ j, (typ S.σL T.2 j, tp1 J S.σR (c j)) ∈ Z := fun j =>
      round_ii hS hsep (xv_lt hv hk j) hJ (hpi j) (hD j)
    apply hfail
    refine ⟨T.1, T.2, realTable J S.σR c, ⟨hsub, realTable_subset c, hadm,
      adm_realTable hS.R hJ hinj, fun q hq => ?_, fun j => ?_⟩, hT0, ?_, hw⟩
    · obtain ⟨R, f⟩ := q
      obtain ⟨R₀, hR₀, rfl⟩ := S.mem_σ0.1 hq
      rw [mem_realTable]
      by_cases hc : ∃ j, f = fun _ => j
      · obtain ⟨j, rfl⟩ := hc
        have hag := S.Z0_agree (hZ (hZj j)) hq
        have e1 : (⟨Sum.inl R₀, fun _ => j⟩ : Σ R : (extV τ ℕ).Sym,
            Fin ((extV τ ℕ).arity R) → Fin (T.1 + 1)) ∈ T.2 ↔
            (Sum.inl R₀ : (extV τ ℕ).Sym) ∈ typ S.σL T.2 j := by
          rw [mem_typ]
          exact ⟨fun h => ⟨hS.h0L hq, h⟩, fun h => h.2⟩
        rw [e1, hag, mem_tp]
        exact ⟨fun h => ⟨⟨h.1, atomOK_const j⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      · constructor
        · intro hmem
          have hsurj : Function.Surjective f := (mem_atoms.1 (hsub hmem)).2.resolve_left hc
          have hq0 : (⟨R₀, f⟩ : Σ R : τ.Sym, Fin (τ.arity R) → Fin (T.1 + 1)) ∈ S.fsAtoms T.1 :=
            Finset.mem_sigma.2 ⟨hR₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsurj⟩⟩
          exact ⟨⟨hS.h0R hq, Or.inr hsurj⟩, (hlits _ hq0).2 (mem_cfs.2 ⟨⟨hR₀, hsurj⟩, hmem⟩)⟩
        · rintro ⟨⟨-, hok⟩, hJt⟩
          have hsurj : Function.Surjective f := hok.resolve_left hc
          have hq0 : (⟨R₀, f⟩ : Σ R : τ.Sym, Fin (τ.arity R) → Fin (T.1 + 1)) ∈ S.fsAtoms T.1 :=
            Finset.mem_sigma.2 ⟨hR₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsurj⟩⟩
          exact (mem_cfs.1 ((hlits _ hq0).1 hJt)).2
    · rw [typ_realTable]
      exact hZj j
    · rw [typ_realTable, hc0, hs]

/-- **005, Lemma `int:lem:pairsep`**, induction step for a left failure: `leftSep` is a type
separator. -/
theorem leftSep_ok (hS : S.OK) {Z : Finset (Pair τ)} (hZ : Z ⊆ S.Z0) {sep : SepFam τ}
    (hsep : S.SepsOK.{u} Z sep) {p : Pair τ} (hp : p ∈ Z) (hd : S.leftDef Z p) :
    S.IsSep.{u} p (S.leftSep Z sep p) := by
  intro v hv
  refine ⟨?_, fun A J s hJ hs => leftSep_true hS hZ hsep hp hd hv hJ hs,
    fun A J s hJ hs => leftSep_false hS hZ hsep hd hv hJ hs⟩
  rw [leftSep, dif_pos hd]
  obtain ⟨h1, h2, h3⟩ := Hsep_ok hS hsep
  refine unary_disj (unary_of_sentence h1 h2 h3) (unary_disjL fun φ hφ => ?_)
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hφ)
  obtain ⟨⟨hkw, -⟩, -, hlive, -, -, hpi⟩ := mem_vis.1 hT
  exact theta_unary hS hsep hlive hkw hpi hv

/-! ### The separators of all rounds -/

variable (S)

/-- The separator for a pair outside `Z₀`: a common diagonal literal of `π` not in `π'` (proof
of Lemma `int:lem:pairsep`, base case). -/
noncomputable def diagSep (p : Pair τ) (v : ℕ) : Fml τ ℕ :=
  if h : ∃ R ∈ S.S0, (Sum.inl R ∈ p.1 ∧ Sum.inl R ∉ p.2) then rel h.choose fun _ => v
  else if h' : ∃ R ∈ S.S0, (Sum.inl R ∉ p.1 ∧ Sum.inl R ∈ p.2) then
    neg (rel h'.choose fun _ => v)
  else eq v v

/-- The separators of round `i`, for the pairs outside `Z_i` (Lemma `int:lem:pairsep`). -/
noncomputable def sepAt : ℕ → SepFam τ
  | 0 => S.diagSep
  | i + 1 => fun p v =>
    if p ∉ S.Zr i then sepAt i p v
    else if S.leftDef (S.Zr i) p then S.leftSep (S.Zr i) (sepAt i) p v
    else neg (S.swap.leftSep (swapZ (S.Zr i)) (fun q x => neg (sepAt i q.swap x)) p.swap v)

variable {S}

theorem diagSep_ok (hS : S.OK) {p : Pair τ} (h1 : p.1 ∈ S.piL) (h2 : p.2 ∈ S.piR)
    (hp : p ∉ S.Z0) : S.IsSep.{u} p (S.diagSep p) := by
  have hne : p.1 ∩ S.σ0 ≠ p.2 ∩ S.σ0 := fun h => hp (S.mem_Z0.2 ⟨⟨h1, h2⟩, h⟩)
  have har := hS.ar
  intro v hv
  by_cases hA : ∃ R ∈ S.S0, (Sum.inl R ∈ p.1 ∧ Sum.inl R ∉ p.2)
  · have e : S.diagSep p v = rel hA.choose fun _ => v := dif_pos hA
    obtain ⟨hR, hin, hout⟩ := hA.choose_spec
    rw [e]
    refine ⟨⟨isUGF1_atom trivial, ?_, Set.singleton_subset_iff.2 hR⟩, fun A J s hJ hs => ?_,
      fun A J s hJ hs hsat => ?_⟩
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_singleton_self v
    · have hin' : Sum.inl hA.choose ∈ tp1 J S.σL (s v) := by rw [hs]; exact hin
      exact (mem_tp.1 hin').2
    · have hout' : Sum.inl hA.choose ∉ tp1 J S.σR (s v) := by rw [hs]; exact hout
      exact hout' (mem_tp.2 ⟨hS.h0R (S.mem_σ0.2 ⟨_, hR, rfl⟩), hsat⟩)
  · by_cases hB : ∃ R ∈ S.S0, (Sum.inl R ∉ p.1 ∧ Sum.inl R ∈ p.2)
    · have e : S.diagSep p v = neg (rel hB.choose fun _ => v) := by
        rw [diagSep, dif_neg hA, dif_pos hB]
      obtain ⟨hR, hout, hin⟩ := hB.choose_spec
      rw [e]
      refine ⟨unary_neg ⟨isUGF1_atom trivial, ?_, Set.singleton_subset_iff.2 hR⟩,
        fun A J s hJ hs hsat => ?_, fun A J s hJ hs hsat => ?_⟩
      · intro y hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.mem_singleton_self v
      · have hout' : Sum.inl hB.choose ∉ tp1 J S.σL (s v) := by rw [hs]; exact hout
        exact hout' (mem_tp.2 ⟨hS.h0L (S.mem_σ0.2 ⟨_, hR, rfl⟩), hsat⟩)
      · have hin' : Sum.inl hB.choose ∈ tp1 J S.σR (s v) := by rw [hs]; exact hin
        exact sat_neg.1 hsat (mem_tp.1 hin').2
    · exfalso
      apply hne
      ext R
      rw [Finset.mem_inter, Finset.mem_inter]
      constructor
      · rintro ⟨h1', h2'⟩
        obtain ⟨R₀, hR₀, rfl⟩ := S.mem_σ0.1 h2'
        by_contra h
        exact hA ⟨R₀, hR₀, h1', fun h3 => h ⟨h3, h2'⟩⟩
      · rintro ⟨h1', h2'⟩
        obtain ⟨R₀, hR₀, rfl⟩ := S.mem_σ0.1 h2'
        by_contra h
        exact hB ⟨R₀, hR₀, fun h3 => h ⟨h3, h2'⟩, h1'⟩

/-- **005, Lemma `int:lem:pairsep`.** For every round `i`, the separators `sepAt i` are type
separators for all pairs of admissible 1-types outside `Z_i`. -/
theorem sepAt_ok (hS : S.OK) : ∀ i, S.SepsOK.{u} (S.Zr i) (S.sepAt i)
  | 0 => fun p h1 h2 hp => diagSep_ok hS h1 h2 hp
  | i + 1 => fun p h1 h2 hp => by
    by_cases hi : p ∈ S.Zr i
    · have hdef : S.defective (S.Zr i) p := by
        by_contra hnd
        exact hp (by rw [Zr_succ, Finset.mem_filter]; exact ⟨hi, hnd⟩)
      by_cases hl : S.leftDef (S.Zr i) p
      · have e : S.sepAt (i + 1) p = S.leftSep (S.Zr i) (S.sepAt i) p := by
          funext v
          simp only [sepAt, hi, not_true_eq_false, if_false, hl, if_true]
        rw [e]
        exact leftSep_ok hS (S.Zr_subset_Z0 i) (sepAt_ok hS i) hi hl
      · have hr : S.swap.leftDef (swapZ (S.Zr i)) p.swap := hdef.resolve_left hl
        have e : S.sepAt (i + 1) p = fun v => neg (S.swap.leftSep (swapZ (S.Zr i))
            (fun q x => neg (S.sepAt i q.swap x)) p.swap v) := by
          funext v
          simp only [sepAt, hi, not_true_eq_false, if_false, hl]
        rw [e]
        exact IsSep.of_swap (leftSep_ok hS.swap (swapZ_subset (S.Zr_subset_Z0 i))
          (sepsOK_swap (sepAt_ok hS i)) (mem_swapZ.2 hi) hr)
    · have e : S.sepAt (i + 1) p = S.sepAt i p := by
        funext v
        simp only [sepAt, hi, not_false_eq_true, if_true]
      rw [e]
      exact sepAt_ok hS i p h1 h2 hi

/-! ### Proposition `int:prop:separator` -/

variable (S)

/-- The sentence `ϑ` for a failed left existential requirement (equation `int:eq:sentsep`). -/
noncomputable def propSepL (Z : Finset (Pair τ)) (sep : SepFam τ) (t : TReq (extV τ ℕ) ℕ) :
    Fml τ ℕ :=
  exU 0 (disjL 0 ((S.piL.filter fun π => Sat (tI (oneT π)) t.lam fun _ => 0).toList.map
    fun π => S.Dsep Z sep π 0))

/-- A UGF₁ sentence over `S0` true in every model of the left and false in every model of the
right normal form: an interpolant for `φ_L ⊨ ¬φ_R`. -/
def IsPropSep (θ : Fml τ ℕ) : Prop :=
  θ.IsUGF1 ∧ θ.IsSentence ∧ θ.syms ⊆ ↑S.S0 ∧
    (∀ (A : Type u) (J : (extV τ ℕ).Interp A) (s : ℕ → A), S.nL.HoldsAll J →
      Sat (reduct J) θ s) ∧
    (∀ (A : Type u) (J : (extV τ ℕ).Interp A) (s : ℕ → A), S.nR.HoldsAll J →
      ¬ Sat (reduct J) θ s)

/-- The interpolant for `φ_L ⊨ ¬φ_R` when the test fails. If a right existential requirement
fails, the sides are exchanged and the result negated. -/
noncomputable def propSep : Fml τ ℕ :=
  if h : ∃ t ∈ S.nL.T, ¬ ∃ p ∈ S.Zs, Sat (tI (oneT p.1)) t.lam fun _ => 0 then
    S.propSepL S.Zs (S.sepAt S.Z0.card) h.choose
  else if h' : ∃ t ∈ S.nR.T, ¬ ∃ p ∈ S.Zs, Sat (tI (oneT p.2)) t.lam fun _ => 0 then
    neg (S.swap.propSepL (swapZ S.Zs) (fun q x => neg (S.sepAt S.Z0.card q.swap x)) h'.choose)
  else eq 0 0

variable {S}

theorem IsPropSep.of_swap {θ : Fml τ ℕ} (h : S.swap.IsPropSep.{u} θ) :
    S.IsPropSep.{u} (neg θ) :=
  ⟨h.1.neg h.2.1, h.2.1, h.2.2.1, fun A J s hJ => h.2.2.2.2 A J s hJ,
    fun A J s hJ hn => hn (h.2.2.2.1 A J s hJ)⟩

theorem propSepL_ok (hS : S.OK) {Z : Finset (Pair τ)} {sep : SepFam τ}
    (hsep : S.SepsOK.{u} Z sep) {t : TReq (extV τ ℕ) ℕ} (ht : t ∈ S.nL.T)
    (hfail : ¬ ∃ p ∈ Z, Sat (tI (oneT p.1)) t.lam fun _ => 0) :
    S.IsPropSep.{u} (S.propSepL Z sep t) := by
  obtain ⟨hla, hlf⟩ := hS.L.good.1 t ht
  have hun : Unary S.S0 0 (disjL 0 ((S.piL.filter fun π => Sat (tI (oneT π)) t.lam
      fun _ => 0).toList.map fun π => S.Dsep Z sep π 0)) := by
    refine unary_disjL fun φ hφ => ?_
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hφ
    rw [Finset.mem_toList, Finset.mem_filter] at hπ
    exact Dsep_unary hsep hπ.1 (w_pos hS)
  obtain ⟨h1, h2, h3⟩ := exU_ok hun
  refine ⟨h1, h2, h3, fun A J s hJ => ?_, fun A J s hJ hsat => ?_⟩
  · obtain ⟨s', hs'⟩ := (holds_tReq_iff hlf.subset s).1 (hJ.1 t ht)
    have hlam : Sat J t.lam fun _ => s' t.z :=
      (sat_congr _ fun y hy => by rw [hlf, Finset.mem_singleton] at hy; rw [hy]).1 hs'
    have hlam' := (sat_local_one ⟨t.z, by rw [hlf]; exact Finset.mem_singleton_self _⟩ hla.isQF
      (atomsSat_wAtom_of_atomic hla) (hS.L.symsT ht) _).1 hlam
    refine sat_exU.2 ⟨fun _ => s' t.z, (sat_disjL _).2 ⟨_, List.mem_map.2 ⟨tp1 J S.σL (s' t.z),
      Finset.mem_toList.2 (Finset.mem_filter.2 ⟨tp_mem_piL hS hJ _, hlam'⟩), rfl⟩, ?_⟩⟩
    exact round_i hsep (w_pos hS) hJ (tp_mem_piL hS hJ _)
      (by rw [upd_of_mem (Finset.mem_singleton_self 0)])
  · obtain ⟨t', ht'⟩ := sat_exU.1 hsat
    obtain ⟨φ, hφ, hD⟩ := (sat_disjL _).1 ht'
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hφ
    rw [Finset.mem_toList, Finset.mem_filter] at hπ
    exact hfail ⟨_, round_ii hS hsep (w_pos hS) hJ hπ.1 hD, hπ.2⟩

/-- **005, Proposition `int:prop:separator`.** If the test fails, `propSep` is an interpolant in
UGF₁ over the common symbols for `φ_L ⊨ ¬φ_R`. -/
theorem propSep_ok (hS : S.OK) (hP : ¬ S.Passes) : S.IsPropSep.{u} S.propSep := by
  have hseps : S.SepsOK.{u} S.Zs (S.sepAt S.Z0.card) := sepAt_ok hS _
  by_cases h : ∃ t ∈ S.nL.T, ¬ ∃ p ∈ S.Zs, Sat (tI (oneT p.1)) t.lam fun _ => 0
  · have e : S.propSep = S.propSepL S.Zs (S.sepAt S.Z0.card) h.choose := dif_pos h
    rw [e]
    exact propSepL_ok hS hseps h.choose_spec.1 h.choose_spec.2
  · by_cases h' : ∃ t ∈ S.nR.T, ¬ ∃ p ∈ S.Zs, Sat (tI (oneT p.2)) t.lam fun _ => 0
    · have e : S.propSep = neg (S.swap.propSepL (swapZ S.Zs)
          (fun q x => neg (S.sepAt S.Z0.card q.swap x)) h'.choose) := by
        rw [propSep, dif_neg h, dif_pos h']
      rw [e]
      refine IsPropSep.of_swap (propSepL_ok hS.swap (sepsOK_swap hseps) h'.choose_spec.1 ?_)
      rintro ⟨q, hq, hlam⟩
      exact h'.choose_spec.2 ⟨q.swap, mem_swapZ.1 hq, hlam⟩
    · exfalso
      apply hP
      push Not at h h'
      exact ⟨h, h'⟩

end Setup

end UGF

end Dissertation
