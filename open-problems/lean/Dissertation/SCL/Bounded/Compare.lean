import Dissertation.SCL.Bounded.Interp
import Dissertation.LFP1.FromSCL
import Dissertation.Games.Compare

/-!
# Positive definitions of the rank comparisons (manuscript 012, Lemma `ord:compare`)

Positions of the evaluation game of `φ` are encoded as in `LFP1/FromSCL.lean`. A position is a
tuple of `nA φ` elements: a one-hot tag of its node over two elements `z ≠ o`, then the values of
the registers (`enc`). For lists of variables this file builds positive formulas:

* `wF ā`: the position at `ā` is winning (the fixed point of `ToLFP1.body`);
* `sF (ā b̄)`: `S(u, v)` for the positions `u, v` at `ā, b̄` (`Arena.SLt`);
* `lF (ā b̄)`: `L(u, v)` (`Arena.SLe`);
* `vdP ā`, `vdN ā`: `ā` encodes a position, and its negation.

`S` is a fixed point over pairs. Its body applies the step formula of `FromSCL` twice: once at `v`
for the Falsifier, by negating the step and its atoms (`sat_nnfN`), and once at `u` for the
Verifier (`sat_nnfP`). Each step runs inside a fixed point that does not use its own relation
variable. Such a fixed point only binds the step's variables to the encoding of a position. The
continuation of a step reads the other position from fresh variables. The step never rebinds
these variables (`QBelow`, `sat_nnf_frz`).

The correctness lemmas `sat_wF`, `sat_sF`, `sat_lF` hold at encodings of positions with a valid
path, under any assignment with `z ↦ zv`, `o ↦ ov`, `zv ≠ ov`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

open SCL SCL.Formula

namespace PF

variable {τ : Vocab}

/-! ### Negation normal form with frozen variables -/

/-- Every quantified variable is below `N`. -/
def QBelow {τ' : Vocab} (N : ℕ) : SCL.Formula τ' ℕ → Prop
  | .rel _ _ => True
  | .eq _ _ => True
  | .neg φ => QBelow N φ
  | .conj φ ψ => QBelow N φ ∧ QBelow N ψ
  | .disj φ ψ => QBelow N φ ∧ QBelow N ψ
  | .ex x φ => x < N ∧ QBelow N φ
  | .all x φ => x < N ∧ QBelow N φ
  | .claim _ => True
  | .label _ φ => QBelow N φ

/-- `sat_nnf` when the atoms are correct only at assignments that keep the variables from `N` on,
for a formula that quantifies only below `N`. -/
theorem sat_nnf_frz {τ' : Vocab} {A : Type u} (I : τ.Interp A) (I' : τ'.Interp A)
    (ρ : ℕ → List A → Prop) (atom : (R : τ'.Sym) → (Fin (τ'.arity R) → ℕ) → Bool → Fml τ)
    (good : τ'.Sym → Bool → Prop) (N : ℕ) (s₀ : ℕ → A)
    (hatom : ∀ R ys b (s : ℕ → A), good R b → (∀ x, N ≤ x → s x = s₀ x) →
      ((atom R ys b).Sat I ρ s ↔ (I' R (s ∘ ys) ↔ b = true))) :
    ∀ (φ : SCL.Formula τ' ℕ) (b : Bool), PolOK good φ b → QBelow N φ → ∀ s : ℕ → A,
      (∀ x, N ≤ x → s x = s₀ x) → ((nnf atom φ b).Sat I ρ s ↔ (φ.Sat I' s ↔ b = true)) := by
  intro φ
  induction φ with
  | rel R ys => intro b h _ s hs; exact hatom R ys b s h hs
  | eq x y => intro b _ _ s _; exact Iff.rfl
  | neg φ ih =>
    intro b h hq s hs
    rw [show nnf atom (.neg φ) b = nnf atom φ (!b) from rfl, ih (!b) h hq s hs]
    cases b <;> simp [Formula.Sat]
  | conj φ ψ ih₁ ih₂ =>
    intro b h hq s hs
    have h₁ := ih₁ b h.1 hq.1 s hs
    have h₂ := ih₂ b h.2 hq.2 s hs
    cases b
    · simp only [nnf, Bool.false_eq_true, ite_false, Fml.Sat, h₁, h₂, Formula.Sat]
      tauto
    · simp only [nnf, ite_true, Fml.Sat, h₁, h₂, Formula.Sat]
      tauto
  | disj φ ψ ih₁ ih₂ =>
    intro b h hq s hs
    have h₁ := ih₁ b h.1 hq.1 s hs
    have h₂ := ih₂ b h.2 hq.2 s hs
    cases b
    · simp only [nnf, Bool.false_eq_true, ite_false, Fml.Sat, h₁, h₂, Formula.Sat]
      tauto
    · simp only [nnf, ite_true, Fml.Sat, h₁, h₂, Formula.Sat]
      tauto
  | ex x φ ih =>
    intro b h hq s hs
    have h' := fun a => ih b h hq.2 (Function.update s x a) fun y hy => by
      rw [Function.update_of_ne (by have := hq.1; omega)]
      exact hs y hy
    cases b
    · simp only [nnf, Bool.false_eq_true, ite_false, Fml.Sat, h', Formula.Sat]
      simp
    · simp only [nnf, ite_true, Fml.Sat, h', Formula.Sat]
      simp
  | all x φ ih =>
    intro b h hq s hs
    have h' := fun a => ih b h hq.2 (Function.update s x a) fun y hy => by
      rw [Function.update_of_ne (by have := hq.1; omega)]
      exact hs y hy
    cases b
    · simp only [nnf, Bool.false_eq_true, ite_false, Fml.Sat, h', Formula.Sat]
      simp
    · simp only [nnf, ite_true, Fml.Sat, h', Formula.Sat]
      simp
  | claim L => intro b _ _ s _; cases b <;> simp [nnf, Fml.Sat, Formula.Sat]
  | label L φ ih => intro b h hq s hs; exact ih b h hq s hs

/-- `X` occurs only negatively. -/
def goodXN (n : ℕ) : (τ.ext n).Sym → Bool → Prop
  | none, b => b = false
  | some _, _ => True

theorem polOK_neg_of_XPol {n : ℕ} : ∀ (φ : SCL.Formula (τ.ext n) ℕ) (b : Bool), φ.XPol b →
    PolOK (goodXN n) φ (!b)
  | .rel none _, true, _ => rfl
  | .rel none _, false, h => absurd h Bool.false_ne_true
  | .rel (some _) _, _, _ => trivial
  | .eq _ _, _, _ => trivial
  | .neg φ, b, h => polOK_neg_of_XPol φ (!b) h
  | .conj φ ψ, b, h => ⟨polOK_neg_of_XPol φ b h.1, polOK_neg_of_XPol ψ b h.2⟩
  | .disj φ ψ, b, h => ⟨polOK_neg_of_XPol φ b h.1, polOK_neg_of_XPol ψ b h.2⟩
  | .ex _ φ, b, h => polOK_neg_of_XPol φ b h
  | .all _ φ, b, h => polOK_neg_of_XPol φ b h
  | .claim _, _, h => h.elim
  | .label _ _, _, h => h.elim

theorem frv_nnf {τ' : Vocab} (atom : (R : τ'.Sym) → (Fin (τ'.arity R) → ℕ) → Bool → Fml τ)
    (S : Set ℕ) (hS : ∀ R ys b, (atom R ys b).frv ⊆ S) :
    ∀ (φ : SCL.Formula τ' ℕ) (b : Bool), (nnf atom φ b).frv ⊆ S := by
  intro φ
  induction φ with
  | rel R ys => intro b; exact hS R ys b
  | eq x y => intro b v hv; simp [nnf, Fml.frv] at hv
  | neg φ ih => intro b; exact ih (!b)
  | conj φ ψ ih₁ ih₂ => intro b; cases b <;> exact Set.union_subset (ih₁ _) (ih₂ _)
  | disj φ ψ ih₁ ih₂ => intro b; cases b <;> exact Set.union_subset (ih₁ _) (ih₂ _)
  | ex x φ ih => intro b; cases b <;> exact ih _
  | all x φ ih => intro b; cases b <;> exact ih _
  | claim L => intro b v hv; cases b <;> simp [nnf, Fml.frv] at hv
  | label L φ ih => intro b; exact ih b

theorem fv_nnf {τ' : Vocab} (atom : (R : τ'.Sym) → (Fin (τ'.arity R) → ℕ) → Bool → Fml τ)
    (S : Set ℕ) (hS : ∀ R ys b, (atom R ys b).fv ⊆ S ∪ Set.range ys) :
    ∀ (φ : SCL.Formula τ' ℕ) (b : Bool), (nnf atom φ b).fv ⊆ S ∪ {v | v ∈ φ.varList} := by
  intro φ
  induction φ with
  | rel R ys =>
    intro b v hv
    rcases hS R ys b hv with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_ofFn.2 h)
  | eq x y =>
    intro b v hv
    right
    simp only [nnf, Fml.fv, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> simp [Formula.varList]
  | neg φ ih => intro b; exact ih (!b)
  | conj φ ψ ih₁ ih₂ =>
    intro b v hv
    have key : v ∈ (nnf atom φ b).fv ∨ v ∈ (nnf atom ψ b).fv := by
      cases b <;> simpa [nnf, Fml.fv] using hv
    rcases key with h | h
    · rcases ih₁ b h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_append.2 (Or.inl h'))
    · rcases ih₂ b h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_append.2 (Or.inr h'))
  | disj φ ψ ih₁ ih₂ =>
    intro b v hv
    have key : v ∈ (nnf atom φ b).fv ∨ v ∈ (nnf atom ψ b).fv := by
      cases b <;> simpa [nnf, Fml.fv] using hv
    rcases key with h | h
    · rcases ih₁ b h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_append.2 (Or.inl h'))
    · rcases ih₂ b h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_append.2 (Or.inr h'))
  | ex x φ ih =>
    intro b v hv
    have key : v ∈ (nnf atom φ b).fv := by
      cases b <;> simp only [nnf, Bool.false_eq_true, ite_false, ite_true, Fml.fv] at hv <;>
        exact hv.1
    rcases ih b key with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)
  | all x φ ih =>
    intro b v hv
    have key : v ∈ (nnf atom φ b).fv := by
      cases b <;> simp only [nnf, Bool.false_eq_true, ite_false, ite_true, Fml.fv] at hv <;>
        exact hv.1
    rcases ih b key with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)
  | claim L => intro b v hv; cases b <;> simp [nnf, Fml.fv] at hv
  | label L φ ih => intro b; exact ih b

namespace Fml

/-- Iterated `∨`. -/
def disjs (l : List (Fml τ)) : Fml τ := l.foldr or ff

theorem sat_disjs {A : Type u} (I : τ.Interp A) (ρ : ℕ → List A → Prop) (s : ℕ → A) :
    ∀ l : List (Fml τ), (disjs l).Sat I ρ s ↔ ∃ φ ∈ l, φ.Sat I ρ s
  | [] => by simp [disjs, Sat]
  | φ :: l => by
    show φ.Sat I ρ s ∨ (disjs l).Sat I ρ s ↔ _
    rw [sat_disjs I ρ s l]
    simp

theorem wf_disjs (Γ : ℕ → Option ℕ) : ∀ (l : List (Fml τ)), (∀ φ ∈ l, φ.WF Γ) → (disjs l).WF Γ
  | [], _ => trivial
  | φ :: l, h => ⟨h φ (by simp), wf_disjs Γ l fun ψ hψ => h ψ (by simp [hψ])⟩

end Fml

end PF

open PF PF.Fml

namespace ToLFP1

variable {τ : Vocab} (φ : Formula τ ℕ)

/-! ### The step formulas quantify only over registers -/

theorem qBelow_disjList {τ' : Vocab} {N : ℕ} {ff : Formula τ' ℕ} (hff : QBelow N ff) :
    ∀ ds : List (Formula τ' ℕ), (∀ d ∈ ds, QBelow N d) → QBelow N (disjList ff ds)
  | [], _ => hff
  | d :: ds, h => ⟨h d List.mem_cons_self,
      qBelow_disjList hff ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem qBelow_stepAt {N : ℕ} (p : List Bool) : ∀ (ψ : Formula τ ℕ) (pol : Bool),
    (∀ v ∈ ψ.varList, v < N) → QBelow N (stepAt φ p ψ pol)
  | .rel _ _, true, _ => trivial
  | .rel _ _, false, _ => trivial
  | .eq _ _, true, _ => trivial
  | .eq _ _, false, _ => trivial
  | .neg _, _, _ => trivial
  | .conj _ _, true, _ => ⟨trivial, trivial⟩
  | .conj _ _, false, _ => ⟨trivial, trivial⟩
  | .disj _ _, true, _ => ⟨trivial, trivial⟩
  | .disj _ _, false, _ => ⟨trivial, trivial⟩
  | .ex x _, true, h => ⟨h x List.mem_cons_self, trivial⟩
  | .ex x _, false, h => ⟨h x List.mem_cons_self, trivial⟩
  | .all x _, true, h => ⟨h x List.mem_cons_self, trivial⟩
  | .all x _, false, h => ⟨h x List.mem_cons_self, trivial⟩
  | .claim _, _, _ => trivial
  | .label _ _, _, _ => trivial

theorem qBelow_step {N : ℕ} (hN : base φ ≤ N) (p : List Bool) (pol : Bool) :
    QBelow N (step φ p pol) := by
  unfold step
  split
  · next ψ h =>
    exact qBelow_stepAt φ p ψ pol fun v hv => (lt_base φ (varList_subAt h v hv)).trans_le hN
  · trivial

theorem qBelow_body {N : ℕ} (hN : base φ ≤ N) : QBelow N (body φ) := by
  unfold body
  refine qBelow_disjList ?_ _ fun d hd => ?_
  · trivial
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
  exact ⟨trivial, qBelow_step φ hN _ _⟩

/-! ### The variables of the step formulas -/

theorem varList_nxt {q : List Bool} {b : Bool} {v : ℕ} (hv : v ∈ (nxt φ q b).varList) :
    v ∈ φ.varList ∨ base φ ≤ v := by
  simp only [nxt, Formula.varList, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  induction i using Fin.addCases with
  | left j =>
    right
    simp only [Fin.append_left, tagF]
    split_ifs <;> simp [zV, oV]
  | right i =>
    left
    simp only [Fin.append_right]
    exact regsF_mem φ i

theorem varList_stepAt {p : List Bool} {ψ : Formula τ ℕ}
    (hψ : ∀ v ∈ ψ.varList, v ∈ φ.varList) (pol : Bool) {v : ℕ}
    (hv : v ∈ (stepAt φ p ψ pol).varList) : v ∈ φ.varList ∨ base φ ≤ v := by
  have hn : ∀ q b, v ∈ (nxt φ q b).varList → v ∈ φ.varList ∨ base φ ≤ v :=
    fun q b h => varList_nxt φ h
  cases ψ with
  | rel R ys => cases pol <;> exact Or.inl (hψ v hv)
  | eq x y => cases pol <;> exact Or.inl (hψ v hv)
  | neg χ => exact hn _ _ hv
  | conj χ₁ χ₂ =>
    cases pol <;> rcases List.mem_append.1 hv with h | h <;> exact hn _ _ h
  | disj χ₁ χ₂ =>
    cases pol <;> rcases List.mem_append.1 hv with h | h <;> exact hn _ _ h
  | ex x χ =>
    cases pol <;> rcases List.mem_cons.1 hv with h | h
    all_goals first
      | exact Or.inl (hψ v (by rw [h]; exact List.mem_cons_self))
      | exact hn _ _ h
  | all x χ =>
    cases pol <;> rcases List.mem_cons.1 hv with h | h
    all_goals first
      | exact Or.inl (hψ v (by rw [h]; exact List.mem_cons_self))
      | exact hn _ _ h
  | claim L => exact hn _ _ hv
  | label L χ => exact hn _ _ hv

theorem varList_step {p : List Bool} {pol : Bool} {v : ℕ} (hv : v ∈ (step φ p pol).varList) :
    v ∈ φ.varList ∨ base φ ≤ v := by
  unfold step at hv
  split at hv
  · next ψ h => exact varList_stepAt φ (varList_subAt h) pol hv
  · exact varList_nxt φ hv

theorem varList_disjList {τ' : Vocab} {ff : Formula τ' ℕ} {v : ℕ} :
    ∀ ds : List (Formula τ' ℕ), v ∈ (disjList ff ds).varList → v ∈ ff.varList ∨ ∃ d ∈ ds, v ∈ d.varList
  | [], h => Or.inl h
  | d :: ds, h => by
    rcases List.mem_append.1 h with h | h
    · exact Or.inr ⟨d, List.mem_cons_self, h⟩
    · rcases varList_disjList ds h with h | ⟨d', hd', h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', h'⟩

theorem varList_body {v : ℕ} (hv : v ∈ (body φ).varList) : v ∈ φ.varList ∨ base φ ≤ v := by
  rcases varList_disjList _ hv with h | ⟨d, hd, h⟩
  · right
    simp only [Formula.varList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [oV]
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
    rcases List.mem_append.1 h with h | h
    · right
      simp only [Formula.varList, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp only [cV, oV] <;> omega
    · exact varList_step φ h

/-! ### Fixed-point variables, fresh blocks, the root -/

/-- The fixed-point variables of `ToLFP1`, as a list: tags, then registers. -/
def xsL : List ℕ := List.ofFn (xs φ)

/-- A bound above the tag variables, `z` and `o`. -/
def top : ℕ := base φ + 2 + nT φ

/-- The `i`-th block of fresh variables, above `top φ`. -/
def fr (i : ℕ) : List ℕ := blk (nA φ) (top φ) i

/-- The variables of the root position: the tag of `([], +)` and the registers. -/
def rootL : List ℕ := List.ofFn (us φ)

theorem length_xsL : (xsL φ).length = nA φ := by simp [xsL]

theorem length_fr (i : ℕ) : (fr φ i).length = nA φ := by simp [fr]

theorem length_rootL : (rootL φ).length = nA φ := by simp [rootL]

theorem nodup_xsL : (xsL φ).Nodup := List.nodup_ofFn.2 (xs_injective φ)

theorem nodup_fr (i : ℕ) : (fr φ i).Nodup := nodup_blk _ _ _

theorem lt_top_of_mem_xsL {v : ℕ} (hv : v ∈ xsL φ) : v < top φ := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
  induction i using Fin.addCases with
  | left j => simp [xs, cV, top]
  | right r =>
    have := regsF_lt φ r
    simp only [xs, Fin.append_right, top]
    omega

theorem top_le_of_mem_fr {i v : ℕ} (hv : v ∈ fr φ i) : top φ ≤ v := off_le_of_mem_blk hv

theorem base_le_top : base φ ≤ top φ := by unfold top; omega

theorem zV_lt_top : zV φ < top φ := by unfold zV top; omega

theorem oV_lt_top : oV φ < top φ := by unfold oV top; omega

theorem zV_not_mem_xsL : zV φ ∉ xsL φ := fun h => zV_not_mem φ (List.mem_ofFn.1 h)

theorem oV_not_mem_xsL : oV φ ∉ xsL φ := fun h => oV_not_mem φ (List.mem_ofFn.1 h)

theorem not_mem_fr_of_lt_top {i v : ℕ} (hv : v < top φ) : v ∉ fr φ i :=
  fun h => absurd (top_le_of_mem_fr φ h) (not_le.2 hv)

theorem not_mem_xsL_of_top_le {v : ℕ} (hv : top φ ≤ v) : v ∉ xsL φ :=
  fun h => absurd (lt_top_of_mem_xsL φ h) (not_lt.2 hv)

theorem nodup_xsL_fr (i : ℕ) : (xsL φ ++ fr φ i).Nodup :=
  List.nodup_append.2 ⟨nodup_xsL φ, nodup_fr φ i, fun _ ha _ hb hab =>
    absurd (top_le_of_mem_fr φ (hab ▸ hb)) (not_le.2 (lt_top_of_mem_xsL φ ha))⟩

theorem nodup_fr01 : (fr φ 0 ++ fr φ 1).Nodup :=
  List.nodup_append.2 ⟨nodup_fr φ 0, nodup_fr φ 1, fun _ ha _ hb hab => by
    subst hab
    have h0 := mem_blk.1 ha
    have h1 := mem_blk.1 hb
    omega⟩

theorem mem_xsL_of_mem_varList {v : ℕ} (hv : v ∈ φ.varList) : v ∈ xsL φ := by
  obtain ⟨i, rfl⟩ := exists_regsF φ hv
  exact List.mem_ofFn.2 ⟨Fin.natAdd (nT φ) i, by simp [xs]⟩

theorem nT_pos : 0 < nT φ := by
  have h : (([] : List Bool), true) ∈ nodes φ := (mem_nodes φ).2 (nil_mem_paths φ)
  exact List.length_pos_of_mem h

theorem nA_pos : 0 < nA φ := by
  have := nT_pos φ
  unfold nA
  omega

/-! ### Continuations -/

/-- Atoms for a continuation at positive polarity: `X(ȳ)` becomes `C(ȳ)`. -/
def atomP (C : List ℕ → Fml τ) :
    (R : (τ.ext (nA φ)).Sym) → (Fin ((τ.ext (nA φ)).arity R) → ℕ) → Bool → Fml τ
  | none, ys, b => if b then C (List.ofFn (n := nA φ) ys) else .ff
  | some R, ys, b => .lit b R ys

/-- Atoms for a continuation at negative polarity: `¬X(ȳ)` becomes `C(ȳ)`. -/
def atomN (C : List ℕ → Fml τ) :
    (R : (τ.ext (nA φ)).Sym) → (Fin ((τ.ext (nA φ)).arity R) → ℕ) → Bool → Fml τ
  | none, ys, b => if b then .ff else C (List.ofFn (n := nA φ) ys)
  | some R, ys, b => .lit b R ys

theorem frv_atomP (C : List ℕ → Fml τ) (S : Set ℕ) (hC : ∀ l, (C l).frv ⊆ S) :
    ∀ R ys b, (atomP φ C R ys b).frv ⊆ S
  | none, _, true => hC _
  | none, _, false => fun _ h => by simp [atomP, Fml.frv] at h
  | some _, _, _ => fun _ h => by simp [atomP, Fml.frv] at h

theorem frv_atomN (C : List ℕ → Fml τ) (S : Set ℕ) (hC : ∀ l, (C l).frv ⊆ S) :
    ∀ R ys b, (atomN φ C R ys b).frv ⊆ S
  | none, _, true => fun _ h => by simp [atomN, Fml.frv] at h
  | none, _, false => hC _
  | some _, _, _ => fun _ h => by simp [atomN, Fml.frv] at h

theorem fv_atomP (C : List ℕ → Fml τ) (S : Set ℕ)
    (hC : ∀ zs : Fin (nA φ) → ℕ, (C (List.ofFn zs)).fv ⊆ S ∪ Set.range zs) :
    ∀ R ys b, (atomP φ C R ys b).fv ⊆ S ∪ Set.range ys
  | none, ys, true => hC ys
  | none, _, false => fun _ h => by simp [atomP, Fml.fv] at h
  | some _, _, _ => fun _ h => Or.inr h

theorem fv_atomN (C : List ℕ → Fml τ) (S : Set ℕ)
    (hC : ∀ zs : Fin (nA φ) → ℕ, (C (List.ofFn zs)).fv ⊆ S ∪ Set.range zs) :
    ∀ R ys b, (atomN φ C R ys b).fv ⊆ S ∪ Set.range ys
  | none, _, true => fun _ h => by simp [atomN, Fml.fv] at h
  | none, ys, false => hC ys
  | some _, _, _ => fun _ h => Or.inr h

theorem wf_atomP (C : List ℕ → Fml τ) (Γ : ℕ → Option ℕ)
    (hC : ∀ zs : Fin (nA φ) → ℕ, (C (List.ofFn zs)).WF Γ) : ∀ R ys b, (atomP φ C R ys b).WF Γ
  | none, ys, true => hC ys
  | none, _, false => trivial
  | some _, _, _ => trivial

theorem wf_atomN (C : List ℕ → Fml τ) (Γ : ℕ → Option ℕ)
    (hC : ∀ zs : Fin (nA φ) → ℕ, (C (List.ofFn zs)).WF Γ) : ∀ R ys b, (atomN φ C R ys b).WF Γ
  | none, _, true => trivial
  | none, ys, false => hC ys
  | some _, _, _ => trivial

/-- The free variables of a step formula, outside the fixed-point variables, are those of its
atoms, or at least `base φ` (`z`, `o` and the tags). -/
theorem fv_nnf_body
    (atom : (R : (τ.ext (nA φ)).Sym) → (Fin ((τ.ext (nA φ)).arity R) → ℕ) → Bool → Fml τ)
    (S : Set ℕ) (hS : ∀ R ys b, (atom R ys b).fv ⊆ S ∪ Set.range ys) (b : Bool) {v : ℕ}
    (hv : v ∈ (nnf atom (body φ) b).fv) (hx : v ∉ xsL φ) : v ∈ S ∨ base φ ≤ v := by
  rcases fv_nnf atom S hS (body φ) b hv with h | h
  · exact Or.inl h
  · rcases varList_body φ h with h' | h'
    · exact absurd (mem_xsL_of_mem_varList φ h') hx
    · exact Or.inr h'

/-! ### The formulas -/

/-- The body of `W`: the step formula, with `X` the relation variable `0`. -/
def bW : Fml τ := nnf (atomP φ fun zs => .rvar 0 zs) (body φ) true

/-- `W(ā)`: the position at `ā` is winning. -/
def wF (as : List ℕ) : Fml τ := .lfp 0 (xsL φ) (bW φ) as

/-- The body of the inner step: `X(ȳ)` becomes `S(ȳ, v')`, with `v'` in the block `2`. -/
def bIn : Fml τ := nnf (atomP φ fun zs => .rvar 1 (zs ++ fr φ 2)) (body φ) true

/-- `u ∈ cpre_V {u' | S(u', v')}`, for `u` at `ā` and `v'` at `b̄`; `S` is the relation
variable `1`. The fixed point is degenerate: it copies `ā` to the fixed-point variables and `b̄` to
the block `2`. -/
def innerF (as bs : List ℕ) : Fml τ := .lfp 2 (xsL φ ++ fr φ 2) (bIn φ) (as ++ bs)

/-- The body of the outer step, at negative polarity: `¬X(ȳ)` becomes the inner step at `ȳ`. -/
def bOut (as : List ℕ) : Fml τ := nnf (atomN φ fun ys => innerF φ as ys) (body φ) false

/-- `v ∈ cpre_F {v' | u ∈ cpre_V {u' | S(u', v')}}`, for `u` at `ā` and `v` at `b̄`. -/
def outerF (as bs : List ℕ) : Fml τ := .lfp 2 (xsL φ) (bOut φ as) bs

/-- The body of `S`, with `u` in the block `0` and `v` in the block `1`. -/
def bS : Fml τ := .and (wF φ (fr φ 0)) (outerF φ (fr φ 0) (fr φ 1))

/-- `S(u, v)`, for `u, v` at `args`. -/
def sF (args : List ℕ) : Fml τ := .lfp 1 (fr φ 0 ++ fr φ 1) (bS φ) args

/-- The body of `L`: the step formula at `u`, where `X(ȳ)` becomes `S(ȳ, v)`, `v` in the
block `2`. -/
def bL : Fml τ := nnf (atomP φ fun zs => sF φ (zs ++ fr φ 2)) (body φ) true

/-- `L(u, v)`, for `u, v` at `args`. -/
def lF (args : List ℕ) : Fml τ := .lfp 2 (xsL φ ++ fr φ 2) (bL φ) args

/-- The tag equations (`pos`) or inequations (`¬pos`) of node `j` at `ā`. -/
def tagEqs (pos : Bool) (as : List ℕ) (j : Fin (nT φ)) : List (Fml τ) :=
  (List.finRange (nT φ)).map fun i : Fin (nT φ) => .eq pos (as.getD i.1 0) (tagF φ (node φ j) i)

/-- `ā` encodes a position. -/
def vdP (as : List ℕ) : Fml τ :=
  disjs ((List.finRange (nT φ)).map fun j => conjs (tagEqs φ true as j))

/-- `ā` does not encode a position. -/
def vdN (as : List ℕ) : Fml τ :=
  conjs ((List.finRange (nT φ)).map fun j => disjs (tagEqs φ false as j))

/-! ### Free relation variables -/

theorem frv_bW : (bW φ).frv ⊆ {0} :=
  frv_nnf _ {0} (frv_atomP φ (fun zs => .rvar 0 zs) {0} fun _ _ h => h) _ _

theorem frv_wF (as : List ℕ) : (wF φ as).frv ⊆ ∅ := fun _ hv => (hv.2 (frv_bW φ hv.1)).elim

theorem frv_bIn : (bIn φ).frv ⊆ {1} :=
  frv_nnf _ {1} (frv_atomP φ (fun zs => .rvar 1 (zs ++ fr φ 2)) {1} fun _ _ h => h) _ _

theorem frv_innerF (as bs : List ℕ) : (innerF φ as bs).frv ⊆ {1} := fun _ hv => frv_bIn φ hv.1

theorem frv_bOut (as : List ℕ) : (bOut φ as).frv ⊆ {1} :=
  frv_nnf _ {1} (frv_atomN φ (fun ys => innerF φ as ys) {1} fun l => frv_innerF φ as l) _ _

theorem frv_outerF (as bs : List ℕ) : (outerF φ as bs).frv ⊆ {1} :=
  fun _ hv => frv_bOut φ as hv.1

theorem frv_bS : (bS φ).frv ⊆ {1} :=
  Set.union_subset (fun v hv => absurd (frv_wF φ _ hv) (Set.notMem_empty v)) (frv_outerF φ _ _)

theorem frv_sF (args : List ℕ) : (sF φ args).frv ⊆ ∅ := fun _ hv => (hv.2 (frv_bS φ hv.1)).elim

theorem frv_bL : (bL φ).frv ⊆ ∅ :=
  frv_nnf _ ∅ (frv_atomP φ (fun zs => sF φ (zs ++ fr φ 2)) ∅ fun _ => frv_sF φ _) _ _

theorem frv_lF (args : List ℕ) : (lF φ args).frv ⊆ ∅ := fun _ hv => frv_bL φ hv.1

theorem two_not_mem_frv_bIn : 2 ∉ (bIn φ).frv := fun h => by
  have := frv_bIn φ h
  simp at this

theorem two_not_mem_frv_bOut (as : List ℕ) : 2 ∉ (bOut φ as).frv := fun h => by
  have := frv_bOut φ as h
  simp at this

theorem two_not_mem_frv_bL : 2 ∉ (bL φ).frv := fun h => Set.notMem_empty _ (frv_bL φ h)

/-! ### Free variables -/

theorem fv_wF {as : List ℕ} {v : ℕ} (hv : v ∈ (wF φ as).fv) : v ∈ as ∨ base φ ≤ v := by
  rcases hv with ⟨h1, h2⟩ | h
  · rcases fv_nnf_body φ _ ∅ (fv_atomP φ (fun zs => .rvar 0 zs) ∅ fun zs w hw =>
      Or.inr (List.mem_ofFn.1 hw)) true h1 h2 with h | h
    · exact absurd h (Set.notMem_empty v)
    · exact Or.inr h
  · exact Or.inl h

theorem fv_bIn {v : ℕ} (hv : v ∈ (bIn φ).fv) (hx : v ∉ xsL φ) : v ∈ fr φ 2 ∨ base φ ≤ v := by
  refine fv_nnf_body φ _ {y | y ∈ fr φ 2}
    (fv_atomP φ (fun zs => .rvar 1 (zs ++ fr φ 2)) _ fun zs w hw => ?_) true hv hx
  rcases List.mem_append.1 hw with h | h
  · exact Or.inr (List.mem_ofFn.1 h)
  · exact Or.inl h

theorem fv_innerF {as bs : List ℕ} {v : ℕ} (hv : v ∈ (innerF φ as bs).fv) :
    v ∈ as ∨ v ∈ bs ∨ base φ ≤ v := by
  rcases hv with ⟨h1, h2⟩ | h
  · have h2' : v ∉ xsL φ ∧ v ∉ fr φ 2 :=
      ⟨fun h => h2 (List.mem_append.2 (Or.inl h)), fun h => h2 (List.mem_append.2 (Or.inr h))⟩
    rcases fv_bIn φ h1 h2'.1 with h | h
    · exact absurd h h2'.2
    · exact Or.inr (Or.inr h)
  · rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem fv_bOut {as : List ℕ} {v : ℕ} (hv : v ∈ (bOut φ as).fv) (hx : v ∉ xsL φ) :
    v ∈ as ∨ base φ ≤ v := by
  have h := fv_nnf_body φ _ {y | y ∈ as ∨ base φ ≤ y}
    (fv_atomN φ (fun ys => innerF φ as ys) _ fun zs w hw => by
      rcases fv_innerF φ hw with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (List.mem_ofFn.1 h)
      · exact Or.inl (Or.inr h)) false hv hx
  rcases h with h | h
  · exact h
  · exact Or.inr h

theorem fv_outerF {as bs : List ℕ} {v : ℕ} (hv : v ∈ (outerF φ as bs).fv) :
    v ∈ as ∨ v ∈ bs ∨ base φ ≤ v := by
  rcases hv with ⟨h1, h2⟩ | h
  · rcases fv_bOut φ h1 h2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem base_le_of_mem_fv_bS {v : ℕ} (hv : v ∈ (bS φ).fv) : base φ ≤ v := by
  have hfr : ∀ i, v ∈ fr φ i → base φ ≤ v := fun i h =>
    (base_le_top φ).trans (top_le_of_mem_fr φ h)
  rcases hv with h | h
  · rcases fv_wF φ h with h | h
    · exact hfr 0 h
    · exact h
  · rcases fv_outerF φ h with h | h | h
    · exact hfr 0 h
    · exact hfr 1 h
    · exact h

/-! ### Well-formedness -/

theorem wf_bW (Γ : ℕ → Option ℕ) (hΓ : Γ 0 = some (nA φ)) : (bW φ).WF Γ :=
  wf_nnf _ Γ (fun _ _ => True)
    (fun R ys b _ => wf_atomP φ (fun zs => .rvar 0 zs) Γ (fun zs => by simp [Fml.WF, hΓ]) R ys b)
    _ _
    (polOK_true _ _)

theorem wf_wF (Γ : ℕ → Option ℕ) {as : List ℕ} (has : as.length = nA φ) : (wF φ as).WF Γ :=
  ⟨nodup_xsL φ, by rw [has, length_xsL], wf_bW φ _ (by simp [length_xsL])⟩

theorem wf_bIn (Γ : ℕ → Option ℕ) (hΓ : Γ 1 = some (nA φ + nA φ)) : (bIn φ).WF Γ :=
  wf_nnf _ Γ (fun _ _ => True)
    (fun R ys b _ => wf_atomP φ (fun zs => .rvar 1 (zs ++ fr φ 2)) Γ
      (fun zs => by simp [Fml.WF, hΓ, length_fr]) R ys b) _ _
    (polOK_true _ _)

theorem wf_innerF (Γ : ℕ → Option ℕ) (hΓ : Γ 1 = some (nA φ + nA φ)) {as bs : List ℕ}
    (has : as.length = nA φ) (hbs : bs.length = nA φ) : (innerF φ as bs).WF Γ :=
  ⟨nodup_xsL_fr φ 2, by simp [has, hbs, length_xsL, length_fr],
    wf_bIn φ _ (by rw [Function.update_of_ne (by decide)]; exact hΓ)⟩

theorem wf_bOut (Γ : ℕ → Option ℕ) (hΓ : Γ 1 = some (nA φ + nA φ)) {as : List ℕ}
    (has : as.length = nA φ) : (bOut φ as).WF Γ :=
  wf_nnf _ Γ (fun _ _ => True)
    (fun R ys b _ => wf_atomN φ (fun ys => innerF φ as ys) Γ
      (fun zs => wf_innerF φ Γ hΓ has (by simp)) R ys b) _ _
    (polOK_true _ _)

theorem wf_outerF (Γ : ℕ → Option ℕ) (hΓ : Γ 1 = some (nA φ + nA φ)) {as bs : List ℕ}
    (has : as.length = nA φ) (hbs : bs.length = nA φ) : (outerF φ as bs).WF Γ :=
  ⟨nodup_xsL φ, by rw [hbs, length_xsL],
    wf_bOut φ _ (by rw [Function.update_of_ne (by decide)]; exact hΓ) has⟩

theorem wf_bS (Γ : ℕ → Option ℕ) (hΓ : Γ 1 = some (nA φ + nA φ)) : (bS φ).WF Γ :=
  ⟨wf_wF φ Γ (length_fr φ 0), wf_outerF φ Γ hΓ (length_fr φ 0) (length_fr φ 1)⟩

theorem wf_sF (Γ : ℕ → Option ℕ) {args : List ℕ} (hargs : args.length = nA φ + nA φ) :
    (sF φ args).WF Γ :=
  ⟨nodup_fr01 φ, by simp [hargs, length_fr], wf_bS φ _ (by simp [length_fr])⟩

theorem wf_bL (Γ : ℕ → Option ℕ) : (bL φ).WF Γ :=
  wf_nnf _ Γ (fun _ _ => True)
    (fun R ys b _ => wf_atomP φ (fun zs => sF φ (zs ++ fr φ 2)) Γ
      (fun zs => wf_sF φ Γ (by simp [length_fr])) R ys b) _ _
    (polOK_true _ _)

theorem wf_lF (Γ : ℕ → Option ℕ) {args : List ℕ} (hargs : args.length = nA φ + nA φ) :
    (lF φ args).WF Γ :=
  ⟨nodup_xsL_fr φ 2, by simp [hargs, length_xsL, length_fr], wf_bL φ _⟩

theorem wf_vdP (Γ : ℕ → Option ℕ) (as : List ℕ) : (vdP φ as).WF Γ :=
  wf_disjs Γ _ fun ψ hψ => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
    exact wf_conjs Γ _ fun χ hχ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hχ
      trivial

theorem wf_vdN (Γ : ℕ → Option ℕ) (as : List ℕ) : (vdN φ as).WF Γ :=
  wf_conjs Γ _ fun ψ hψ => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
    exact wf_disjs Γ _ fun χ hχ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hχ
      trivial

/-! ### Semantics at encoded positions -/

section Sem

variable {A : Type u} (I : τ.Interp A) (zv ov : A)

/-- The encoding of a position, as a list. -/
def encL (c : Pos ℕ A) : List A := List.ofFn (enc φ zv ov c)

theorem length_encL (c : Pos ℕ A) : (encL φ zv ov c).length = nA φ := List.length_ofFn

/-- `σ` sits at the encoding of `c`: `z ↦ zv`, `o ↦ ov`, and the tags and registers of `c`. -/
structure At (σ : ℕ → A) (c : Pos ℕ A) : Prop where
  z : σ (zV φ) = zv
  o : σ (oV φ) = ov
  tag : ∀ j : Fin (nT φ), σ (cV φ j) = if node φ j = (c.path, c.pol) then ov else zv
  reg : ∀ v ∈ φ.varList, σ v = c.asg v

theorem at_congr {σ σ' : ℕ → A} {c : Pos ℕ A} (h : At φ zv ov σ c)
    (h' : ∀ v, v < top φ → σ' v = σ v) : At φ zv ov σ' c where
  z := (h' _ (zV_lt_top φ)).trans h.z
  o := (h' _ (oV_lt_top φ)).trans h.o
  tag j := (h' _ (by have := j.2; unfold cV top; omega)).trans (h.tag j)
  reg v hv := (h' _ ((lt_base φ hv).trans_le (base_le_top φ))).trans (h.reg v hv)

theorem at_updL {σ : ℕ → A} (hz : σ (zV φ) = zv) (ho : σ (oV φ) = ov) (c : Pos ℕ A) :
    At φ zv ov (updL σ (xsL φ) (encL φ zv ov c)) c := by
  rw [show updL σ (xsL φ) (encL φ zv ov c) = updAll σ (xs φ) (enc φ zv ov c) from
    LFP1.updL_ofFn σ (xs_injective φ) _]
  exact
    { z := (updAll_of_not_mem σ (xs φ) _ _ (zV_not_mem φ)).trans hz
      o := (updAll_of_not_mem σ (xs φ) _ _ (oV_not_mem φ)).trans ho
      tag := fun j => updAll_enc_tag φ zv ov σ c j
      reg := fun v hv => updAll_enc_reg φ zv ov σ c hv }

/-- **A step at positive polarity**: with a continuation `C` that defines `R` at assignments that
keep the variables from `base φ` on, the step formula says `c ∈ cpre_V {c' | R(c')}`. -/
theorem sat_nnfP (hzo : zv ≠ ov) (C : List ℕ → Fml τ) (R : List A → Prop)
    (ρ : ℕ → List A → Prop) {σ : ℕ → A} {c : Pos ℕ A} (hσ : At φ zv ov σ c)
    (hc : c.path ∈ φ.paths)
    (hC : ∀ (s : ℕ → A) (zs : Fin (nA φ) → ℕ), (∀ x, base φ ≤ x → s x = σ x) →
      ((C (List.ofFn zs)).Sat I ρ s ↔ R (List.ofFn (s ∘ zs)))) :
    (nnf (atomP φ C) (body φ) true).Sat I ρ σ ↔
      c ∈ (arena I φ).cpre .ver {c' | R (encL φ zv ov c')} := by
  have h := sat_nnf_frz I (I.ext fun t : Fin (nA φ) → A => R (List.ofFn t)) ρ (atomP φ C)
    (goodX (nA φ)) (base φ) σ ?_ (body φ) true (polOK_of_XPol _ _ (body_XPol φ))
    (qBelow_body φ le_rfl) σ (fun _ _ => rfl)
  · rw [h, sat_body φ I zv ov hzo _ hσ.o hσ.tag hc, sat_step φ I zv ov _ hσ.z hσ.o hσ.reg hc]
    simp only [iff_true]
    exact Iff.rfl
  · intro R' ys b s hgood hs
    cases R' with
    | none =>
      simp only [goodX] at hgood
      subst hgood
      show (C (List.ofFn (n := nA φ) ys)).Sat I ρ s ↔
        (R (List.ofFn (n := nA φ) (s ∘ ys)) ↔ true = true)
      rw [hC s ys hs]
      simp
    | some R' => exact Iff.rfl

/-- **A step at negative polarity**: the negated step formula says `c ∈ cpre_F {c' | R(c')}`. -/
theorem sat_nnfN (hzo : zv ≠ ov) (C : List ℕ → Fml τ) (R : List A → Prop)
    (ρ : ℕ → List A → Prop) {σ : ℕ → A} {c : Pos ℕ A} (hσ : At φ zv ov σ c)
    (hc : c.path ∈ φ.paths)
    (hC : ∀ (s : ℕ → A) (zs : Fin (nA φ) → ℕ), (∀ x, base φ ≤ x → s x = σ x) →
      ((C (List.ofFn zs)).Sat I ρ s ↔ R (List.ofFn (s ∘ zs)))) :
    (nnf (atomN φ C) (body φ) false).Sat I ρ σ ↔
      c ∈ (arena I φ).cpre .fal {c' | R (encL φ zv ov c')} := by
  have h := sat_nnf_frz I (I.ext fun t : Fin (nA φ) → A => ¬ R (List.ofFn t)) ρ (atomN φ C)
    (goodXN (nA φ)) (base φ) σ ?_ (body φ) false (polOK_neg_of_XPol _ _ (body_XPol φ))
    (qBelow_body φ le_rfl) σ (fun _ _ => rfl)
  · rw [h, sat_body φ I zv ov hzo _ hσ.o hσ.tag hc, sat_step φ I zv ov _ hσ.z hσ.o hσ.reg hc]
    simp only [Bool.false_eq_true, iff_false]
    exact ((arena I φ).mem_cpre_fal_iff (v := c) (Z := {c' | R (encL φ zv ov c')})).symm
  · intro R' ys b s hgood hs
    cases R' with
    | none =>
      simp only [goodXN] at hgood
      subst hgood
      show (C (List.ofFn (n := nA φ) ys)).Sat I ρ s ↔
        (¬ R (List.ofFn (n := nA φ) (s ∘ ys)) ↔ false = true)
      rw [hC s ys hs]
      simp
    | some R' => exact Iff.rfl

/-! #### `W` -/

theorem opF_bW (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) (P : List A → Prop) {c : Pos ℕ A} (hc : c.path ∈ φ.paths) :
    opF I 0 (xsL φ) (bW φ) ρ σ P (encL φ zv ov c) ↔
      c ∈ (arena I φ).cpre .ver {c' | P (encL φ zv ov c')} := by
  refine (and_iff_right (by rw [length_encL, length_xsL])).trans ?_
  refine sat_nnfP φ I zv ov hzo _ P _ (at_updL φ zv ov hz ho c) hc fun s zs _ => ?_
  show Function.update ρ 0 P 0 ((List.ofFn zs).map s) ↔ _
  rw [Function.update_self, List.map_ofFn]

/-- **`W` is the set of winning positions.** -/
theorem lfpF_bW (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {c : Pos ℕ A} (hc : c.path ∈ φ.paths) :
    lfpF I 0 (xsL φ) (bW φ) ρ σ (encL φ zv ov c) ↔ c ∈ (arena I φ).attr .ver := by
  constructor
  · intro hl
    let P : List A → Prop := fun t =>
      ∀ c' : Pos ℕ A, c'.path ∈ φ.paths → t = encL φ zv ov c' → c' ∈ (arena I φ).attr .ver
    have hP : ∀ t, opF I 0 (xsL φ) (bW φ) ρ σ P t → P t := by
      intro t ht c' hc' htc
      subst htc
      rw [opF_bW φ I zv ov hzo ρ hz ho P hc'] at ht
      apply ((arena I φ).mem_attr_iff).2
      refine (arena I φ).cpre_of_moves ?_ ht
      intro w hw hP'
      exact hP' w (move_valid φ hc' hw) rfl
    exact lfpF_least hP hl c hc rfl
  · intro hmem
    have hsub : (arena I φ).attr .ver ⊆
        {c | c.path ∈ φ.paths → lfpF I 0 (xsL φ) (bW φ) ρ σ (encL φ zv ov c)} := by
      apply (arena I φ).attr_subset_of_cpre_subset
      intro c hcp hc
      apply lfpF_pre
      rw [opF_bW φ I zv ov hzo ρ hz ho _ hc]
      refine (arena I φ).cpre_of_moves ?_ hcp
      intro w hw h
      exact h (move_valid φ hc hw)
    exact hsub hmem hc

theorem sat_wF (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {as : List ℕ} {c : Pos ℕ A} (has : as.map σ = encL φ zv ov c)
    (hc : c.path ∈ φ.paths) :
    (wF φ as).Sat I ρ σ ↔ c ∈ (arena I φ).attr .ver := by
  rw [wF, Fml.sat_lfp_iff, has]
  exact lfpF_bW φ I zv ov hzo ρ hz ho hc

/-! #### The inner and the outer step -/

theorem sat_innerF (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {as bs : List ℕ} {c : Pos ℕ A} (has : as.map σ = encL φ zv ov c)
    (hc : c.path ∈ φ.paths) (hbs : bs.length = nA φ) :
    (innerF φ as bs).Sat I ρ σ ↔
      c ∈ (arena I φ).cpre .ver {c' | ρ 1 (encL φ zv ov c' ++ bs.map σ)} := by
  rw [innerF, Fml.sat_lfp_iff, lfpF_const I (two_not_mem_frv_bIn φ), List.map_append, has]
  refine (and_iff_right (by simp [length_encL, hbs, length_xsL, length_fr])).trans ?_
  rw [updL_append σ (xsL φ) (fr φ 2) (encL φ zv ov c) (bs.map σ)
    (by rw [length_encL, length_xsL])]
  have hat : At φ zv ov (updL (updL σ (xsL φ) (encL φ zv ov c)) (fr φ 2) (bs.map σ)) c :=
    at_congr φ zv ov (at_updL φ zv ov hz ho c) fun v hv =>
      updL_of_not_mem _ _ _ (not_mem_fr_of_lt_top φ hv)
  have hfr : (fr φ 2).map (updL (updL σ (xsL φ) (encL φ zv ov c)) (fr φ 2) (bs.map σ)) =
      bs.map σ := updL_map _ _ _ (nodup_fr φ 2) (by simp [hbs, length_fr])
  refine sat_nnfP φ I zv ov hzo _ (fun l => ρ 1 (l ++ bs.map σ)) ρ hat hc fun s zs hs => ?_
  have hfr' : (fr φ 2).map s = bs.map σ := by
    rw [← hfr]
    exact List.map_congr_left fun v hv => hs v ((base_le_top φ).trans (top_le_of_mem_fr φ hv))
  show ρ 1 ((List.ofFn zs ++ fr φ 2).map s) ↔ _
  rw [List.map_append, List.map_ofFn, hfr']

theorem sat_outerF (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {as bs : List ℕ} (htop : ∀ v ∈ as, top φ ≤ v) {c d : Pos ℕ A}
    (has : as.map σ = encL φ zv ov c) (hc : c.path ∈ φ.paths)
    (hbs : bs.map σ = encL φ zv ov d) (hd : d.path ∈ φ.paths) :
    (outerF φ as bs).Sat I ρ σ ↔
      d ∈ (arena I φ).cpre .fal
        {d' | c ∈ (arena I φ).cpre .ver {c' | ρ 1 (encL φ zv ov c' ++ encL φ zv ov d')}} := by
  rw [outerF, Fml.sat_lfp_iff, lfpF_const I (two_not_mem_frv_bOut φ as), hbs]
  refine (and_iff_right (by rw [length_encL, length_xsL])).trans ?_
  have hat := at_updL φ zv ov hz ho d
  refine sat_nnfN φ I zv ov hzo _
    (fun l => c ∈ (arena I φ).cpre .ver {c' | ρ 1 (encL φ zv ov c' ++ l)}) ρ hat hd
    fun s zs hs => ?_
  have hs' : ∀ v, top φ ≤ v → s v = σ v := fun v hv => by
    rw [hs v ((base_le_top φ).trans hv)]
    exact updL_of_not_mem _ _ _ (not_mem_xsL_of_top_le φ hv)
  have has' : as.map s = encL φ zv ov c := by
    rw [List.map_congr_left fun v hv => hs' v (htop v hv)]
    exact has
  have hz' : s (zV φ) = zv := by
    rw [hs (zV φ) (by unfold zV; omega)]
    exact hat.z
  have ho' : s (oV φ) = ov := by
    rw [hs (oV φ) (by unfold oV; omega)]
    exact hat.o
  refine (sat_innerF φ I zv ov hzo ρ hz' ho' has' hc (by simp)).trans ?_
  rw [List.map_ofFn]

/-! #### `S` -/

theorem opF_bS (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) (P : List A → Prop) {c d : Pos ℕ A} (hc : c.path ∈ φ.paths)
    (hd : d.path ∈ φ.paths) :
    opF I 1 (fr φ 0 ++ fr φ 1) (bS φ) ρ σ P (encL φ zv ov c ++ encL φ zv ov d) ↔
      c ∈ (arena I φ).attr .ver ∧ d ∈ (arena I φ).cpre .fal
        {d' | c ∈ (arena I φ).cpre .ver {c' | P (encL φ zv ov c' ++ encL φ zv ov d')}} := by
  refine (and_iff_right (by simp [length_encL, length_fr])).trans ?_
  have hm := updL_map σ (fr φ 0 ++ fr φ 1) (encL φ zv ov c ++ encL φ zv ov d) (nodup_fr01 φ)
    (by simp [length_encL, length_fr])
  rw [List.map_append] at hm
  obtain ⟨h0, h1⟩ := List.append_inj hm (by simp [length_encL, length_fr])
  have hlow : ∀ v, v < top φ →
      updL σ (fr φ 0 ++ fr φ 1) (encL φ zv ov c ++ encL φ zv ov d) v = σ v := fun v hv =>
    updL_of_not_mem _ _ _ (fun h => by
      rcases List.mem_append.1 h with h | h <;> exact not_mem_fr_of_lt_top φ hv h)
  have hz' := (hlow _ (zV_lt_top φ)).trans hz
  have ho' := (hlow _ (oV_lt_top φ)).trans ho
  show (wF φ (fr φ 0)).Sat I (Function.update ρ 1 P) _ ∧
      (outerF φ (fr φ 0) (fr φ 1)).Sat I (Function.update ρ 1 P) _ ↔ _
  rw [sat_wF φ I zv ov hzo _ hz' ho' h0 hc,
    sat_outerF φ I zv ov hzo _ hz' ho' (fun v hv => top_le_of_mem_fr φ hv) h0 hc h1 hd,
    Function.update_self]

/-- **`S` is the manuscript's `S`**, by `Arena.slt_pre` and `Arena.slt_least`. -/
theorem lfpF_sF (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {c d : Pos ℕ A} (hc : c.path ∈ φ.paths) (hd : d.path ∈ φ.paths) :
    lfpF I 1 (fr φ 0 ++ fr φ 1) (bS φ) ρ σ (encL φ zv ov c ++ encL φ zv ov d) ↔
      (arena I φ).SLt c d := by
  constructor
  · intro hl
    let P : List A → Prop := fun t => ∀ u v : Pos ℕ A, u.path ∈ φ.paths → v.path ∈ φ.paths →
      t = encL φ zv ov u ++ encL φ zv ov v → (arena I φ).SLt u v
    have hP : ∀ t, opF I 1 (fr φ 0 ++ fr φ 1) (bS φ) ρ σ P t → P t := by
      intro t ht u v hu hv htuv
      subst htuv
      rw [opF_bS φ I zv ov hzo ρ hz ho P hu hv] at ht
      refine (arena I φ).slt_pre ht.1 ((arena I φ).cpre_of_moves ?_ ht.2)
      intro v' hmv h'
      refine (arena I φ).cpre_of_moves ?_ h'
      intro u' hmu h''
      exact h'' u' v' (move_valid φ hu hmu) (move_valid φ hv hmv) rfl
    exact lfpF_least hP hl c d hc hd rfl
  · intro hs
    refine (arena I φ).slt_least {c : Pos ℕ A | c.path ∈ φ.paths}
      (fun v hv w hw => move_valid φ hv hw)
      (fun u v => lfpF I 1 (fr φ 0 ++ fr φ 1) (bS φ) ρ σ (encL φ zv ov u ++ encL φ zv ov v))
      (fun u hu v hv hW hcp => ?_) c hc d hd hs
    exact lfpF_pre ((opF_bS φ I zv ov hzo ρ hz ho _ hu hv).2 ⟨hW, hcp⟩)

theorem sat_sF (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {args : List ℕ} {c d : Pos ℕ A}
    (hargs : args.map σ = encL φ zv ov c ++ encL φ zv ov d)
    (hc : c.path ∈ φ.paths) (hd : d.path ∈ φ.paths) :
    (sF φ args).Sat I ρ σ ↔ (arena I φ).SLt c d := by
  rw [sF, Fml.sat_lfp_iff, hargs]
  exact lfpF_sF φ I zv ov hzo ρ hz ho hc hd

/-! #### `L` -/

theorem sat_lF (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {args : List ℕ} {c d : Pos ℕ A}
    (hargs : args.map σ = encL φ zv ov c ++ encL φ zv ov d)
    (hc : c.path ∈ φ.paths) (hd : d.path ∈ φ.paths) :
    (lF φ args).Sat I ρ σ ↔ (arena I φ).SLe c d := by
  rw [lF, Fml.sat_lfp_iff, lfpF_const I (two_not_mem_frv_bL φ), hargs]
  refine (and_iff_right (by simp [length_encL, length_xsL, length_fr])).trans ?_
  rw [updL_append σ (xsL φ) (fr φ 2) (encL φ zv ov c) (encL φ zv ov d)
    (by rw [length_encL, length_xsL])]
  have hat : At φ zv ov
      (updL (updL σ (xsL φ) (encL φ zv ov c)) (fr φ 2) (encL φ zv ov d)) c :=
    at_congr φ zv ov (at_updL φ zv ov hz ho c) fun v hv =>
      updL_of_not_mem _ _ _ (not_mem_fr_of_lt_top φ hv)
  have hfr : (fr φ 2).map (updL (updL σ (xsL φ) (encL φ zv ov c)) (fr φ 2) (encL φ zv ov d)) =
      encL φ zv ov d := updL_map _ _ _ (nodup_fr φ 2) (by simp [length_encL, length_fr])
  refine (sat_nnfP φ I zv ov hzo _ (fun l => lfpF I 1 (fr φ 0 ++ fr φ 1) (bS φ) ρ
      (updL (updL σ (xsL φ) (encL φ zv ov c)) (fr φ 2) (encL φ zv ov d)) (l ++ encL φ zv ov d))
      ρ hat hc ?_).trans ?_
  · intro s zs hs
    have hfr' : (fr φ 2).map s = encL φ zv ov d := by
      rw [← hfr]
      exact List.map_congr_left fun v hv =>
        hs v ((base_le_top φ).trans (top_le_of_mem_fr φ hv))
    show lfpF I 1 (fr φ 0 ++ fr φ 1) (bS φ) ρ s ((List.ofFn zs ++ fr φ 2).map s) ↔ _
    rw [List.map_append, List.map_ofFn, hfr']
    exact lfpF_congr I (fun v hv _ => hs v (base_le_of_mem_fv_bS φ hv)) (fun _ _ _ => rfl) _
  · refine Iff.trans ?_ ((arena I φ).sle_iff_cpre).symm
    exact cpre_congr I fun w hw => lfpF_sF φ I zv ov hzo ρ hat.z hat.o (move_valid φ hc hw) hd

/-! #### Decoding -/

theorem map_eq_ofFn_getD {as : List ℕ} (hl : as.length = nA φ) (σ : ℕ → A) :
    as.map σ = List.ofFn (fun i : Fin (nA φ) => σ (as.getD i 0)) := by
  apply List.ext_getElem (by simp [hl])
  intro n h1 h2
  have hn : n < as.length := by simpa using h1
  simp [List.getElem?_eq_getElem hn]

theorem sat_vdP (ρ : ℕ → List A → Prop) (σ : ℕ → A) (as : List ℕ) :
    (vdP φ as).Sat I ρ σ ↔
      ∃ j : Fin (nT φ), ∀ i : Fin (nT φ), σ (as.getD i 0) = σ (tagF φ (node φ j) i) := by
  simp [vdP, tagEqs, sat_disjs, sat_conjs, Fml.Sat]

theorem sat_vdN (ρ : ℕ → List A → Prop) (σ : ℕ → A) (as : List ℕ) :
    (vdN φ as).Sat I ρ σ ↔ ¬ (vdP φ as).Sat I ρ σ := by
  rw [sat_vdP]
  simp [vdN, tagEqs, sat_disjs, sat_conjs, Fml.Sat]

/-- **Decoding**: `vdP ā` holds iff `ā` is the encoding of a position with a valid path. -/
theorem sat_vdP_iff (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {as : List ℕ} (hl : as.length = nA φ) :
    (vdP φ as).Sat I ρ σ ↔ ∃ c : Pos ℕ A, c.path ∈ φ.paths ∧ as.map σ = encL φ zv ov c := by
  rw [sat_vdP, map_eq_ofFn_getD φ hl]
  have htag : ∀ nd i, σ (tagF φ nd i) = if node φ i = nd then ov else zv := fun nd i => by
    unfold tagF
    split_ifs
    · exact ho
    · exact hz
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨⟨(node φ j).1, updAll σ (regsF φ) (fun r => σ (as.getD (nT φ + r) 0)),
      (node φ j).2⟩, (mem_nodes φ).1 (List.getElem_mem _), ?_⟩
    unfold encL
    congr 1
    funext i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.val_castAdd, enc, Fin.append_left]
      rw [hj i, htag]
    | right r =>
      simp only [Fin.val_natAdd, enc, Fin.append_right]
      rw [updAll_apply σ (regsF_injective φ)]
  · rintro ⟨c, hc, he⟩
    obtain ⟨j, hj⟩ := exists_node φ ((mem_nodes φ (pol := c.pol)).2 hc)
    refine ⟨j, fun i => ?_⟩
    have := congrFun (List.ofFn_inj.1 he) (Fin.castAdd (nR φ) i)
    simp only [Fin.val_castAdd, enc, Fin.append_left] at this
    rw [this, htag, hj]

theorem sat_vdN_iff (ρ : ℕ → List A → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {as : List ℕ} (hl : as.length = nA φ) :
    (vdN φ as).Sat I ρ σ ↔ ¬ ∃ c : Pos ℕ A, c.path ∈ φ.paths ∧ as.map σ = encL φ zv ov c := by
  rw [sat_vdN, sat_vdP_iff φ I zv ov ρ hz ho hl]

/-- The root, `([], s, +)`, at the variables `rootL φ`. -/
theorem map_rootL {σ s : ℕ → A} (hz : σ (zV φ) = zv) (ho : σ (oV φ) = ov)
    (hreg : ∀ v ∈ φ.varList, σ v = s v) :
    (rootL φ).map σ = encL φ zv ov ⟨[], s, true⟩ := by
  rw [rootL, List.map_ofFn]
  unfold encL
  congr 1
  funext i
  induction i using Fin.addCases with
  | left j =>
    simp only [Function.comp_apply, us, Fin.append_left, tagF, enc]
    split_ifs
    · exact ho
    · exact hz
  | right i =>
    simp only [Function.comp_apply, us, Fin.append_right, enc]
    exact hreg _ (regsF_mem φ i)

end Sem

end ToLFP1

end Dissertation
