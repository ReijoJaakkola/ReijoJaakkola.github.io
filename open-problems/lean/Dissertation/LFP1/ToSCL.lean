import Dissertation.PF.Compile

/-!
# `LFP₁ ≤ SCL` with a linear translation (Theorem 4.21, first half)

An `LFP₁` formula is a positive formula after pushing negations inside its first-order parts
(`nnf`), which keeps the length within a factor of two. With the translation of positive formulas
into SCL (`PF/Compile.lean`, factor twelve), every well-formed `LFP₁` formula `ψ` has an equivalent
SCL formula of length at most `24 (|ψ| + 1)` (`lfp1_le_scl`), for every vocabulary.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

open SCL SCL.Formula

namespace PF

variable {τ : Vocab}

/-! ### Negation normal form -/

/-- The negation normal form at polarity `b` (`true`: the formula, `false`: its negation), with
atoms translated by `atom`. Labels are dropped; claims, which are false in Tarski semantics,
become `⊥` or `⊤`. -/
def nnf {τ' : Vocab} (atom : (R : τ'.Sym) → (Fin (τ'.arity R) → ℕ) → Bool → Fml τ) :
    SCL.Formula τ' ℕ → Bool → Fml τ
  | .rel R ys, b => atom R ys b
  | .eq x y, b => .eq b x y
  | .neg φ, b => nnf atom φ (!b)
  | .conj φ ψ, b => if b then .and (nnf atom φ b) (nnf atom ψ b)
      else .or (nnf atom φ b) (nnf atom ψ b)
  | .disj φ ψ, b => if b then .or (nnf atom φ b) (nnf atom ψ b)
      else .and (nnf atom φ b) (nnf atom ψ b)
  | .ex x φ, b => if b then .ex x (nnf atom φ b) else .all x (nnf atom φ b)
  | .all x φ, b => if b then .all x (nnf atom φ b) else .ex x (nnf atom φ b)
  | .claim _, b => if b then .ff else .tt
  | .label _ φ, b => nnf atom φ b

/-- Every atom `R` occurs with a polarity allowed by `good`. -/
def PolOK {τ' : Vocab} (good : τ'.Sym → Bool → Prop) : SCL.Formula τ' ℕ → Bool → Prop
  | .rel R _, b => good R b
  | .eq _ _, _ => True
  | .neg φ, b => PolOK good φ (!b)
  | .conj φ ψ, b => PolOK good φ b ∧ PolOK good ψ b
  | .disj φ ψ, b => PolOK good φ b ∧ PolOK good ψ b
  | .ex _ φ, b => PolOK good φ b
  | .all _ φ, b => PolOK good φ b
  | .claim _, _ => True
  | .label _ φ, b => PolOK good φ b

theorem polOK_true {τ' : Vocab} : ∀ (φ : SCL.Formula τ' ℕ) (b : Bool), PolOK (fun _ _ => True) φ b
  | .rel _ _, _ => trivial
  | .eq _ _, _ => trivial
  | .neg φ, b => polOK_true φ (!b)
  | .conj φ ψ, b => ⟨polOK_true φ b, polOK_true ψ b⟩
  | .disj φ ψ, b => ⟨polOK_true φ b, polOK_true ψ b⟩
  | .ex _ φ, b => polOK_true φ b
  | .all _ φ, b => polOK_true φ b
  | .claim _, _ => trivial
  | .label _ φ, b => polOK_true φ b

theorem sat_nnf {τ' : Vocab} {A : Type u} (I : τ.Interp A) (I' : τ'.Interp A)
    (ρ : ℕ → List A → Prop) (atom : (R : τ'.Sym) → (Fin (τ'.arity R) → ℕ) → Bool → Fml τ)
    (good : τ'.Sym → Bool → Prop)
    (hatom : ∀ R ys b (s : ℕ → A), good R b →
      ((atom R ys b).Sat I ρ s ↔ (I' R (s ∘ ys) ↔ b = true))) :
    ∀ (φ : SCL.Formula τ' ℕ) (b : Bool), PolOK good φ b → ∀ s : ℕ → A,
      ((nnf atom φ b).Sat I ρ s ↔ (φ.Sat I' s ↔ b = true)) := by
  intro φ
  induction φ with
  | rel R ys => intro b h s; exact hatom R ys b s h
  | eq x y => intro b _ s; exact Iff.rfl
  | neg φ ih =>
    intro b h s
    rw [show nnf atom (.neg φ) b = nnf atom φ (!b) from rfl, ih (!b) h s]
    cases b <;> simp [Formula.Sat]
  | conj φ ψ ih₁ ih₂ =>
    intro b h s
    have h₁ := ih₁ b h.1 s
    have h₂ := ih₂ b h.2 s
    cases b
    · simp only [nnf, Bool.false_eq_true, ite_false, Fml.Sat, h₁, h₂, Formula.Sat]
      tauto
    · simp only [nnf, ite_true, Fml.Sat, h₁, h₂, Formula.Sat]
      tauto
  | disj φ ψ ih₁ ih₂ =>
    intro b h s
    have h₁ := ih₁ b h.1 s
    have h₂ := ih₂ b h.2 s
    cases b
    · simp only [nnf, Bool.false_eq_true, ite_false, Fml.Sat, h₁, h₂, Formula.Sat]
      tauto
    · simp only [nnf, ite_true, Fml.Sat, h₁, h₂, Formula.Sat]
      tauto
  | ex x φ ih =>
    intro b h s
    have h' := fun a => ih b h (Function.update s x a)
    cases b
    · simp only [nnf, Bool.false_eq_true, ite_false, Fml.Sat, h', Formula.Sat]
      simp
    · simp only [nnf, ite_true, Fml.Sat, h', Formula.Sat]
      simp
  | all x φ ih =>
    intro b h s
    have h' := fun a => ih b h (Function.update s x a)
    cases b
    · simp only [nnf, Bool.false_eq_true, ite_false, Fml.Sat, h', Formula.Sat]
      simp
    · simp only [nnf, ite_true, Fml.Sat, h', Formula.Sat]
      simp
  | claim L => intro b _ s; cases b <;> simp [nnf, Fml.Sat, Formula.Sat]
  | label L φ ih => intro b h s; exact ih b h s

theorem wf_nnf {τ' : Vocab} (atom : (R : τ'.Sym) → (Fin (τ'.arity R) → ℕ) → Bool → Fml τ)
    (Γ : ℕ → Option ℕ) (good : τ'.Sym → Bool → Prop)
    (hatom : ∀ R ys b, good R b → (atom R ys b).WF Γ) :
    ∀ (φ : SCL.Formula τ' ℕ) (b : Bool), PolOK good φ b → (nnf atom φ b).WF Γ := by
  intro φ
  induction φ with
  | rel R ys => intro b h; exact hatom R ys b h
  | eq x y => intro b _; trivial
  | neg φ ih => intro b h; exact ih (!b) h
  | conj φ ψ ih₁ ih₂ => intro b h; cases b <;> exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩
  | disj φ ψ ih₁ ih₂ => intro b h; cases b <;> exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩
  | ex x φ ih => intro b h; cases b <;> exact ih _ h
  | all x φ ih => intro b h; cases b <;> exact ih _ h
  | claim L => intro b _; cases b <;> trivial
  | label L φ ih => intro b h; exact ih b h

theorem len_nnf {τ' : Vocab} (atom : (R : τ'.Sym) → (Fin (τ'.arity R) → ℕ) → Bool → Fml τ)
    (hatom : ∀ R ys b, (atom R ys b).len ≤ 2 * (τ'.arity R + 1)) :
    ∀ (φ : SCL.Formula τ' ℕ) (b : Bool), (nnf atom φ b).len ≤ 2 * φ.len := by
  intro φ
  induction φ with
  | rel R ys => intro b; exact hatom R ys b
  | eq x y => intro b; cases b <;> simp [nnf, Fml.len, Formula.len]
  | neg φ ih => intro b; have := ih (!b); simp only [nnf, Formula.len]; omega
  | conj φ ψ ih₁ ih₂ =>
    intro b
    have := ih₁ b
    have := ih₂ b
    cases b <;> simp only [nnf, Bool.false_eq_true, ite_false, ite_true, Fml.len, Formula.len] <;>
      omega
  | disj φ ψ ih₁ ih₂ =>
    intro b
    have := ih₁ b
    have := ih₂ b
    cases b <;> simp only [nnf, Bool.false_eq_true, ite_false, ite_true, Fml.len, Formula.len] <;>
      omega
  | ex x φ ih =>
    intro b
    have := ih b
    cases b <;> simp only [nnf, Bool.false_eq_true, ite_false, ite_true, Fml.len, Formula.len] <;>
      omega
  | all x φ ih =>
    intro b
    have := ih b
    cases b <;> simp only [nnf, Bool.false_eq_true, ite_false, ite_true, Fml.len, Formula.len] <;>
      omega
  | claim L => intro b; cases b <;> simp [nnf, Fml.len, Formula.len]
  | label L φ ih => intro b; have := ih b; simp only [nnf, Formula.len]; omega

/-- Atoms of a first-order formula: literals. -/
def atomFO : (R : τ.Sym) → (Fin (τ.arity R) → ℕ) → Bool → Fml τ :=
  fun R ys b => .lit b R ys

/-- Atoms of the body of a fixed point: `X(ȳ)` becomes the relation variable `0`. -/
def atomX (n : ℕ) : (R : (τ.ext n).Sym) → (Fin ((τ.ext n).arity R) → ℕ) → Bool → Fml τ
  | none, ys, b => if b then .rvar 0 (List.ofFn (n := n) ys) else .ff
  | some R, ys, b => .lit b R ys

/-- `X` occurs only positively. -/
def goodX (n : ℕ) : (τ.ext n).Sym → Bool → Prop
  | none, b => b = true
  | some _, _ => True

theorem polOK_of_XPol {n : ℕ} : ∀ (φ : SCL.Formula (τ.ext n) ℕ) (b : Bool), φ.XPol b →
    PolOK (goodX n) φ b
  | .rel none _, _, h => h
  | .rel (some _) _, _, _ => trivial
  | .eq _ _, _, _ => trivial
  | .neg φ, b, h => polOK_of_XPol φ (!b) h
  | .conj φ ψ, b, h => ⟨polOK_of_XPol φ b h.1, polOK_of_XPol ψ b h.2⟩
  | .disj φ ψ, b, h => ⟨polOK_of_XPol φ b h.1, polOK_of_XPol ψ b h.2⟩
  | .ex _ φ, b, h => polOK_of_XPol φ b h
  | .all _ φ, b, h => polOK_of_XPol φ b h
  | .claim _, _, h => h.elim
  | .label _ _, _, h => h.elim

end PF

open PF

namespace LFP1

variable {τ : Vocab}

/-- The positive formula of an `LFP₁` formula. Every fixed point binds the relation variable `0`;
fixed points are not nested in `LFP₁`. -/
def toPF : LFP1 τ → Fml τ
  | fo φ => nnf atomFO φ true
  | lfp n xs φ us => .lfp 0 (List.ofFn xs) (nnf (atomX n) φ true) (List.ofFn us)
  | conj φ ψ => .and φ.toPF ψ.toPF
  | disj φ ψ => .or φ.toPF ψ.toPF
  | ex x φ => .ex x φ.toPF
  | all x φ => .all x φ.toPF

theorem updL_ofFn {A : Type u} (s : ℕ → A) {n : ℕ} {xs : Fin n → ℕ} (hxs : Function.Injective xs)
    (t : Fin n → A) : updL s (List.ofFn xs) (List.ofFn t) = updAll s xs t := by
  funext v
  by_cases hv : v ∈ Set.range xs
  · obtain ⟨i, rfl⟩ := hv
    have h1 : xs i = (List.ofFn xs)[i.1]'(by simp) := by simp
    rw [h1, updL_getElem s (List.nodup_ofFn.2 hxs) (by simp) i.1 (by simp),
      ← h1, updAll_apply s hxs t i]
    simp
  · rw [updAll_of_not_mem s xs t v hv, updL_of_not_mem]
    simpa [List.mem_ofFn] using hv

theorem sat_toPF {A : Type u} (I : τ.Interp A) :
    ∀ (ψ : LFP1 τ), ψ.WF → ∀ (ρ : ℕ → List A → Prop) (s : ℕ → A), ψ.toPF.Sat I ρ s ↔ ψ.Sat I s
  | fo φ, _, ρ, s => by
    have := sat_nnf I I ρ atomFO (fun _ _ => True) (fun R ys b s _ => Iff.rfl) φ true
      (polOK_true φ true) s
    simpa [toPF, LFP1.Sat] using this
  | lfp n xs φ us, h, ρ, s => by
    obtain ⟨hxs, hφ⟩ := h
    have hX : ∀ (P' : List A → Prop) (s' : ℕ → A),
        (nnf (atomX n) φ true).Sat I (Function.update ρ 0 P') s' ↔
          φ.Sat (I.ext fun t => P' (List.ofFn t)) s' := by
      intro P' s'
      have := sat_nnf I (I.ext fun t => P' (List.ofFn t)) (Function.update ρ 0 P') (atomX n)
        (goodX n) ?_ φ true (polOK_of_XPol φ true hφ) s'
      · simpa using this
      · intro R ys b s'' hgood
        cases R with
        | none =>
          simp only [goodX] at hgood
          subst hgood
          show P' ((List.ofFn (n := n) ys).map s'') ↔ (P' (List.ofFn (s'' ∘ ys)) ↔ true = true)
          rw [List.map_ofFn]
          simp
        | some R => exact Iff.rfl
    show (∀ P' : List A → Prop, (∀ t : List A, t.length = (List.ofFn xs).length →
        (nnf (atomX n) φ true).Sat I (Function.update ρ 0 P') (updL s (List.ofFn xs) t) → P' t) →
        P' ((List.ofFn us).map s)) ↔ _
    constructor
    · intro hPF P hP
      let P' : List A → Prop := fun l => ∃ t, l = List.ofFn t ∧ P t
      have hI : (I.ext fun t : Fin n → A => P' (List.ofFn t)) = I.ext P := by
        congr 1
        funext t
        apply propext
        constructor
        · rintro ⟨t', ht', hPt'⟩
          rw [List.ofFn_inj.1 ht']
          exact hPt'
        · intro hPt
          exact ⟨t, rfl, hPt⟩
      obtain ⟨t, ht, hPt⟩ := hPF P' (fun l hl hsat => by
        rw [List.length_ofFn] at hl
        have hl' : l = List.ofFn (fun i : Fin n => l[i.1]'(by omega)) := by
          apply List.ext_getElem <;> simp [hl]
        refine ⟨fun i => l[i.1]'(by omega), hl', ?_⟩
        rw [hl', hX, updL_ofFn s hxs, hI] at hsat
        exact hP _ hsat)
      rw [List.map_ofFn] at ht
      rw [List.ofFn_inj.1 ht]
      exact hPt
    · intro hL P' hP'
      have := hL (fun t => P' (List.ofFn t)) fun t ht => by
        refine hP' (List.ofFn t) (by simp) ?_
        rw [hX, updL_ofFn s hxs]
        exact ht
      simpa [List.map_ofFn] using this
  | conj φ ψ, h, ρ, s => by
    simp only [toPF, Fml.Sat, LFP1.Sat, sat_toPF I φ h.1, sat_toPF I ψ h.2]
  | disj φ ψ, h, ρ, s => by
    simp only [toPF, Fml.Sat, LFP1.Sat, sat_toPF I φ h.1, sat_toPF I ψ h.2]
  | ex x φ, h, ρ, s => by
    simp only [toPF, Fml.Sat, LFP1.Sat, sat_toPF I φ h]
  | all x φ, h, ρ, s => by
    simp only [toPF, Fml.Sat, LFP1.Sat, sat_toPF I φ h]

theorem wf_toPF : ∀ (ψ : LFP1 τ), ψ.WF → ∀ Γ : ℕ → Option ℕ, ψ.toPF.WF Γ
  | fo φ, _, Γ => wf_nnf atomFO Γ (fun _ _ => True) (fun _ _ _ _ => trivial) φ true
      (polOK_true φ true)
  | lfp n xs φ us, h, Γ => by
    refine ⟨List.nodup_ofFn.2 h.1, by simp, ?_⟩
    refine wf_nnf (atomX n) _ (goodX n) ?_ φ true (polOK_of_XPol φ true h.2)
    intro R ys b hgood
    cases R with
    | none =>
      simp only [goodX] at hgood
      subst hgood
      show Function.update Γ 0 (some (List.ofFn xs).length) 0 = some (List.ofFn (n := n) ys).length
      simp
    | some R => trivial
  | conj φ ψ, h, Γ => ⟨wf_toPF φ h.1 Γ, wf_toPF ψ h.2 Γ⟩
  | disj φ ψ, h, Γ => ⟨wf_toPF φ h.1 Γ, wf_toPF ψ h.2 Γ⟩
  | ex _ φ, h, Γ => wf_toPF φ h Γ
  | all _ φ, h, Γ => wf_toPF φ h Γ

theorem len_toPF : ∀ ψ : LFP1 τ, ψ.toPF.len ≤ 2 * ψ.len
  | fo φ => len_nnf atomFO (fun R ys b => by cases b <;> simp [atomFO, Fml.len] <;> omega) φ true
  | lfp n xs φ us => by
    have := len_nnf (atomX n) (fun R ys b => by
      cases R with
      | none =>
        cases b
        · show 1 ≤ 2 * (n + 1)
          omega
        · show (List.ofFn (n := n) ys).length + 1 ≤ 2 * (n + 1)
          simp only [List.length_ofFn]
          omega
      | some R => cases b <;> simp [atomX, Fml.len] <;> omega) φ true
    simp only [toPF, Fml.len, List.length_ofFn, LFP1.len]
    omega
  | conj φ ψ => by
    have := len_toPF φ
    have := len_toPF ψ
    simp only [toPF, Fml.len, LFP1.len]
    omega
  | disj φ ψ => by
    have := len_toPF φ
    have := len_toPF ψ
    simp only [toPF, Fml.len, LFP1.len]
    omega
  | ex _ φ => by
    have := len_toPF φ
    simp only [toPF, Fml.len, LFP1.len]
    omega
  | all _ φ => by
    have := len_toPF φ
    simp only [toPF, Fml.len, LFP1.len]
    omega

end LFP1

/-- **Theorem 4.21, `LFP₁ ≤ SCL`, with a linear translation** (dissertation pp. 99–101). Every
well-formed `LFP₁` formula has an equivalent SCL formula of length at most `24 (|ψ| + 1)`. This
holds for every vocabulary. -/
theorem lfp1_le_scl (τ : Vocab) :
    ∃ c : ℕ, ∀ ψ : LFP1 τ, ψ.WF → ∃ φ : SCL.Formula τ ℕ, φ.len ≤ c * (ψ.len + 1) ∧
      ∀ (A : Type u) (I : τ.Interp A) (s : ℕ → A), ψ.Sat I s ↔ SCL.Holds I φ s := by
  refine ⟨24, fun ψ hψ => ⟨ψ.toPF.toSCL, ?_, fun A I s => ?_⟩⟩
  · have h1 := PF.len_toSCL ψ.toPF
    have h2 := LFP1.len_toPF ψ
    omega
  · rw [PF.holds_toSCL I (LFP1.wf_toPF ψ hψ _) (fun _ _ => False) s, LFP1.sat_toPF I ψ hψ]

end Dissertation
