import Dissertation.SCL.Bounded.Arith

/-!
# Pairing on well-orders (manuscript 012, Lemma `ord:coding`)

The manuscript codes pairs of elements of a well-order by elements. It orders pairs by their larger
coordinate and then lexicographically (`ml`). A pair is coded by the element whose rank is one more
than the rank of the pair in `ml` (`pr`).

* `Codes ξ` is the class `C` of the manuscript in the form used here: `ξ` is a limit, and pairs from
  a well-order of type `ξ`, ordered by `ml`, have order type at most `ξ`. Then `pr` is defined on all
  pairs, injective, and never the least element.
* `notCodesF`: a positive formula, compiled into SCL, that defines `¬ Codes` on non-empty
  well-orders: there is a greatest element, or `type < type ml` (`ltF` of `OrdCmp.lean`). The order
  `ml` is first order (`ml_iff`).
* `codes_of_closed`: every `δ > ω` closed under `+` and `·` is in `Codes`. A pair whose larger
  coordinate lies below `M'` has `ml`-rank below `typein M' ^ 3`.
* `omega_le_of_codes`: every `ξ ∈ Codes` is at least `ω`.
* `PrF z x y`: a positive formula with `z = pr x y`, under `Codes`.

**Reorganization.** The manuscript's `C` asserts infinitude and the existence of codes for all
pairs. Here `C` says that `ml` has type at most `ξ` and that `ξ` is a limit. This makes the code of
`(x, y)` one more than the rank of `(x, y)`, and its graph positive. Comparisons use the
back-and-forth fixed point of `OrdCmp.lean`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace Bounded

open PF PF.Fml Ordinal

/-! ### The max-lex order -/

section MaxLex

variable {A : Type u} (r : A → A → Prop)

open Classical in
/-- The larger of two elements. -/
noncomputable def rmax (a b : A) : A := if r a b then b else a

/-- `p ↦ (max p, p)`. -/
noncomputable def mlEmb : A × A ↪ A × (A × A) :=
  ⟨fun p => (rmax r p.1 p.2, p), fun _ _ h => (Prod.mk.inj h).2⟩

/-- **The max-lex order** on pairs: by the larger coordinate, then lexicographically. -/
def ml : A × A → A × A → Prop := mlEmb r ⁻¹'o Prod.Lex r (Prod.Lex r r)

instance [IsWellOrder A r] : IsWellOrder (A × A) (ml r) :=
  (RelEmbedding.preimage (mlEmb r) (Prod.Lex r (Prod.Lex r r))).isWellOrder

/-- The larger coordinate of `p` lies below the larger coordinate of `q`. -/
def Below (p q : A × A) : Prop := (r p.1 q.1 ∨ r p.1 q.2) ∧ (r p.2 q.1 ∨ r p.2 q.2)

/-- The lexicographic order. -/
def Lx (p q : A × A) : Prop := r p.1 q.1 ∨ (p.1 = q.1 ∧ r p.2 q.2)

variable {r} [IsWellOrder A r]

theorem lt_rmax_iff {x a b : A} : r x (rmax r a b) ↔ r x a ∨ r x b := by
  unfold rmax
  split_ifs with h
  · exact ⟨Or.inr, fun h' => h'.elim (fun h'' => trans_of r h'' h) id⟩
  · refine ⟨Or.inl, fun h' => h'.elim id fun h'' => ?_⟩
    rcases trichotomous_of r a b with hab | rfl | hba
    · exact absurd hab h
    · exact h''
    · exact trans_of r h'' hba

theorem rmax_lt_iff {a b y : A} : r (rmax r a b) y ↔ r a y ∧ r b y := by
  unfold rmax
  split_ifs with h
  · exact ⟨fun h' => ⟨trans_of r h h', h'⟩, And.right⟩
  · refine ⟨fun h' => ⟨h', ?_⟩, And.left⟩
    rcases trichotomous_of r a b with hab | rfl | hba
    · exact absurd hab h
    · exact h'
    · exact trans_of r hba h'

theorem rmax_lt_rmax_iff {p q : A × A} :
    r (rmax r p.1 p.2) (rmax r q.1 q.2) ↔ Below r p q := by
  rw [rmax_lt_iff (r := r), lt_rmax_iff (r := r), lt_rmax_iff (r := r)]
  rfl

omit [IsWellOrder A r] in
theorem ml_def {p q : A × A} :
    ml r p q ↔ Prod.Lex r (Prod.Lex r r) (rmax r p.1 p.2, p) (rmax r q.1 q.2, q) := Iff.rfl

/-- `ml` is first order. -/
theorem ml_iff {p q : A × A} : ml r p q ↔ Below r p q ∨ (¬ Below r q p ∧ Lx r p q) := by
  have e1 : ml r p q ↔ r (rmax r p.1 p.2) (rmax r q.1 q.2) ∨
      (rmax r p.1 p.2 = rmax r q.1 q.2 ∧ Lx r p q) := by
    rw [ml_def]
    simp only [Prod.lex_def, Lx]
  have e2 : rmax r p.1 p.2 = rmax r q.1 q.2 ↔ ¬ Below r p q ∧ ¬ Below r q p := by
    rw [← rmax_lt_rmax_iff, ← rmax_lt_rmax_iff]
    constructor
    · intro h
      rw [h]
      exact ⟨irrefl_of r _, irrefl_of r _⟩
    · rintro ⟨h1, h2⟩
      rcases trichotomous_of r (rmax r p.1 p.2) (rmax r q.1 q.2) with h | h | h
      · exact absurd h h1
      · exact h
      · exact absurd h h2
  rw [e1, e2, rmax_lt_rmax_iff (r := r)]
  tauto

/-- The type of `ml` depends only on the type of the order. -/
theorem type_ml_congr {B B' : Type u} {r : B → B → Prop} {r' : B' → B' → Prop} [IsWellOrder B r]
    [IsWellOrder B' r'] (e : r ≃r r') : type (ml r) = type (ml r') := by
  refine RelIso.ordinalType_congr ⟨Equiv.prodCongr e.toEquiv e.toEquiv, fun {p q} => ?_⟩
  show ml r' (e p.1, e p.2) (e q.1, e q.2) ↔ ml r p q
  rw [ml_iff, ml_iff]
  simp only [Below, Lx, e.map_rel_iff, e.injective.eq_iff]

end MaxLex

/-! ### Templates -/

/-- `x < y`. -/
def ltA (x y : ℕ) : Fml ordVocab := .lit true () ![x, y]
/-- `¬ x < y`. -/
def nltA (x y : ℕ) : Fml ordVocab := .lit false () ![x, y]
/-- `Below`. -/
def belowP (a₁ a₂ b₁ b₂ : ℕ) : Fml ordVocab :=
  .and (.or (ltA a₁ b₁) (ltA a₁ b₂)) (.or (ltA a₂ b₁) (ltA a₂ b₂))
/-- `¬ Below`. -/
def belowN (a₁ a₂ b₁ b₂ : ℕ) : Fml ordVocab :=
  .or (.and (nltA a₁ b₁) (nltA a₁ b₂)) (.and (nltA a₂ b₁) (nltA a₂ b₂))
/-- `Lx`. -/
def lexP (a₁ a₂ b₁ b₂ : ℕ) : Fml ordVocab := .or (ltA a₁ b₁) (.and (.eq true a₁ b₁) (ltA a₂ b₂))
/-- `¬ Lx`. -/
def lexN (a₁ a₂ b₁ b₂ : ℕ) : Fml ordVocab :=
  .and (nltA a₁ b₁) (.or (.eq false a₁ b₁) (nltA a₂ b₂))
/-- `ml`. -/
def mlP (a₁ a₂ b₁ b₂ : ℕ) : Fml ordVocab :=
  .or (belowP a₁ a₂ b₁ b₂) (.and (belowN b₁ b₂ a₁ a₂) (lexP a₁ a₂ b₁ b₂))
/-- `¬ ml`. -/
def mlN (a₁ a₂ b₁ b₂ : ℕ) : Fml ordVocab :=
  .and (belowN a₁ a₂ b₁ b₂) (.or (belowP b₁ b₂ a₁ a₂) (lexN a₁ a₂ b₁ b₂))

/-- The structure itself, as a one-dimensional template. -/
def hostT : Tmpl ordVocab := subT (fun _ => .tt) (fun _ => .ff)

/-- Pairs ordered by `ml`, as a two-dimensional template. -/
def maxlexT : Tmpl ordVocab where
  k := 2
  dP _ := .tt
  dN _ := .ff
  eP as := .and (.eq true (as.getD 0 0) (as.getD 2 0)) (.eq true (as.getD 1 0) (as.getD 3 0))
  eN as := .or (.eq false (as.getD 0 0) (as.getD 2 0)) (.eq false (as.getD 1 0) (as.getD 3 0))
  lP as := mlP (as.getD 0 0) (as.getD 1 0) (as.getD 2 0) (as.getD 3 0)
  lN as := mlN (as.getD 0 0) (as.getD 1 0) (as.getD 2 0) (as.getD 3 0)

theorem hostT_wf : hostT.WFT := subT_wf fun _ _ => ⟨trivial, trivial⟩

theorem maxlexT_wf : maxlexT.WFT := fun _ _ =>
  ⟨fun _ => ⟨trivial, trivial⟩, fun _ => by
    simp only [maxlexT, mlP, mlN, belowP, belowN, lexP, lexN, ltA, nltA, Fml.WF, and_self]⟩

section Sem

variable {A : Type u} {r : A → A → Prop} (ρ : ℕ → List A → Prop) (s : ℕ → A)

theorem sat_ltA (x y : ℕ) : (ltA x y).Sat (ordInterp r) ρ s ↔ r (s x) (s y) := by
  simp [ltA, Fml.Sat, ordInterp]

theorem sat_nltA (x y : ℕ) : (nltA x y).Sat (ordInterp r) ρ s ↔ ¬ r (s x) (s y) := by
  simp [nltA, Fml.Sat, ordInterp]

theorem sat_belowP (a₁ a₂ b₁ b₂ : ℕ) :
    (belowP a₁ a₂ b₁ b₂).Sat (ordInterp r) ρ s ↔ Below r (s a₁, s a₂) (s b₁, s b₂) := by
  simp only [belowP, Fml.Sat, sat_ltA, Below]

theorem sat_belowN (a₁ a₂ b₁ b₂ : ℕ) :
    (belowN a₁ a₂ b₁ b₂).Sat (ordInterp r) ρ s ↔ ¬ Below r (s a₁, s a₂) (s b₁, s b₂) := by
  simp only [belowN, Fml.Sat, sat_nltA, Below]
  tauto

theorem sat_lexP (a₁ a₂ b₁ b₂ : ℕ) :
    (lexP a₁ a₂ b₁ b₂).Sat (ordInterp r) ρ s ↔ Lx r (s a₁, s a₂) (s b₁, s b₂) := by
  simp only [lexP, Fml.Sat, sat_ltA, Lx, iff_true]

theorem sat_lexN (a₁ a₂ b₁ b₂ : ℕ) :
    (lexN a₁ a₂ b₁ b₂).Sat (ordInterp r) ρ s ↔ ¬ Lx r (s a₁, s a₂) (s b₁, s b₂) := by
  simp only [lexN, Fml.Sat, sat_nltA, Lx, Bool.false_eq_true, iff_false]
  tauto

theorem sat_mlP [IsWellOrder A r] (a₁ a₂ b₁ b₂ : ℕ) :
    (mlP a₁ a₂ b₁ b₂).Sat (ordInterp r) ρ s ↔ ml r (s a₁, s a₂) (s b₁, s b₂) := by
  rw [ml_iff]
  simp only [mlP, Fml.Sat, sat_belowP, sat_belowN, sat_lexP]

theorem sat_mlN [IsWellOrder A r] (a₁ a₂ b₁ b₂ : ℕ) :
    (mlN a₁ a₂ b₁ b₂).Sat (ordInterp r) ρ s ↔ ¬ ml r (s a₁, s a₂) (s b₁, s b₂) := by
  rw [ml_iff]
  simp only [mlN, Fml.Sat, sat_belowP, sat_belowN, sat_lexN]
  tauto

/-- The projection `[a, b] ↦ (a, b)`. -/
def pairπ (d : A) (t : List A) : A × A := (t.getD 0 d, t.getD 1 d)

variable (r)

theorem hostValid (d : A) (off : ℕ) (s₀ : ℕ → A) :
    Tmpl.Valid (ordInterp r) r hostT off s₀ (fun t => t.length = 1) (fun t => t.headD d) where
  pos := Nat.one_pos
  surj b := ⟨[b], rfl, rfl, rfl⟩
  dP as ρ s hl _ := by simp [hostT, subT, Fml.Sat, hl]
  dN as ρ s hl _ := by simp [hostT, subT, Fml.Sat, hl]
  eP as bs ρ s ha hb _ _ _ := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    simp [hostT, subT, Fml.Sat]
  eN as bs ρ s ha hb _ _ _ := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    simp [hostT, subT, Fml.Sat]
  lP as bs ρ s ha hb _ _ _ := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    simp [hostT, subT, Fml.Sat, ordInterp]
  lN as bs ρ s ha hb _ _ _ := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hb
    simp [hostT, subT, Fml.Sat, ordInterp]

theorem maxlexValid [IsWellOrder A r] (d : A) (off : ℕ) (s₀ : ℕ → A) :
    Tmpl.Valid (ordInterp r) (ml r) maxlexT off s₀ (fun t => t.length = 2) (pairπ d) where
  pos := two_pos
  surj b := ⟨[b.1, b.2], rfl, rfl, rfl⟩
  dP as ρ s hl _ := by simp [maxlexT, Fml.Sat, hl]
  dN as ρ s hl _ := by simp [maxlexT, Fml.Sat, hl]
  eP as bs ρ s ha hb _ _ _ := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ha
    obtain ⟨c, e, rfl⟩ := List.length_eq_two.1 hb
    simp [maxlexT, Fml.Sat, pairπ]
  eN as bs ρ s ha hb _ _ _ := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ha
    obtain ⟨c, e, rfl⟩ := List.length_eq_two.1 hb
    simp [maxlexT, Fml.Sat, pairπ]
    tauto
  lP as bs ρ s ha hb _ _ _ := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ha
    obtain ⟨c, e, rfl⟩ := List.length_eq_two.1 hb
    exact sat_mlP ρ s a b c e
  lN as bs ρ s ha hb _ _ _ := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ha
    obtain ⟨c, e, rfl⟩ := List.length_eq_two.1 hb
    exact sat_mlN ρ s a b c e

end Sem

/-! ### The class `C` -/

/-- **`C`** (Lemma `ord:coding`): limits `ξ` such that the pairs from a well-order of type `ξ`,
ordered by `ml`, have type at most `ξ`. -/
def Codes (ξ : Ordinal.{0}) : Prop :=
  Order.IsSuccLimit ξ ∧
    ∀ (B : Type) (r : B → B → Prop) [IsWellOrder B r], type r = ξ → type (ml r) ≤ ξ

theorem omega_le_of_codes {ξ : Ordinal.{0}} (h : Codes ξ) : ω ≤ ξ := omega0_le_of_isSuccLimit h.1

/-- **`C` contains the closed ordinals above `ω`.** -/
theorem codes_of_closed {δ : Ordinal.{0}} (hω : ω < δ)
    (hcl : ∀ a < δ, ∀ b < δ, a + b < δ ∧ a * b < δ) : Codes δ := by
  have hlim : Order.IsSuccLimit δ := by
    refine isSuccLimit_iff.2 ⟨(omega0_pos.trans hω).ne', Order.isSuccPrelimit_iff_succ_lt.2 fun a ha => ?_⟩
    rw [Order.succ_eq_add_one]
    exact (hcl a ha 1 (one_lt_omega0.trans hω)).1
  refine ⟨hlim, fun B r _ hr => type_le_of_typein_lt (ml r) fun p => ?_⟩
  set M := rmax r p.1 p.2 with hMdef
  have hM : Order.succ (typein r M) < type r := by
    rw [hr]
    exact hlim.succ_lt (hr ▸ typein_lt_type r M)
  obtain ⟨M', hM'⟩ := typein_surj r hM
  have hMM' : r M M' := (typein_lt_typein r).1 (by rw [hM']; exact Order.lt_succ _)
  have key : ∀ q : {q // ml r q p}, r (rmax r q.1.1 q.1.2) M' := by
    rintro ⟨q, hq⟩
    show r (rmax r q.1 q.2) M'
    rw [ml_def, Prod.lex_def] at hq
    rcases hq with hq | ⟨hq, _⟩
    · exact trans_of r hq hMM'
    · have hq' : rmax r q.1 q.2 = M := hq
      rw [hq']
      exact hMM'
  let S : B → Prop := fun z => r z M'
  let g : {q // ml r q p} → {z // S z} × ({z // S z} × {z // S z}) := fun q =>
    (⟨rmax r q.1.1 q.1.2, key q⟩, ⟨q.1.1, (rmax_lt_iff.1 (key q)).1⟩,
      ⟨q.1.2, (rmax_lt_iff.1 (key q)).2⟩)
  have hg : ∀ a b, Subrel (ml r) (fun q => ml r q p) a b →
      Prod.Lex (Subrel r S) (Prod.Lex (Subrel r S) (Subrel r S)) (g a) (g b) := by
    intro a b h
    have h' : Prod.Lex r (Prod.Lex r r) (rmax r a.1.1 a.1.2, a.1) (rmax r b.1.1 b.1.2, b.1) := h
    simp only [Prod.lex_def] at h' ⊢
    simpa [g, Subrel, Order.Preimage, Subtype.ext_iff] using h'
  have hle := (RelEmbedding.ofMonotone g hg).ordinal_type_le
  rw [type_subrel, type_prod_lex, type_prod_lex] at hle
  have hc : type (Subrel r S) < δ := by
    rw [type_subrel, ← hr]
    exact typein_lt_type r M'
  exact hle.trans_lt (hcl _ (hcl _ hc _ hc).2 _ hc).2

/-! ### Part (a): `¬ C` is SCL-definable -/

/-- `∃x ∀y ¬ x < y`: a greatest element. -/
def maxF : Fml ordVocab := .ex 0 (.all 1 (.lit false () ![0, 1]))

/-- A greatest element, or `type < type ml`. -/
def notCodesF : Fml ordVocab := .or maxF (ltF hostT maxlexT 0)

theorem wf_notCodesF : notCodesF.WF (fun _ => none) :=
  ⟨trivial, wf_ltF 0 hostT_wf maxlexT_wf _⟩

theorem sat_maxF {A : Type u} (r : A → A → Prop) (ρ : ℕ → List A → Prop) (s : ℕ → A) :
    maxF.Sat (ordInterp r) ρ s ↔ ∃ x, ∀ y, ¬ r x y := by
  simp [maxF, Fml.Sat, ordInterp]

theorem sat_notCodesF {A : Type} [Nonempty A] (r : A → A → Prop) [IsWellOrder A r]
    (ρ : ℕ → List A → Prop) (s : ℕ → A) : notCodesF.Sat (ordInterp r) ρ s ↔ ¬ Codes (type r) := by
  obtain ⟨d⟩ := ‹Nonempty A›
  have hlt := sat_ltF (ordInterp r) (hostValid r d 0 s) (maxlexValid r d 0 s) ρ
    (s := s) (fun p hp => absurd hp (Nat.not_lt_zero p))
  show maxF.Sat _ ρ s ∨ (ltF hostT maxlexT 0).Sat _ ρ s ↔ _
  rw [sat_maxF, hlt]
  constructor
  · rintro (⟨x, hx⟩ | h) hC
    · obtain ⟨y, hy⟩ := typein_surj r (hC.1.succ_lt (typein_lt_type r x))
      exact hx y ((typein_lt_typein r).1 (by rw [hy]; exact Order.lt_succ _))
    · exact absurd (hC.2 A r rfl) (not_le.2 h)
  · intro hC
    by_cases hl : Order.IsSuccLimit (type r)
    · right
      by_contra hle
      rw [not_lt] at hle
      refine hC ⟨hl, fun B r' _ hr' => ?_⟩
      obtain ⟨e⟩ := type_eq.1 hr'
      rw [type_ml_congr e]
      exact hle
    · left
      rcases zero_or_succ_or_isSuccLimit (type r) with h0 | ⟨a, ha⟩ | hl'
      · exact absurd h0 (type_ne_zero_of_nonempty r)
      · obtain ⟨x, hx⟩ := typein_surj r (show a < type r from ha ▸ Order.lt_succ a)
        refine ⟨x, fun y hy => ?_⟩
        have h1 := typein_lt_type r y
        rw [← ha, Order.lt_succ_iff, ← hx] at h1
        exact (typein_le_typein r).1 h1 hy
      · exact absurd hl' hl

/-! ### Pairing -/

section Pair

variable {A : Type} {r : A → A → Prop} [IsWellOrder A r]

variable (r) in
open Classical in
/-- **The pairing function**: the element of rank one more than the `ml`-rank of `(x, y)`. -/
noncomputable def pr (x y : A) : A :=
  if h : Order.succ (typein (ml r) (x, y)) < type r then (typein_surj r h).choose else x

theorem succ_typein_ml_lt (hC : Codes (type r)) (x y : A) :
    Order.succ (typein (ml r) (x, y)) < type r :=
  hC.1.succ_lt ((typein_lt_type (ml r) (x, y)).trans_le (hC.2 A r rfl))

theorem typein_pr (hC : Codes (type r)) (x y : A) :
    typein r (pr r x y) = Order.succ (typein (ml r) (x, y)) := by
  rw [pr, dite_eq_left (succ_typein_ml_lt hC x y)]
  exact (typein_surj r (succ_typein_ml_lt hC x y)).choose_spec

theorem pr_inj (hC : Codes (type r)) {x y x' y' : A} (h : pr r x y = pr r x' y') :
    x = x' ∧ y = y' := by
  have h1 := congrArg (typein r) h
  rw [typein_pr hC, typein_pr hC] at h1
  exact Prod.mk.inj ((typein_injective (ml r)) (Order.succ_injective h1))

/-- No code is the least element. -/
theorem pr_ne_least (hC : Codes (type r)) (x y : A) {b : A} (hb : ∀ w, ¬ r w b) :
    pr r x y ≠ b := by
  intro h
  have h0 : 0 < typein r b := by
    rw [← h, typein_pr hC]
    exact zero_le.trans_lt (Order.lt_succ _)
  obtain ⟨w, hw⟩ := typein_surj r (h0.trans (typein_lt_type r b))
  exact hb w ((typein_lt_typein r).1 (by rw [hw]; exact h0))

/-- `b` is the successor of `a`. -/
theorem succ_iff_typein {a b : A} :
    (r a b ∧ ∀ w, ¬ r a w ∨ ¬ r w b) ↔ typein r b = Order.succ (typein r a) := by
  constructor
  · rintro ⟨hab, hno⟩
    refine le_antisymm ?_ (Order.succ_le_of_lt ((typein_lt_typein r).2 hab))
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨w, hw⟩ := typein_surj r (hlt.trans (typein_lt_type r b))
    rcases hno w with h | h
    · exact h ((typein_lt_typein r).1 (by rw [hw]; exact Order.lt_succ _))
    · exact h ((typein_lt_typein r).1 (by rw [hw]; exact hlt))
  · intro h
    refine ⟨(typein_lt_typein r).1 (by rw [h]; exact Order.lt_succ _), fun w => ?_⟩
    by_contra hw
    obtain ⟨hw1, hw2⟩ := not_or.1 hw
    have h1 := (typein_lt_typein r).2 (not_not.1 hw1)
    have h2 := (typein_lt_typein r).2 (not_not.1 hw2)
    rw [h, Order.lt_succ_iff] at h2
    exact (not_le.2 h1) h2

end Pair

/-! ### The graph of the pairing function -/

/-- `u < z` and nothing lies strictly between. -/
def succF (u z w : ℕ) : Fml ordVocab :=
  .and (.lit true () ![u, z]) (.all w (.or (.lit false () ![u, w]) (.lit false () ![w, z])))

/-- `z = pr x y`: `z` is the successor of the element `u` whose rank is the `ml`-rank of
`(x, y)`. The variables `x, y, z` lie below `off`. -/
def PrF (z x y off : ℕ) : Fml ordVocab :=
  .ex off (.and (isoF hostT maxlexT (off + 1) ([off] ++ [x, y])) (succF off z (off + 1)))

theorem wf_PrF (z x y off : ℕ) (Γ : ℕ → Option ℕ) : (PrF z x y off).WF Γ :=
  ⟨wf_isoF (off + 1) hostT_wf maxlexT_wf Γ rfl, trivial, trivial, trivial⟩

theorem sat_succF {A : Type u} (r : A → A → Prop) (ρ : ℕ → List A → Prop) (s : ℕ → A)
    {u z w : ℕ} (hu : u ≠ w) (hz : z ≠ w) :
    (succF u z w).Sat (ordInterp r) ρ s ↔ r (s u) (s z) ∧ ∀ b, ¬ r (s u) b ∨ ¬ r b (s z) := by
  simp [succF, Fml.Sat, ordInterp, Function.update_of_ne hu, Function.update_of_ne hz]

theorem sat_PrF {A : Type} {r : A → A → Prop} [IsWellOrder A r] (hC : Codes (type r))
    (ρ : ℕ → List A → Prop) (s : ℕ → A) {z x y off : ℕ} (hz : z < off) (hx : x < off)
    (hy : y < off) : (PrF z x y off).Sat (ordInterp r) ρ s ↔ s z = pr r (s x) (s y) := by
  show (∃ a, _) ↔ _
  have hiso : ∀ a, (isoF hostT maxlexT (off + 1) ([off] ++ [x, y])).Sat (ordInterp r) ρ
      (Function.update s off a) ↔ typein r a = typein (ml r) (s x, s y) := fun a => by
    rw [sat_isoF (ordInterp r) (hostValid r a (off + 1) (Function.update s off a))
      (maxlexValid r a (off + 1) (Function.update s off a)) ρ (fun _ _ => rfl) rfl rfl]
    simp [pairπ, Function.update_of_ne hx.ne, Function.update_of_ne hy.ne]
  simp only [Fml.Sat]
  simp only [hiso]
  have hsucc : ∀ a, (succF off z (off + 1)).Sat (ordInterp r) ρ (Function.update s off a) ↔
      typein r (s z) = Order.succ (typein r a) := fun a => by
    rw [sat_succF r ρ _ (by omega) (by omega), Function.update_self,
      Function.update_of_ne hz.ne]
    exact succ_iff_typein
  simp only [hsucc]
  constructor
  · rintro ⟨a, ha, hz'⟩
    rw [ha] at hz'
    exact (typein_injective r) (hz'.trans (typein_pr hC _ _).symm)
  · intro h
    obtain ⟨a, ha⟩ := typein_surj r ((Order.lt_succ _).trans (succ_typein_ml_lt hC (s x) (s y)))
    exact ⟨a, ha, by rw [h, typein_pr hC, ha]⟩

end Bounded

end Dissertation
