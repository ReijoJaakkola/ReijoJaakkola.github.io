import OpenProblems.DescUnary.Unary

/-!
# 015: the lower bound `3m − 3 ≤ C(𝔐)` of Theorem `una:thm:det`

The manuscript cites the lower bound as Theorem 8 of Jaakkola, Kuusisto and Vilander (CSL 2025).
This file proves it.

Write `size φ = q + 2ℓ − 1`, where `q` is the number of quantifiers (`qc`) and `ℓ` the number of
literals (`lc`); a formula is a binary tree whose leaves are its literals (`size_add_one`).

Compare a structure `(A, s)` with a structure `(B, t)` on a finite set `V` of variables that
contains the free variables of `φ`. The pair is a *partial isomorphism* (`PI`) when the variables
of `V` have the same types and the same equalities on both sides. For a type `π`, write `u_π`,
`u'_π` for the numbers of elements of type `π` outside the images of `V` (`fcP`), and `j_π` for the
number of distinct elements of type `π` in the image of `V` (`pcP`); `j_π` is the same on both
sides. Call `π` *differing* when `u_π ≠ u'_π`. If `φ` holds in `(A, s)` and fails in `(B, t)`, then

* `q(φ) ≥ 1 + min(u_π, u'_π)` for some differing `π` (`claimQ`);
* `ℓ(φ) ≥ min(u_π, u'_π) + j_π` for some differing `π` (`claimL`).

Both are proved by induction on `φ`. At `∃y ψ` the witness `a` for `y` is matched by an element of
`B`: by the corresponding element when `a` is in the image of `V`, and by an unused element of the
same type otherwise. Both choices keep the bounds. The remaining case is an unused `a` of a type
`π` with no unused element of type `π` in `B`. Then `min(u_π, u'_π) = 0`. Either `ψ` already holds
in `A` with `y` at one of the `j_π` used elements of type `π`, and the induction hypothesis
applies to that partial isomorphism, or `ψ` separates `y ↦ a` from every `y ↦ e` with `e` a used
element of type `π`, within the single structure `A`. Then `ψ` has at least `j_π` literals
(`lemmaZ`): the swap of `a` and `e` is an automorphism, so some literal of `ψ` must compare a free
variable naming `e` with `y` or with a bound variable (`touch`, `holds_agree`), and such a literal
names at most one used element. Universal quantifiers are symmetric.

For a sentence defining `𝔐` among the structures on `Fin n`, compare `𝔐` with the structure
`𝔑` in which one element of the second most frequent type `σ` gets the most frequent type `π`.
Then `V = ∅`, the differing types are `π` and `σ`, and `min(u, u') ≥ m − 1` for both. So
`size φ = q + 2ℓ − 1 ≥ m + 2(m − 1) − 1 = 3m − 3` (`lower_bound`).
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

variable {τ : Vocab} {k : ℕ}

/-! ## Quantifiers and literals -/

/-- The number of quantifiers. -/
def qc : Fml τ → ℕ
  | .rel _ _ => 0
  | .nrel _ _ => 0
  | .eq _ _ => 0
  | .neq _ _ => 0
  | .and φ ψ => qc φ + qc ψ
  | .or φ ψ => qc φ + qc ψ
  | .ex _ φ => qc φ + 1
  | .all _ φ => qc φ + 1

/-- The number of literals. -/
def lc : Fml τ → ℕ
  | .rel _ _ => 1
  | .nrel _ _ => 1
  | .eq _ _ => 1
  | .neq _ _ => 1
  | .and φ ψ => lc φ + lc ψ
  | .or φ ψ => lc φ + lc ψ
  | .ex _ φ => lc φ
  | .all _ φ => lc φ

/-- `size φ = q + 2ℓ − 1`: a formula has one fewer binary connective than literals. -/
theorem size_add_one (φ : Fml τ) : φ.size + 1 = qc φ + 2 * lc φ := by
  induction φ with
  | rel => rfl
  | nrel => rfl
  | eq => rfl
  | neq => rfl
  | and φ ψ ihφ ihψ => simp only [Fml.size, qc, lc]; omega
  | or φ ψ ihφ ihψ => simp only [Fml.size, qc, lc]; omega
  | ex x φ ih => simp only [Fml.size, qc, lc]; omega
  | all x φ ih => simp only [Fml.size, qc, lc]; omega

/-! ## Counting used and unused elements -/

section Counts

variable {A : Type*} [Fintype A] [DecidableEq A] (I : (uvoc k).Interp A)

/-- The number of elements of type `π` outside `P`. -/
noncomputable def fcP (P : Finset A) (π : UType k) : ℕ :=
  (Finset.univ.filter fun a => typeOf I a = π ∧ a ∉ P).card

/-- The number of elements of type `π` in `P`. -/
noncomputable def pcP (P : Finset A) (π : UType k) : ℕ :=
  (P.filter fun a => typeOf I a = π).card

theorem fcP_empty (π : UType k) : fcP I ∅ π = mult I π := by
  unfold fcP mult
  congr 1
  apply Finset.filter_congr
  simp

theorem fcP_insert {P : Finset A} {a : A} (ha : a ∉ P) (π : UType k) :
    fcP I (insert a P) π + (if typeOf I a = π then 1 else 0) = fcP I P π := by
  unfold fcP
  have hsplit : (Finset.univ.filter fun c => typeOf I c = π ∧ c ∉ P) =
      if typeOf I a = π then insert a (Finset.univ.filter fun c => typeOf I c = π ∧ c ∉ insert a P)
      else (Finset.univ.filter fun c => typeOf I c = π ∧ c ∉ insert a P) := by
    split_ifs with h
    · ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hc, hcP⟩
        by_cases hca : c = a
        · exact Or.inl hca
        · exact Or.inr ⟨hc, hca, hcP⟩
      · rintro (rfl | ⟨hc, -, hcP⟩)
        · exact ⟨h, ha⟩
        · exact ⟨hc, hcP⟩
    · ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hc, hcP⟩
        refine ⟨hc, fun hca => h (hca ▸ hc), hcP⟩
      · rintro ⟨hc, -, hcP⟩
        exact ⟨hc, hcP⟩
  rw [hsplit]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem pcP_insert {P : Finset A} {a : A} (ha : a ∉ P) (π : UType k) :
    pcP I (insert a P) π = pcP I P π + (if typeOf I a = π then 1 else 0) := by
  unfold pcP
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => ha (Finset.mem_filter.mp h').1)]
  · simp

theorem fcP_pos_of_mem {P : Finset A} {a : A} (ha : a ∉ P) : 1 ≤ fcP I P (typeOf I a) := by
  unfold fcP
  exact Finset.card_pos.mpr ⟨a, by simp [ha]⟩

theorem exists_of_fcP_pos {P : Finset A} {π : UType k} (h : 1 ≤ fcP I P π) :
    ∃ b, b ∉ P ∧ typeOf I b = π := by
  unfold fcP at h
  obtain ⟨b, hb⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact ⟨b, hb.2, hb.1⟩

end Counts

/-! ## Partial isomorphisms -/

section PartialIso

variable {A B : Type*} (I : (uvoc k).Interp A) (J : (uvoc k).Interp B)

/-- `(A, s)` and `(B, t)` agree on the types of the variables of `V` and on their equalities. -/
def PI (V : Finset ℕ) (s : ℕ → A) (t : ℕ → B) : Prop :=
  (∀ x ∈ V, typeOf J (t x) = typeOf I (s x)) ∧ ∀ x ∈ V, ∀ y ∈ V, (s x = s y ↔ t x = t y)

variable {I J}

theorem PI.symm {V : Finset ℕ} {s : ℕ → A} {t : ℕ → B} (h : PI I J V s t) : PI J I V t s :=
  ⟨fun x hx => (h.1 x hx).symm, fun x hx y hy => (h.2 x hx y hy).symm⟩

theorem PI.mono {V W : Finset ℕ} {s : ℕ → A} {t : ℕ → B} (h : PI I J V s t) (hWV : W ⊆ V) :
    PI I J W s t :=
  ⟨fun x hx => h.1 x (hWV hx), fun x hx y hy => h.2 x (hWV hx) y (hWV hy)⟩

theorem image_update_insert {C : Type*} [DecidableEq C] {W : Finset ℕ} {y : ℕ} (hy : y ∉ W)
    (s : ℕ → C) (a : C) : (insert y W).image (Function.update s y a) = insert a (W.image s) := by
  rw [Finset.image_insert, Function.update_self]
  congr 1
  apply Finset.image_congr
  intro x hx
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  simp [Function.update_of_ne hxy]

/-- If two maps induce the same equalities on `V`, their images have the same size. -/
theorem card_image_eq_of_pattern [DecidableEq A] [DecidableEq B] {s : ℕ → A} {t : ℕ → B} :
    ∀ V : Finset ℕ, (∀ x ∈ V, ∀ y ∈ V, (s x = s y ↔ t x = t y)) →
      (V.image s).card = (V.image t).card := by
  intro V
  induction V using Finset.induction_on with
  | empty => intro _; simp
  | insert x V hx ih =>
    intro h
    rw [Finset.image_insert, Finset.image_insert]
    have h' : ∀ x ∈ V, ∀ y ∈ V, (s x = s y ↔ t x = t y) := fun a ha b hb =>
      h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have hiff : s x ∈ V.image s ↔ t x ∈ V.image t := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact ⟨y, hy, (h y (Finset.mem_insert_of_mem hy) x (Finset.mem_insert_self x V)).mp hyx⟩
      · rintro ⟨y, hy, hyx⟩
        exact ⟨y, hy, (h y (Finset.mem_insert_of_mem hy) x (Finset.mem_insert_self x V)).mpr hyx⟩
    by_cases hs : s x ∈ V.image s
    · rw [Finset.insert_eq_of_mem hs, Finset.insert_eq_of_mem (hiff.mp hs)]
      exact ih h'
    · rw [Finset.card_insert_of_notMem hs, Finset.card_insert_of_notMem (fun h => hs (hiff.mpr h)),
        ih h']

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The number of used elements of a type is the same on both sides of a partial isomorphism. -/
theorem pcP_eq {V : Finset ℕ} {s : ℕ → A} {t : ℕ → B} (h : PI I J V s t) (π : UType k) :
    pcP I (V.image s) π = pcP J (V.image t) π := by
  unfold pcP
  rw [Finset.filter_image, Finset.filter_image]
  have hf : (V.filter fun x => typeOf I (s x) = π) = V.filter fun x => typeOf J (t x) = π :=
    Finset.filter_congr fun x hx => by rw [h.1 x hx]
  rw [hf]
  apply card_image_eq_of_pattern
  intro x hx y hy
  exact h.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1

/-- **Forgetting a variable.** Removing `y` from `V` keeps the differing types, does not decrease
`min(u_π, u'_π)` and keeps `min(u_π, u'_π) + j_π`. -/
theorem erase_counts {V : Finset ℕ} {s : ℕ → A} {t : ℕ → B} (h : PI I J V s t) (y : ℕ)
    (π : UType k) :
    (fcP I ((V.erase y).image s) π ≠ fcP J ((V.erase y).image t) π ↔
        fcP I (V.image s) π ≠ fcP J (V.image t) π) ∧
      min (fcP I ((V.erase y).image s) π) (fcP J ((V.erase y).image t) π) +
          pcP I ((V.erase y).image s) π =
        min (fcP I (V.image s) π) (fcP J (V.image t) π) + pcP I (V.image s) π ∧
      min (fcP I (V.image s) π) (fcP J (V.image t) π) ≤
        min (fcP I ((V.erase y).image s) π) (fcP J ((V.erase y).image t) π) := by
  by_cases hyV : y ∈ V
  · have hV : V = insert y (V.erase y) := (Finset.insert_erase hyV).symm
    set W := V.erase y with hW
    have hyW : y ∉ W := Finset.notMem_erase y V
    have hVs : V.image s = insert (s y) (W.image s) := by rw [hV, Finset.image_insert]
    have hVt : V.image t = insert (t y) (W.image t) := by rw [hV, Finset.image_insert]
    have hiff : s y ∈ W.image s ↔ t y ∈ W.image t := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, (h.2 x (Finset.mem_of_mem_erase hx) y hyV).mp hxy⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, (h.2 x (Finset.mem_of_mem_erase hx) y hyV).mpr hxy⟩
    by_cases hs : s y ∈ W.image s
    · rw [hVs, hVt, Finset.insert_eq_of_mem hs, Finset.insert_eq_of_mem (hiff.mp hs)]
      exact ⟨Iff.rfl, rfl, le_rfl⟩
    · have ht : t y ∉ W.image t := fun h' => hs (hiff.mpr h')
      have h1 := fcP_insert I hs π
      have h2 := fcP_insert J ht π
      have h3 := pcP_insert I hs π
      have hty : typeOf J (t y) = typeOf I (s y) := h.1 y hyV
      rw [hty] at h2
      rw [hVs, hVt]
      by_cases hc : typeOf I (s y) = π
      · rw [ite_eq_left hc] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · rw [ite_eq_right hc] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩ <;> omega
  · rw [Finset.erase_eq_of_notMem hyV]
    exact ⟨Iff.rfl, rfl, le_rfl⟩

end PartialIso

/-! ## Lemma Z: separating an unused element from used elements of its type -/

/-- The variables of a literal `x = y` or `x ≠ y` that occur free and belong to `W`, unless both
do. -/
def touchEq (W bnd : Finset ℕ) (x y : ℕ) : Finset ℕ :=
  if (x ∉ bnd ∧ x ∈ W) ∧ (y ∉ bnd ∧ y ∈ W) then ∅
  else (if x ∉ bnd ∧ x ∈ W then {x} else ∅) ∪ (if y ∉ bnd ∧ y ∈ W then {y} else ∅)

/-- The variables of `W` with a free occurrence in an equality literal of `φ` whose other variable
is not a free variable of `W`. The set `bnd` holds the variables bound above the position. -/
def touch (W : Finset ℕ) : Fml τ → Finset ℕ → Finset ℕ
  | .rel _ _, _ => ∅
  | .nrel _ _, _ => ∅
  | .eq x y, bnd => touchEq W bnd x y
  | .neq x y, bnd => touchEq W bnd x y
  | .and φ ψ, bnd => touch W φ bnd ∪ touch W ψ bnd
  | .or φ ψ, bnd => touch W φ bnd ∪ touch W ψ bnd
  | .ex x φ, bnd => touch W φ (insert x bnd)
  | .all x φ, bnd => touch W φ (insert x bnd)

theorem card_touchEq_le (W bnd : Finset ℕ) (x y : ℕ) : (touchEq W bnd x y).card ≤ 1 := by
  unfold touchEq
  split_ifs <;> simp_all

/-- Each literal touches at most one variable. -/
theorem card_touch_le (W : Finset ℕ) (φ : Fml τ) : ∀ bnd, (touch W φ bnd).card ≤ lc φ := by
  induction φ with
  | rel => intro; simp [touch]
  | nrel => intro; simp [touch]
  | eq x y => intro bnd; exact card_touchEq_le W bnd x y
  | neq x y => intro bnd; exact card_touchEq_le W bnd x y
  | and φ ψ ihφ ihψ =>
    intro bnd
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ihφ bnd) (ihψ bnd))
  | or φ ψ ihφ ihψ =>
    intro bnd
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ihφ bnd) (ihψ bnd))
  | ex x φ ih => intro bnd; exact ih _
  | all x φ ih => intro bnd; exact ih _

section Agree

variable {A : Type*} (I : (uvoc k).Interp A)

/-- Equality literals agree when the touched variables avoid `X`. -/
theorem eqLit_agree {W X bnd : Finset ℕ} (hXW : X ⊆ W) {s1 s2 r1 r2 : ℕ → A}
    (hagree : ∀ v, v ∉ X → s1 v = s2 v)
    (hpat : ∀ x ∈ W, ∀ x' ∈ W, (s1 x = s1 x' ↔ s2 x = s2 x'))
    (h1 : ∀ v, v ∉ bnd → r1 v = s1 v) (h2 : ∀ v, v ∉ bnd → r2 v = s2 v)
    (hb : ∀ v ∈ bnd, r1 v = r2 v) {x y : ℕ} (hX : ∀ z ∈ X, z ∉ touchEq W bnd x y) :
    (r1 x = r1 y ↔ r2 x = r2 y) := by
  by_cases hboth : (x ∉ bnd ∧ x ∈ W) ∧ (y ∉ bnd ∧ y ∈ W)
  · rw [h1 x hboth.1.1, h1 y hboth.2.1, h2 x hboth.1.1, h2 y hboth.2.1]
    exact hpat x hboth.1.2 y hboth.2.2
  · -- each of the two variables has the same value on both sides
    have hsame : ∀ z, (z = x ∨ z = y) → r1 z = r2 z := by
      intro z hz
      by_cases hzb : z ∈ bnd
      · exact hb z hzb
      · rw [h1 z hzb, h2 z hzb]
        apply hagree
        intro hzX
        apply hX z hzX
        unfold touchEq
        rw [ite_eq_right hboth]
        have hzW : z ∈ W := hXW hzX
        rcases hz with rfl | rfl
        · simp [hzb, hzW]
        · simp [hzb, hzW]
    rw [hsame x (Or.inl rfl), hsame y (Or.inr rfl)]

/-- **Agreement.** Let `s₁` and `s₂` differ only on `X ⊆ W`, give every variable the same type, and
induce the same equalities on `W`. If no variable of `X` is touched in `ψ`, then `ψ` has the same
truth value under `s₁` and `s₂`. -/
theorem holds_agree {W X : Finset ℕ} (hXW : X ⊆ W) {s1 s2 : ℕ → A}
    (hagree : ∀ v, v ∉ X → s1 v = s2 v)
    (htype : ∀ v, typeOf I (s1 v) = typeOf I (s2 v))
    (hpat : ∀ x ∈ W, ∀ x' ∈ W, (s1 x = s1 x' ↔ s2 x = s2 x')) (ψ : Fml (uvoc k)) :
    ∀ (bnd : Finset ℕ) (r1 r2 : ℕ → A), (∀ v, v ∉ bnd → r1 v = s1 v) →
      (∀ v, v ∉ bnd → r2 v = s2 v) → (∀ v ∈ bnd, r1 v = r2 v) →
      (∀ x ∈ X, x ∉ touch W ψ bnd) → (ψ.Holds I r1 ↔ ψ.Holds I r2) := by
  induction ψ with
  | rel R xs =>
    intro bnd r1 r2 h1 h2 hb _
    simp only [Fml.Holds]
    rw [eq_tup (r1 ∘ xs), eq_tup (r2 ∘ xs), Function.comp_apply, Function.comp_apply]
    by_cases hv : xs 0 ∈ bnd
    · rw [hb _ hv]
    · rw [h1 _ hv, h2 _ hv, ← typeOf_eq_true I (s1 (xs 0)) R,
        ← typeOf_eq_true I (s2 (xs 0)) R, htype]
  | nrel R xs =>
    intro bnd r1 r2 h1 h2 hb _
    simp only [Fml.Holds]
    rw [eq_tup (r1 ∘ xs), eq_tup (r2 ∘ xs), Function.comp_apply, Function.comp_apply]
    by_cases hv : xs 0 ∈ bnd
    · rw [hb _ hv]
    · rw [h1 _ hv, h2 _ hv, ← typeOf_eq_true I (s1 (xs 0)) R,
        ← typeOf_eq_true I (s2 (xs 0)) R, htype]
  | eq x y =>
    intro bnd r1 r2 h1 h2 hb hX
    exact eqLit_agree hXW hagree hpat h1 h2 hb hX
  | neq x y =>
    intro bnd r1 r2 h1 h2 hb hX
    exact not_congr (eqLit_agree hXW hagree hpat h1 h2 hb hX)
  | and φ ψ ihφ ihψ =>
    intro bnd r1 r2 h1 h2 hb hX
    simp only [Fml.Holds]
    rw [ihφ bnd r1 r2 h1 h2 hb fun x hx h => hX x hx (Finset.mem_union_left _ h),
      ihψ bnd r1 r2 h1 h2 hb fun x hx h => hX x hx (Finset.mem_union_right _ h)]
  | or φ ψ ihφ ihψ =>
    intro bnd r1 r2 h1 h2 hb hX
    simp only [Fml.Holds]
    rw [ihφ bnd r1 r2 h1 h2 hb fun x hx h => hX x hx (Finset.mem_union_left _ h),
      ihψ bnd r1 r2 h1 h2 hb fun x hx h => hX x hx (Finset.mem_union_right _ h)]
  | ex z φ ih =>
    intro bnd r1 r2 h1 h2 hb hX
    simp only [Fml.Holds]
    refine exists_congr fun c => ih (insert z bnd) _ _ ?_ ?_ ?_ hX
    · intro v hv
      rw [Finset.mem_insert, not_or] at hv
      rw [Function.update_of_ne hv.1]; exact h1 v hv.2
    · intro v hv
      rw [Finset.mem_insert, not_or] at hv
      rw [Function.update_of_ne hv.1]; exact h2 v hv.2
    · intro v hv
      by_cases hvz : v = z
      · subst hvz; simp
      · rw [Function.update_of_ne hvz, Function.update_of_ne hvz]
        exact hb v ((Finset.mem_insert.mp hv).resolve_left hvz)
  | all z φ ih =>
    intro bnd r1 r2 h1 h2 hb hX
    simp only [Fml.Holds]
    refine forall_congr' fun c => ih (insert z bnd) _ _ ?_ ?_ ?_ hX
    · intro v hv
      rw [Finset.mem_insert, not_or] at hv
      rw [Function.update_of_ne hv.1]; exact h1 v hv.2
    · intro v hv
      rw [Finset.mem_insert, not_or] at hv
      rw [Function.update_of_ne hv.1]; exact h2 v hv.2
    · intro v hv
      by_cases hvz : v = z
      · subst hvz; simp
      · rw [Function.update_of_ne hvz, Function.update_of_ne hvz]
        exact hb v ((Finset.mem_insert.mp hv).resolve_left hvz)

/-- Swapping two elements of the same type is an automorphism. -/
def swapIso [DecidableEq A] {a e : A} (h : typeOf I e = typeOf I a) : Iso I I where
  toEquiv := Equiv.swap a e
  map_rel := by
    rw [map_rel_iff_typeOf]
    intro c
    by_cases hca : c = a
    · subst hca; rw [Equiv.swap_apply_left, h]
    · by_cases hce : c = e
      · subst hce; rw [Equiv.swap_apply_right, h]
      · rw [Equiv.swap_apply_of_ne_of_ne hca hce]

variable [Fintype A] [DecidableEq A]

/-- **Lemma Z.** Let `a` be an element outside the image of `W`, and suppose that `ψ` separates
`y ↦ a` from `y ↦ s x` for every `x ∈ W` with `s x` of the type of `a`. Then `ψ` has at least as
many literals as there are such elements `s x`. -/
theorem lemmaZ (ψ : Fml (uvoc k)) (s : ℕ → A) (W : Finset ℕ) (y : ℕ) (hy : y ∉ W)
    (hfree : ∀ z, ψ.Free z → z = y ∨ z ∈ W) (a : A) (ha : a ∉ W.image s)
    (hsep : ∀ x ∈ W, typeOf I (s x) = typeOf I a →
      (ψ.Holds I (Function.update s y a) ↔ ¬ ψ.Holds I (Function.update s y (s x)))) :
    pcP I (W.image s) (typeOf I a) ≤ lc ψ := by
  have hsub : (W.image s).filter (fun e => typeOf I e = typeOf I a) ⊆
      (touch W ψ ∅).image s := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_image] at he
    obtain ⟨⟨x0, hx0, rfl⟩, htx0⟩ := he
    by_contra hnot
    set X := W.filter fun x => s x = s x0 with hXdef
    have hXW : X ⊆ W := Finset.filter_subset _ _
    have hXt : ∀ x ∈ X, x ∉ touch W ψ ∅ := by
      intro x hx hxt
      apply hnot
      rw [Finset.mem_image]
      exact ⟨x, hxt, (Finset.mem_filter.mp hx).2⟩
    have hyx : ∀ x ∈ W, x ≠ y := fun x hx h => hy (h ▸ hx)
    have haW : ∀ x ∈ W, s x ≠ a := fun x hx h => ha (Finset.mem_image.mpr ⟨x, hx, h⟩)
    let s1 := Function.update s y a
    let s2 : ℕ → A := fun v => if v ∈ X then a else Function.update s y a v
    have hagree : ∀ v, v ∉ X → s1 v = s2 v := by
      intro v hv
      simp only [s1, s2, hv, ite_false]
    have htype : ∀ v, typeOf I (s1 v) = typeOf I (s2 v) := by
      intro v
      by_cases hv : v ∈ X
      · have hvW : v ∈ W := hXW hv
        simp only [s1, s2, hv, ite_true, Function.update_of_ne (hyx v hvW)]
        rw [(Finset.mem_filter.mp hv).2, htx0]
      · rw [hagree v hv]
    have hpat : ∀ x ∈ W, ∀ x' ∈ W, (s1 x = s1 x' ↔ s2 x = s2 x') := by
      intro x hx x' hx'
      simp only [s1, s2, Function.update_of_ne (hyx x hx), Function.update_of_ne (hyx x' hx')]
      by_cases h1 : x ∈ X <;> by_cases h2 : x' ∈ X <;> simp only [h1, h2, ite_true, ite_false]
      · rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]; simp
      · have h2' : s x' ≠ s x0 := fun h => h2 (Finset.mem_filter.mpr ⟨hx', h⟩)
        rw [(Finset.mem_filter.mp h1).2]
        exact ⟨fun h => absurd h.symm h2', fun h => absurd h.symm (haW x' hx')⟩
      · have h1' : s x ≠ s x0 := fun h => h1 (Finset.mem_filter.mpr ⟨hx, h⟩)
        rw [(Finset.mem_filter.mp h2).2]
        exact ⟨fun h => absurd h h1', fun h => absurd h (haW x hx)⟩
    have hag := holds_agree I hXW hagree htype hpat ψ ∅ s1 s2 (fun _ _ => rfl) (fun _ _ => rfl)
      (fun v hv => absurd hv (Finset.notMem_empty v)) hXt
    -- the swap of `a` and `s x0` carries `s2` to `y ↦ s x0`
    have hiso := holds_iso (swapIso I htx0) ψ s2
    have hcong : ψ.Holds I ((swapIso I htx0).toEquiv ∘ s2) ↔
        ψ.Holds I (Function.update s y (s x0)) := by
      apply holds_congr
      intro z hz
      simp only [swapIso, Function.comp]
      rcases hfree z hz with hzy | hzW
      · rw [hzy]
        have hyX : y ∉ X := fun h => hy (hXW h)
        simp only [s2, hyX, ite_false, Function.update_self, Equiv.swap_apply_left]
      · rw [Function.update_of_ne (hyx z hzW)]
        by_cases hzX : z ∈ X
        · simp only [s2, hzX, ite_true, Equiv.swap_apply_left]
          exact (Finset.mem_filter.mp hzX).2.symm
        · simp only [s2, hzX, ite_false, Function.update_of_ne (hyx z hzW)]
          have h1 : s z ≠ a := haW z hzW
          have h2 : s z ≠ s x0 := fun h => hzX (Finset.mem_filter.mpr ⟨hzW, h⟩)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hchain : ψ.Holds I (Function.update s y a) ↔ ψ.Holds I (Function.update s y (s x0)) :=
      hag.trans (hiso.trans hcong)
    have := hsep x0 hx0 htx0
    tauto
  calc pcP I (W.image s) (typeOf I a)
      ≤ ((touch W ψ ∅).image s).card := Finset.card_le_card hsub
    _ ≤ (touch W ψ ∅).card := Finset.card_image_le
    _ ≤ lc ψ := card_touch_le W ψ ∅

end Agree

/-! ## The two counting claims -/

section Claims

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (I : (uvoc k).Interp A) (J : (uvoc k).Interp B)

/-- Matching a used element. -/
theorem PI_insert_used {W : Finset ℕ} {s : ℕ → A} {t : ℕ → B} (h : PI I J W s t) {y : ℕ}
    (hy : y ∉ W) {x : ℕ} (hx : x ∈ W) :
    PI I J (insert y W) (Function.update s y (s x)) (Function.update t y (t x)) := by
  have hyx : ∀ z ∈ W, z ≠ y := fun z hz h' => hy (h' ▸ hz)
  constructor
  · intro z hz
    by_cases hzy : z = y
    · rw [hzy, Function.update_self, Function.update_self]; exact h.1 x hx
    · have hzW : z ∈ W := (Finset.mem_insert.mp hz).resolve_left hzy
      rw [Function.update_of_ne hzy, Function.update_of_ne hzy]; exact h.1 z hzW
  · intro z hz z' hz'
    by_cases hzy : z = y <;> by_cases hz'y : z' = y
    · rw [hzy, hz'y]; simp
    · have hz'W : z' ∈ W := (Finset.mem_insert.mp hz').resolve_left hz'y
      rw [hzy, Function.update_self, Function.update_self, Function.update_of_ne hz'y,
        Function.update_of_ne hz'y]
      exact h.2 x hx z' hz'W
    · have hzW : z ∈ W := (Finset.mem_insert.mp hz).resolve_left hzy
      rw [hz'y, Function.update_self, Function.update_self, Function.update_of_ne hzy,
        Function.update_of_ne hzy]
      exact h.2 z hzW x hx
    · have hzW : z ∈ W := (Finset.mem_insert.mp hz).resolve_left hzy
      have hz'W : z' ∈ W := (Finset.mem_insert.mp hz').resolve_left hz'y
      rw [Function.update_of_ne hzy, Function.update_of_ne hzy, Function.update_of_ne hz'y,
        Function.update_of_ne hz'y]
      exact h.2 z hzW z' hz'W

/-- Matching an unused element by an unused element of the same type. -/
theorem PI_insert_fresh {W : Finset ℕ} {s : ℕ → A} {t : ℕ → B} (h : PI I J W s t) {y : ℕ}
    (hy : y ∉ W) {a : A} {b : B} (ha : a ∉ W.image s) (hb : b ∉ W.image t)
    (hab : typeOf J b = typeOf I a) :
    PI I J (insert y W) (Function.update s y a) (Function.update t y b) := by
  have hyx : ∀ z ∈ W, z ≠ y := fun z hz h' => hy (h' ▸ hz)
  have haW : ∀ z ∈ W, s z ≠ a := fun z hz h' => ha (Finset.mem_image.mpr ⟨z, hz, h'⟩)
  have hbW : ∀ z ∈ W, t z ≠ b := fun z hz h' => hb (Finset.mem_image.mpr ⟨z, hz, h'⟩)
  constructor
  · intro z hz
    by_cases hzy : z = y
    · rw [hzy, Function.update_self, Function.update_self]; exact hab
    · have hzW : z ∈ W := (Finset.mem_insert.mp hz).resolve_left hzy
      rw [Function.update_of_ne hzy, Function.update_of_ne hzy]; exact h.1 z hzW
  · intro z hz z' hz'
    by_cases hzy : z = y <;> by_cases hz'y : z' = y
    · rw [hzy, hz'y]; simp
    · have hz'W : z' ∈ W := (Finset.mem_insert.mp hz').resolve_left hz'y
      rw [hzy, Function.update_self, Function.update_self, Function.update_of_ne hz'y,
        Function.update_of_ne hz'y]
      exact ⟨fun h' => absurd h'.symm (haW z' hz'W), fun h' => absurd h'.symm (hbW z' hz'W)⟩
    · have hzW : z ∈ W := (Finset.mem_insert.mp hz).resolve_left hzy
      rw [hz'y, Function.update_self, Function.update_self, Function.update_of_ne hzy,
        Function.update_of_ne hzy]
      exact ⟨fun h' => absurd h' (haW z hzW), fun h' => absurd h' (hbW z hzW)⟩
    · have hzW : z ∈ W := (Finset.mem_insert.mp hz).resolve_left hzy
      have hz'W : z' ∈ W := (Finset.mem_insert.mp hz').resolve_left hz'y
      rw [Function.update_of_ne hzy, Function.update_of_ne hzy, Function.update_of_ne hz'y,
        Function.update_of_ne hz'y]
      exact h.2 z hzW z' hz'W

theorem image_update_used {W : Finset ℕ} {y : ℕ} (hy : y ∉ W) {C : Type*} [DecidableEq C]
    (s : ℕ → C) {x : ℕ} (hx : x ∈ W) :
    (insert y W).image (Function.update s y (s x)) = W.image s := by
  rw [image_update_insert hy]
  exact Finset.insert_eq_of_mem (Finset.mem_image_of_mem s hx)

/-- The bounds after matching an unused element of type `π` by an unused element of type `π`. -/
theorem fresh_counts {P : Finset A} {Q : Finset B} {a : A} {b : B} (ha : a ∉ P) (hb : b ∉ Q)
    (hab : typeOf J b = typeOf I a) (σ : UType k) :
    (fcP I (insert a P) σ ≠ fcP J (insert b Q) σ ↔ fcP I P σ ≠ fcP J Q σ) ∧
      min (fcP I (insert a P) σ) (fcP J (insert b Q) σ) + pcP I (insert a P) σ =
        min (fcP I P σ) (fcP J Q σ) + pcP I P σ ∧
      min (fcP I P σ) (fcP J Q σ) ≤ min (fcP I (insert a P) σ) (fcP J (insert b Q) σ) + 1 := by
  have h1 := fcP_insert I ha σ
  have h2 := fcP_insert J hb σ
  have h3 := pcP_insert I ha σ
  rw [hab] at h2
  have hpa := fcP_pos_of_mem I ha
  have hpb := fcP_pos_of_mem J hb
  rw [hab] at hpb
  by_cases hc : typeOf I a = σ
  · subst hc
    simp only [ite_true] at h1 h2 h3
    rw [h3]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · simp only [hc, ite_false, Nat.add_zero] at h1 h2 h3
    rw [h1, h2, h3]
    exact ⟨Iff.rfl, rfl, Nat.le_succ _⟩

/-- **Claim L.** If `φ` holds in `(A, s)` and fails in `(B, t)`, which agree on `V`, then `φ` has
at least `min(u_π, u'_π) + j_π` literals for some differing type `π`. -/
theorem claimL (φ : Fml (uvoc k)) : ∀ (V : Finset ℕ) (s : ℕ → A) (t : ℕ → B) (bd : ℕ),
    (∀ z, φ.Free z → z ∈ V) → PI I J V s t → φ.Holds I s → ¬ φ.Holds J t →
    (∀ π, fcP I (V.image s) π ≠ fcP J (V.image t) π →
        bd ≤ min (fcP I (V.image s) π) (fcP J (V.image t) π) + pcP I (V.image s) π) →
    bd ≤ lc φ := by
  induction φ with
  | rel R xs =>
    intro V s t bd hfree hPI hA hB _
    exfalso; apply hB
    have hx : xs 0 ∈ V := hfree _ ⟨0, rfl⟩
    simp only [Fml.Holds] at hA ⊢
    rw [eq_tup (t ∘ xs)]; rw [eq_tup (s ∘ xs)] at hA
    change J R (tup (t (xs 0)))
    change I R (tup (s (xs 0))) at hA
    rw [← typeOf_eq_true J (t (xs 0)) R, hPI.1 _ hx, typeOf_eq_true I (s (xs 0)) R]; exact hA
  | nrel R xs =>
    intro V s t bd hfree hPI hA hB _
    exfalso; apply hB
    have hx : xs 0 ∈ V := hfree _ ⟨0, rfl⟩
    simp only [Fml.Holds] at hA ⊢
    rw [eq_tup (t ∘ xs)]; rw [eq_tup (s ∘ xs)] at hA
    change ¬ J R (tup (t (xs 0)))
    change ¬ I R (tup (s (xs 0))) at hA
    rw [← typeOf_eq_true J (t (xs 0)) R, hPI.1 _ hx, typeOf_eq_true I (s (xs 0)) R]; exact hA
  | eq x y =>
    intro V s t bd hfree hPI hA hB _
    exact absurd ((hPI.2 x (hfree x (Or.inl rfl)) y (hfree y (Or.inr rfl))).mp hA) hB
  | neq x y =>
    intro V s t bd hfree hPI hA hB _
    exact absurd (fun h => hA ((hPI.2 x (hfree x (Or.inl rfl)) y (hfree y (Or.inr rfl))).mpr h))
      hB
  | and φ ψ ihφ ihψ =>
    intro V s t bd hfree hPI hA hB hbd
    simp only [Fml.Holds, not_and_or] at hA hB
    simp only [lc]
    rcases hB with hB | hB
    · exact (ihφ V s t bd (fun z hz => hfree z (Or.inl hz)) hPI hA.1 hB hbd).trans
        (Nat.le_add_right _ _)
    · exact (ihψ V s t bd (fun z hz => hfree z (Or.inr hz)) hPI hA.2 hB hbd).trans
        (Nat.le_add_left _ _)
  | or φ ψ ihφ ihψ =>
    intro V s t bd hfree hPI hA hB hbd
    simp only [Fml.Holds, not_or] at hA hB
    simp only [lc]
    rcases hA with hA | hA
    · exact (ihφ V s t bd (fun z hz => hfree z (Or.inl hz)) hPI hA hB.1 hbd).trans
        (Nat.le_add_right _ _)
    · exact (ihψ V s t bd (fun z hz => hfree z (Or.inr hz)) hPI hA hB.2 hbd).trans
        (Nat.le_add_left _ _)
  | ex y ψ ih =>
    intro V s t bd hfree hPI hA hB hbd
    simp only [Fml.Holds, not_exists] at hA hB
    simp only [lc]
    obtain ⟨a, ha⟩ := hA
    set W := V.erase y with hW
    have hyW : y ∉ W := Finset.notMem_erase y V
    have hPIW : PI I J W s t := hPI.mono (Finset.erase_subset y V)
    have hbdW : ∀ π, fcP I (W.image s) π ≠ fcP J (W.image t) π →
        bd ≤ min (fcP I (W.image s) π) (fcP J (W.image t) π) + pcP I (W.image s) π := by
      intro π hπ
      obtain ⟨h1, h2, -⟩ := erase_counts hPI y π
      rw [h2]; exact hbd π (h1.mp hπ)
    have hfreeψ : ∀ z, ψ.Free z → z ∈ insert y W := by
      intro z hz
      by_cases hzy : z = y
      · rw [hzy]; exact Finset.mem_insert_self y W
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hfree z ⟨hzy, hz⟩⟩)
    -- a used element is matched by the corresponding one
    have used : ∀ x ∈ W, ψ.Holds I (Function.update s y (s x)) → bd ≤ lc ψ := by
      intro x hx hψ
      refine ih (insert y W) _ _ bd hfreeψ (PI_insert_used I J hPIW hyW hx) hψ (hB (t x)) ?_
      rw [image_update_used hyW s hx, image_update_used hyW t hx]
      exact hbdW
    by_cases hau : a ∈ W.image s
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hau
      exact used x hx ha
    · by_cases hfresh : 1 ≤ fcP J (W.image t) (typeOf I a)
      · obtain ⟨b, hb, hbt⟩ := exists_of_fcP_pos J hfresh
        refine ih (insert y W) _ _ bd hfreeψ (PI_insert_fresh I J hPIW hyW hau hb hbt) ha (hB b) ?_
        rw [image_update_insert hyW, image_update_insert hyW]
        intro σ hσ
        obtain ⟨h1, h2, -⟩ := fresh_counts I J hau hb hbt σ
        rw [h2]; exact hbdW σ (h1.mp hσ)
      · -- no unused element of the type of `a` in `B`
        have h0 : fcP J (W.image t) (typeOf I a) = 0 := by omega
        have hpos := fcP_pos_of_mem I hau
        have hbd' := hbdW (typeOf I a) (by omega)
        rw [h0, Nat.min_zero, Nat.zero_add] at hbd'
        by_cases hcase : ∃ x ∈ W, typeOf I (s x) = typeOf I a ∧
            ψ.Holds I (Function.update s y (s x))
        · obtain ⟨x, hx, -, hψ⟩ := hcase
          exact used x hx hψ
        · push Not at hcase
          refine hbd'.trans (lemmaZ I ψ s W y hyW ?_ a hau ?_)
          · intro z hz
            rcases Finset.mem_insert.mp (hfreeψ z hz) with h | h
            · exact Or.inl h
            · exact Or.inr h
          · intro x hx htx
            exact ⟨fun _ => hcase x hx htx, fun _ => ha⟩
  | all y ψ ih =>
    intro V s t bd hfree hPI hA hB hbd
    simp only [Fml.Holds, not_forall] at hA hB
    simp only [lc]
    obtain ⟨b, hb⟩ := hB
    set W := V.erase y with hW
    have hyW : y ∉ W := Finset.notMem_erase y V
    have hPIW : PI I J W s t := hPI.mono (Finset.erase_subset y V)
    have hbdW : ∀ π, fcP I (W.image s) π ≠ fcP J (W.image t) π →
        bd ≤ min (fcP I (W.image s) π) (fcP J (W.image t) π) + pcP I (W.image s) π := by
      intro π hπ
      obtain ⟨h1, h2, -⟩ := erase_counts hPI y π
      rw [h2]; exact hbd π (h1.mp hπ)
    have hfreeψ : ∀ z, ψ.Free z → z ∈ insert y W := by
      intro z hz
      by_cases hzy : z = y
      · rw [hzy]; exact Finset.mem_insert_self y W
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hfree z ⟨hzy, hz⟩⟩)
    have used : ∀ x ∈ W, ¬ ψ.Holds J (Function.update t y (t x)) → bd ≤ lc ψ := by
      intro x hx hψ
      refine ih (insert y W) _ _ bd hfreeψ (PI_insert_used I J hPIW hyW hx) (hA (s x)) hψ ?_
      rw [image_update_used hyW s hx, image_update_used hyW t hx]
      exact hbdW
    by_cases hbu : b ∈ W.image t
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hbu
      exact used x hx hb
    · by_cases hfresh : 1 ≤ fcP I (W.image s) (typeOf J b)
      · obtain ⟨a, ha, hat⟩ := exists_of_fcP_pos I hfresh
        refine ih (insert y W) _ _ bd hfreeψ
          (PI_insert_fresh I J hPIW hyW ha hbu hat.symm) (hA a) hb ?_
        rw [image_update_insert hyW, image_update_insert hyW]
        intro σ hσ
        obtain ⟨h1, h2, -⟩ := fresh_counts I J ha hbu hat.symm σ
        rw [h2]; exact hbdW σ (h1.mp hσ)
      · have h0 : fcP I (W.image s) (typeOf J b) = 0 := by omega
        have hpos := fcP_pos_of_mem J hbu
        have hbd' := hbdW (typeOf J b) (by omega)
        rw [h0, Nat.zero_min, Nat.zero_add, pcP_eq hPIW] at hbd'
        by_cases hcase : ∃ x ∈ W, typeOf J (t x) = typeOf J b ∧
            ¬ ψ.Holds J (Function.update t y (t x))
        · obtain ⟨x, hx, -, hψ⟩ := hcase
          exact used x hx hψ
        · push Not at hcase
          refine hbd'.trans (lemmaZ J ψ t W y hyW ?_ b hbu ?_)
          · intro z hz
            rcases Finset.mem_insert.mp (hfreeψ z hz) with h | h
            · exact Or.inl h
            · exact Or.inr h
          · intro x hx htx
            exact ⟨fun h => absurd h hb, fun h => absurd (hcase x hx htx) h⟩

/-- **Claim Q.** If `φ` holds in `(A, s)` and fails in `(B, t)`, which agree on `V`, then `φ` has
at least `1 + min(u_π, u'_π)` quantifiers for some differing type `π`. -/
theorem claimQ (φ : Fml (uvoc k)) : ∀ (V : Finset ℕ) (s : ℕ → A) (t : ℕ → B) (bd : ℕ),
    (∀ z, φ.Free z → z ∈ V) → PI I J V s t → φ.Holds I s → ¬ φ.Holds J t →
    (∀ π, fcP I (V.image s) π ≠ fcP J (V.image t) π →
        bd ≤ min (fcP I (V.image s) π) (fcP J (V.image t) π)) →
    bd + 1 ≤ qc φ := by
  induction φ with
  | rel R xs =>
    intro V s t bd hfree hPI hA hB _
    exfalso; apply hB
    have hx : xs 0 ∈ V := hfree _ ⟨0, rfl⟩
    simp only [Fml.Holds] at hA ⊢
    rw [eq_tup (t ∘ xs)]; rw [eq_tup (s ∘ xs)] at hA
    change J R (tup (t (xs 0)))
    change I R (tup (s (xs 0))) at hA
    rw [← typeOf_eq_true J (t (xs 0)) R, hPI.1 _ hx, typeOf_eq_true I (s (xs 0)) R]; exact hA
  | nrel R xs =>
    intro V s t bd hfree hPI hA hB _
    exfalso; apply hB
    have hx : xs 0 ∈ V := hfree _ ⟨0, rfl⟩
    simp only [Fml.Holds] at hA ⊢
    rw [eq_tup (t ∘ xs)]; rw [eq_tup (s ∘ xs)] at hA
    change ¬ J R (tup (t (xs 0)))
    change ¬ I R (tup (s (xs 0))) at hA
    rw [← typeOf_eq_true J (t (xs 0)) R, hPI.1 _ hx, typeOf_eq_true I (s (xs 0)) R]; exact hA
  | eq x y =>
    intro V s t bd hfree hPI hA hB _
    exact absurd ((hPI.2 x (hfree x (Or.inl rfl)) y (hfree y (Or.inr rfl))).mp hA) hB
  | neq x y =>
    intro V s t bd hfree hPI hA hB _
    exact absurd (fun h => hA ((hPI.2 x (hfree x (Or.inl rfl)) y (hfree y (Or.inr rfl))).mpr h))
      hB
  | and φ ψ ihφ ihψ =>
    intro V s t bd hfree hPI hA hB hbd
    simp only [Fml.Holds, not_and_or] at hA hB
    simp only [qc]
    rcases hB with hB | hB
    · exact (ihφ V s t bd (fun z hz => hfree z (Or.inl hz)) hPI hA.1 hB hbd).trans
        (Nat.le_add_right _ _)
    · exact (ihψ V s t bd (fun z hz => hfree z (Or.inr hz)) hPI hA.2 hB hbd).trans
        (Nat.le_add_left _ _)
  | or φ ψ ihφ ihψ =>
    intro V s t bd hfree hPI hA hB hbd
    simp only [Fml.Holds, not_or] at hA hB
    simp only [qc]
    rcases hA with hA | hA
    · exact (ihφ V s t bd (fun z hz => hfree z (Or.inl hz)) hPI hA hB.1 hbd).trans
        (Nat.le_add_right _ _)
    · exact (ihψ V s t bd (fun z hz => hfree z (Or.inr hz)) hPI hA hB.2 hbd).trans
        (Nat.le_add_left _ _)
  | ex y ψ ih =>
    intro V s t bd hfree hPI hA hB hbd
    simp only [Fml.Holds, not_exists] at hA hB
    simp only [qc]
    obtain ⟨a, ha⟩ := hA
    set W := V.erase y with hW
    have hyW : y ∉ W := Finset.notMem_erase y V
    have hPIW : PI I J W s t := hPI.mono (Finset.erase_subset y V)
    have hbdW : ∀ π, fcP I (W.image s) π ≠ fcP J (W.image t) π →
        bd ≤ min (fcP I (W.image s) π) (fcP J (W.image t) π) := by
      intro π hπ
      obtain ⟨h1, -, h3⟩ := erase_counts hPI y π
      exact (hbd π (h1.mp hπ)).trans h3
    have hfreeψ : ∀ z, ψ.Free z → z ∈ insert y W := by
      intro z hz
      by_cases hzy : z = y
      · rw [hzy]; exact Finset.mem_insert_self y W
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hfree z ⟨hzy, hz⟩⟩)
    by_cases hau : a ∈ W.image s
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hau
      have := ih (insert y W) _ _ bd hfreeψ (PI_insert_used I J hPIW hyW hx) ha (hB (t x))
        (by rw [image_update_used hyW s hx, image_update_used hyW t hx]; exact hbdW)
      omega
    · by_cases hfresh : 1 ≤ fcP J (W.image t) (typeOf I a)
      · obtain ⟨b, hb, hbt⟩ := exists_of_fcP_pos J hfresh
        have := ih (insert y W) _ _ (bd - 1) hfreeψ (PI_insert_fresh I J hPIW hyW hau hb hbt) ha
          (hB b) (by
            rw [image_update_insert hyW, image_update_insert hyW]
            intro σ hσ
            obtain ⟨h1, -, h3⟩ := fresh_counts I J hau hb hbt σ
            have := hbdW σ (h1.mp hσ)
            omega)
        omega
      · have h0 : fcP J (W.image t) (typeOf I a) = 0 := by omega
        have hpos := fcP_pos_of_mem I hau
        have hbd' := hbdW (typeOf I a) (by omega)
        rw [h0, Nat.min_zero] at hbd'
        omega
  | all y ψ ih =>
    intro V s t bd hfree hPI hA hB hbd
    simp only [Fml.Holds, not_forall] at hA hB
    simp only [qc]
    obtain ⟨b, hb⟩ := hB
    set W := V.erase y with hW
    have hyW : y ∉ W := Finset.notMem_erase y V
    have hPIW : PI I J W s t := hPI.mono (Finset.erase_subset y V)
    have hbdW : ∀ π, fcP I (W.image s) π ≠ fcP J (W.image t) π →
        bd ≤ min (fcP I (W.image s) π) (fcP J (W.image t) π) := by
      intro π hπ
      obtain ⟨h1, -, h3⟩ := erase_counts hPI y π
      exact (hbd π (h1.mp hπ)).trans h3
    have hfreeψ : ∀ z, ψ.Free z → z ∈ insert y W := by
      intro z hz
      by_cases hzy : z = y
      · rw [hzy]; exact Finset.mem_insert_self y W
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hfree z ⟨hzy, hz⟩⟩)
    by_cases hbu : b ∈ W.image t
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hbu
      have := ih (insert y W) _ _ bd hfreeψ (PI_insert_used I J hPIW hyW hx) (hA (s x)) hb
        (by rw [image_update_used hyW s hx, image_update_used hyW t hx]; exact hbdW)
      omega
    · by_cases hfresh : 1 ≤ fcP I (W.image s) (typeOf J b)
      · obtain ⟨a, ha, hat⟩ := exists_of_fcP_pos I hfresh
        have := ih (insert y W) _ _ (bd - 1) hfreeψ
          (PI_insert_fresh I J hPIW hyW ha hbu hat.symm) (hA a) hb (by
            rw [image_update_insert hyW, image_update_insert hyW]
            intro σ hσ
            obtain ⟨h1, -, h3⟩ := fresh_counts I J ha hbu hat.symm σ
            have := hbdW σ (h1.mp hσ)
            omega)
        omega
      · have h0 : fcP I (W.image s) (typeOf J b) = 0 := by omega
        have hpos := fcP_pos_of_mem J hbu
        have hbd' := hbdW (typeOf J b) (by omega)
        rw [h0, Nat.zero_min] at hbd'
        omega

/-- **Separating two structures.** A sentence that holds in `(A, I)` and fails in `(B, J)` has
size at least `3d`, provided `min(|π|_A, |π|_B) ≥ d` for every type `π` on which the
multiplicities differ. -/
theorem size_of_separates [Nonempty A] [Nonempty B] {φ : Fml (uvoc k)} (hφ : φ.IsSentence)
    (hA : Models I φ) (hB : ¬ Models J φ) (d : ℕ)
    (hd : ∀ π, mult I π ≠ mult J π → d ≤ min (mult I π) (mult J π)) : 3 * d ≤ φ.size := by
  obtain ⟨a0⟩ := ‹Nonempty A›
  obtain ⟨b0⟩ := ‹Nonempty B›
  have hA' : φ.Holds I (fun _ => a0) := hA _
  have hB' : ¬ φ.Holds J (fun _ => b0) := fun h => hB ((models_iff_holds J hφ _).mpr h)
  have hPI : PI I J ∅ (fun _ => a0) (fun _ => b0) := ⟨by simp, by simp⟩
  have hfree : ∀ z, φ.Free z → z ∈ (∅ : Finset ℕ) := fun z hz => absurd hz (hφ z)
  have hL := claimL I J φ ∅ _ _ d hfree hPI hA' hB' (by
    intro π hπ
    simp only [Finset.image_empty] at hπ ⊢
    rw [fcP_empty, fcP_empty] at hπ ⊢
    have : pcP I ∅ π = 0 := by simp [pcP]
    rw [this]
    exact hd π hπ)
  have hQ := claimQ I J φ ∅ _ _ d hfree hPI hA' hB' (by
    intro π hπ
    simp only [Finset.image_empty] at hπ ⊢
    rw [fcP_empty, fcP_empty] at hπ ⊢
    exact hd π hπ)
  have := size_add_one φ
  omega

end Claims

/-! ## The lower bound of Theorem `una:thm:det` -/

section LowerBound

variable {n : ℕ}

/-- The structure `I` with the type of `e` changed to `π`. -/
def retype (I : (uvoc k).Interp (Fin n)) (e : Fin n) (π : UType k) : (uvoc k).Interp (Fin n) :=
  fun R v => if v 0 = e then π R = true else I R v

theorem typeOf_retype (I : (uvoc k).Interp (Fin n)) (e : Fin n) (π : UType k) (c : Fin n) :
    typeOf (retype I e π) c = if c = e then π else typeOf I c := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [typeOf_eq_true]
  by_cases h : c = e
  · rw [ite_eq_left h]
    show (if tup c 0 = e then π i = true else I i (tup c)) ↔ π i = true
    rw [ite_eq_left (show tup c 0 = e from h)]
  · rw [ite_eq_right h, typeOf_eq_true]
    show (if tup c 0 = e then π i = true else I i (tup c)) ↔ I i (tup c)
    rw [ite_eq_right (show ¬ tup c 0 = e from h)]

theorem mult_retype (I : (uvoc k).Interp (Fin n)) (e : Fin n) (π : UType k) (ρ : UType k) :
    mult (retype I e π) ρ + (if typeOf I e = ρ then 1 else 0) =
      mult I ρ + (if π = ρ then 1 else 0) := by
  unfold mult
  simp only [typeOf_retype]
  have hsplit : ∀ (f : Fin n → UType k),
      (Finset.univ.filter fun c => f c = ρ).card =
        ((Finset.univ.erase e).filter fun c => f c = ρ).card + (if f e = ρ then 1 else 0) := by
    intro f
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ e)]
    rw [Finset.filter_insert]
    by_cases h : f e = ρ
    · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
    · rw [ite_eq_right h, ite_eq_right h, Nat.add_zero]
  rw [hsplit (fun c => if c = e then π else typeOf I c), hsplit (typeOf I)]
  have hcongr : ((Finset.univ.erase e).filter fun c =>
      (if c = e then π else typeOf I c) = ρ) = (Finset.univ.erase e).filter fun c =>
      typeOf I c = ρ := by
    apply Finset.filter_congr
    intro c hc
    rw [ite_eq_right (Finset.ne_of_mem_erase hc)]
  rw [hcongr]
  simp only [ite_true]
  omega

/-- **Theorem `una:thm:det`, lower bound** (Theorem 8 of Jaakkola–Kuusisto–Vilander when `m > 0`).
For a unary vocabulary, `3m − 3 ≤ C(𝔐)`, where `m = m₂(𝔐)` is the second-largest type
multiplicity. -/
theorem lower_bound (I : (uvoc k).Interp (Fin n)) : 3 * m₂ I ≤ C I + 3 := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · -- without predicates there is a single type, so `m₂ = 0`
    subst hk0
    have h0 : m₂ I = 0 := by
      unfold m₂ second
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro p hp
      rw [Finset.mem_offDiag] at hp
      exact absurd (funext fun i => i.elim0) hp.2.2
    omega
  obtain ⟨π, σ, hπσ, hπmax, hσ, -⟩ := exists_second (mult I) (two_le_card_utype hk)
  set m := m₂ I with hm
  change mult I σ = m at hσ
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0]; omega
  -- an element of the second most frequent type
  have hne : (Finset.univ.filter fun c => typeOf I c = σ).Nonempty := by
    rw [← Finset.card_pos]; unfold mult at hσ; omega
  obtain ⟨e, he⟩ := hne
  have heσ : typeOf I e = σ := (Finset.mem_filter.mp he).2
  have : Nonempty (Fin n) := ⟨e⟩
  set J := retype I e π
  have hJ : ∀ ρ, mult J ρ + (if σ = ρ then 1 else 0) = mult I ρ + (if π = ρ then 1 else 0) := by
    intro ρ; rw [← heσ]; exact mult_retype I e π ρ
  have hJσ : mult J σ + 1 = mult I σ := by
    have := hJ σ; simp only [ite_true, ite_eq_right hπσ] at this; omega
  have hJπ : mult J π = mult I π + 1 := by
    have := hJ π; simp only [ite_true, ite_eq_right (Ne.symm hπσ)] at this; omega
  have hJρ : ∀ ρ, ρ ≠ π → ρ ≠ σ → mult J ρ = mult I ρ := by
    intro ρ h1 h2
    have := hJ ρ
    simp only [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)] at this
    omega
  have hnotiso : ¬ Nonempty (Iso J I) := by
    rw [nonempty_iso_iff_mult]
    intro h
    have := h σ
    omega
  suffices key : 3 * (m - 1) ≤ C I by omega
  apply le_C
  intro φ hφ
  have hMI : Models I φ := (hφ.2 I).mpr ⟨⟨Equiv.refl _, fun _ _ => Iff.rfl⟩⟩
  have hMJ : ¬ Models J φ := fun h => hnotiso ((hφ.2 J).mp h)
  exact size_of_separates I J hφ.1 hMI hMJ (m - 1) (by
    intro ρ hρ
    by_cases h1 : ρ = π
    · subst h1
      rw [hJπ]
      have := hπmax σ
      omega
    · by_cases h2 : ρ = σ
      · subst h2
        omega
      · exact absurd (hJρ ρ h1 h2).symm hρ)

end LowerBound

end DescUnary

end OpenProblems
