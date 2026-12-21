import Dissertation.SCL.Bounded.Main

/-!
# `SCL ≤ ∀SO` over finite vocabularies (`SCLtoUSO`)

Dissertation, Corollary 4.20 (p. 99), first half: every SCL formula is equivalent to a universal
second-order formula. This is Theorem 4.17 (p. 97) without its bound on the number of variables.
`sclToUSO` proves it over `{<}`, as `part1_of` uses it (it gives `δ_SCL ≤ δ_USO`). The proof works
for every finite vocabulary (`sat_usoOf`).

Reorganization: the dissertation proves Theorem 4.17 through Lemma 4.16, a first-order
axiomatization of the game with relations `N_(ψ,#)`. Here the proof takes the route that the
dissertation mentions after Corollary 4.20 (p. 99): Theorem 4.21, and least fixed points expressed
in `∀SO`. That route does not keep the number of variables, so the `k`-variable form of
Theorem 4.17 is not formalized. Part I does not need it.

The proof goes through Theorem 4.21. `φ` holds iff `δ ∨ ∃z ∃o (z ≠ o ∧ [lfp_{X,x̄} body](ū))`
(`ToLFP1.tr`). The truth of the fixed-point atom is already the second-order condition
"`ū` belongs to every relation closed under the body" (`LFP1.lfpRel`). The `∀SO` formula is

  `∀X (δ ∨ (∃z ∃o z ≠ o ∧ ∀z ∀o (z = o ∨ ¬∀x̄ (¬body(X, x̄) ∨ X x̄) ∨ X ū)))`.

The tags `z`, `o` are quantified universally inside the scope of `X`. For each choice
`z ≠ o` the fixed point at `ū` says that `φ` holds (`ToLFP1.sat_lfp_holds`), so all choices agree.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

open SCL SCL.Formula SCL.Determined

namespace ToUSO

variable {τ : Vocab}

/-! ### Moving formulas into `τ ∪ {X₀}` -/

/-- A formula over `τ ∪ {X}` as a formula over `τ ∪ {X₀}`. -/
def liftX {n : ℕ} : Formula (τ.ext n) ℕ → Formula (τ.extN (fun _ : Fin 1 => n)) ℕ
  | .rel none xs => .rel (.inr 0) xs
  | .rel (some R) xs => .rel (.inl R) xs
  | .eq x y => .eq x y
  | .neg φ => .neg (liftX φ)
  | .conj φ ψ => .conj (liftX φ) (liftX ψ)
  | .disj φ ψ => .disj (liftX φ) (liftX ψ)
  | .ex x φ => .ex x (liftX φ)
  | .all x φ => .all x (liftX φ)
  | .claim L => .claim L
  | .label L φ => .label L (liftX φ)

/-- A formula over `τ` as a formula over `τ ∪ {X̄}`. -/
def liftT {m : ℕ} {ar : Fin m → ℕ} : Formula τ ℕ → Formula (τ.extN ar) ℕ
  | .rel R xs => .rel (.inl R) xs
  | .eq x y => .eq x y
  | .neg φ => .neg (liftT φ)
  | .conj φ ψ => .conj (liftT φ) (liftT ψ)
  | .disj φ ψ => .disj (liftT φ) (liftT ψ)
  | .ex x φ => .ex x (liftT φ)
  | .all x φ => .all x (liftT φ)
  | .claim L => .claim L
  | .label L φ => .label L (liftT φ)

section Sem

variable {A : Type u} (I : τ.Interp A)

theorem sat_liftX {n : ℕ} (P : ∀ _ : Fin 1, (Fin n → A) → Prop) :
    ∀ (φ : Formula (τ.ext n) ℕ) (s : ℕ → A),
      (liftX φ).Sat (I.extN P) s ↔ φ.Sat (I.ext (P 0)) s
  | .rel none xs, s => Iff.rfl
  | .rel (some R) xs, s => Iff.rfl
  | .eq x y, s => Iff.rfl
  | .neg φ, s => by
    simp only [liftX, Formula.Sat]
    exact not_congr (sat_liftX P φ s)
  | .conj φ ψ, s => by
    simp only [liftX, Formula.Sat]
    exact and_congr (sat_liftX P φ s) (sat_liftX P ψ s)
  | .disj φ ψ, s => by
    simp only [liftX, Formula.Sat]
    exact or_congr (sat_liftX P φ s) (sat_liftX P ψ s)
  | .ex x φ, s => by
    simp only [liftX, Formula.Sat]
    exact exists_congr fun a => sat_liftX P φ _
  | .all x φ, s => by
    simp only [liftX, Formula.Sat]
    exact forall_congr' fun a => sat_liftX P φ _
  | .claim L, s => Iff.rfl
  | .label L φ, s => by
    simp only [liftX, Formula.Sat]
    exact sat_liftX P φ s

theorem sat_liftT {m : ℕ} {ar : Fin m → ℕ} (P : ∀ i, (Fin (ar i) → A) → Prop) :
    ∀ (φ : Formula τ ℕ) (s : ℕ → A), (liftT φ).Sat (I.extN P) s ↔ φ.Sat I s
  | .rel R xs, s => Iff.rfl
  | .eq x y, s => Iff.rfl
  | .neg φ, s => by
    simp only [liftT, Formula.Sat]
    exact not_congr (sat_liftT P φ s)
  | .conj φ ψ, s => by
    simp only [liftT, Formula.Sat]
    exact and_congr (sat_liftT P φ s) (sat_liftT P ψ s)
  | .disj φ ψ, s => by
    simp only [liftT, Formula.Sat]
    exact or_congr (sat_liftT P φ s) (sat_liftT P ψ s)
  | .ex x φ, s => by
    simp only [liftT, Formula.Sat]
    exact exists_congr fun a => sat_liftT P φ _
  | .all x φ, s => by
    simp only [liftT, Formula.Sat]
    exact forall_congr' fun a => sat_liftT P φ _
  | .claim L, s => Iff.rfl
  | .label L φ, s => by
    simp only [liftT, Formula.Sat]
    exact sat_liftT P φ s

end Sem

theorem claimFree_liftX {n : ℕ} : ∀ φ : Formula (τ.ext n) ℕ, φ.ClaimFree → (liftX φ).ClaimFree
  | .rel none _, _ => trivial
  | .rel (some _) _, _ => trivial
  | .eq _ _, _ => trivial
  | .neg φ, h => claimFree_liftX φ h
  | .conj φ ψ, h => ⟨claimFree_liftX φ h.1, claimFree_liftX ψ h.2⟩
  | .disj φ ψ, h => ⟨claimFree_liftX φ h.1, claimFree_liftX ψ h.2⟩
  | .ex _ φ, h => claimFree_liftX φ h
  | .all _ φ, h => claimFree_liftX φ h
  | .claim _, h => h.elim
  | .label _ φ, h => claimFree_liftX φ h

theorem labelFree_liftX {n : ℕ} : ∀ φ : Formula (τ.ext n) ℕ, φ.LabelFree → (liftX φ).LabelFree
  | .rel none _, _ => trivial
  | .rel (some _) _, _ => trivial
  | .eq _ _, _ => trivial
  | .neg φ, h => labelFree_liftX φ h
  | .conj φ ψ, h => ⟨labelFree_liftX φ h.1, labelFree_liftX ψ h.2⟩
  | .disj φ ψ, h => ⟨labelFree_liftX φ h.1, labelFree_liftX ψ h.2⟩
  | .ex _ φ, h => labelFree_liftX φ h
  | .all _ φ, h => labelFree_liftX φ h
  | .claim _, _ => trivial
  | .label _ _, h => h.elim

theorem claimFree_liftT {m : ℕ} {ar : Fin m → ℕ} :
    ∀ φ : Formula τ ℕ, φ.ClaimFree → (liftT (ar := ar) φ).ClaimFree
  | .rel _ _, _ => trivial
  | .eq _ _, _ => trivial
  | .neg φ, h => claimFree_liftT φ h
  | .conj φ ψ, h => ⟨claimFree_liftT φ h.1, claimFree_liftT ψ h.2⟩
  | .disj φ ψ, h => ⟨claimFree_liftT φ h.1, claimFree_liftT ψ h.2⟩
  | .ex _ φ, h => claimFree_liftT φ h
  | .all _ φ, h => claimFree_liftT φ h
  | .claim _, h => h.elim
  | .label _ φ, h => claimFree_liftT φ h

theorem labelFree_liftT {m : ℕ} {ar : Fin m → ℕ} :
    ∀ φ : Formula τ ℕ, φ.LabelFree → (liftT (ar := ar) φ).LabelFree
  | .rel _ _, _ => trivial
  | .eq _ _, _ => trivial
  | .neg φ, h => labelFree_liftT φ h
  | .conj φ ψ, h => ⟨labelFree_liftT φ h.1, labelFree_liftT ψ h.2⟩
  | .disj φ ψ, h => ⟨labelFree_liftT φ h.1, labelFree_liftT ψ h.2⟩
  | .ex _ φ, h => labelFree_liftT φ h
  | .all _ φ, h => labelFree_liftT φ h
  | .claim _, _ => trivial
  | .label _ _, h => h.elim

/-! ### Blocks of universal quantifiers -/

/-- `∀x̄ φ` for the variables `x̄ = xs 0, …, xs (n-1)`, nested as `updAll` assigns them. -/
def allsF {τ' : Vocab} : {n : ℕ} → (Fin n → ℕ) → Formula τ' ℕ → Formula τ' ℕ
  | 0, _, φ => φ
  | _ + 1, xs, φ => allsF (Fin.init xs) (.all (xs (Fin.last _)) φ)

theorem sat_allsF {τ' : Vocab} {A : Type u} (I : τ'.Interp A) :
    ∀ {n : ℕ} (xs : Fin n → ℕ) (φ : Formula τ' ℕ) (s : ℕ → A),
      (allsF xs φ).Sat I s ↔ ∀ t : Fin n → A, φ.Sat I (updAll s xs t)
  | 0, _, φ, s => ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | n + 1, xs, φ, s => by
    rw [allsF, sat_allsF I (Fin.init xs) _ s]
    constructor
    · intro h t
      have := h (Fin.init t) (t (Fin.last n))
      exact this
    · intro h t a
      have := h (Fin.snoc t a)
      simp only [updAll, Fin.init_snoc, Fin.snoc_last] at this
      exact this

theorem claimFree_allsF {τ' : Vocab} :
    ∀ {n : ℕ} (xs : Fin n → ℕ) (φ : Formula τ' ℕ), φ.ClaimFree → (allsF xs φ).ClaimFree
  | 0, _, _, h => h
  | _ + 1, xs, _, h => claimFree_allsF (Fin.init xs) _ h

theorem labelFree_allsF {τ' : Vocab} :
    ∀ {n : ℕ} (xs : Fin n → ℕ) (φ : Formula τ' ℕ), φ.LabelFree → (allsF xs φ).LabelFree
  | 0, _, _, h => h
  | _ + 1, xs, _, h => labelFree_allsF (Fin.init xs) _ h

/-! ### The `∀SO` formula -/

variable [Fintype τ.Sym] (φ : Formula τ ℕ)

open ToLFP1 in
/-- The first-order matrix: `δ ∨ (∃z ∃o z ≠ o ∧ ∀z ∀o (z = o ∨ ¬∀x̄ (¬body ∨ X x̄) ∨ X ū))`. -/
noncomputable def usoθ : Formula (τ.extN (fun _ : Fin 1 => nA φ)) ℕ :=
  .disj (liftT (delta φ))
    (.conj (.ex (zV φ) (.ex (oV φ) (.neg (.eq (zV φ) (oV φ)))))
      (.all (zV φ) (.all (oV φ) (.disj (.eq (zV φ) (oV φ))
        (.disj (.neg (allsF (xs φ) (.disj (.neg (liftX (body φ))) (.rel (.inr 0) (xs φ)))))
          (.rel (.inr 0) (us φ)))))))

theorem claimFree_usoθ : (usoθ φ).ClaimFree :=
  ⟨claimFree_liftT _ (delta_claimFree φ), trivial,
    trivial, claimFree_allsF _ _ ⟨claimFree_liftX _ (ToLFP1.body_XPol φ).claimFree, trivial⟩,
    trivial⟩

theorem labelFree_usoθ : (usoθ φ).LabelFree :=
  ⟨labelFree_liftT _ (ToLFP1.delta_labelFree φ), trivial,
    trivial, labelFree_allsF _ _ ⟨labelFree_liftX _ (ToLFP1.body_XPol φ).labelFree, trivial⟩,
    trivial⟩

/-- **The `∀SO` formula of `φ`**: `∀X usoθ`. -/
noncomputable def usoOf : USO τ where
  n := 1
  ar := fun _ => ToLFP1.nA φ
  θ := usoθ φ
  claimFree := claimFree_usoθ φ
  labelFree := labelFree_usoθ φ

omit [Fintype τ.Sym] in
open ToLFP1 in
/-- The matrix with two distinct tags: `X` closed under the body contains the root. -/
theorem sat_usoθ_main {A : Type u} (I : τ.Interp A) (P : ∀ _ : Fin 1, (Fin (nA φ) → A) → Prop)
    (s : ℕ → A) (zv ov : A) :
    (Formula.disj (.eq (zV φ) (oV φ) : Formula (τ.extN (fun _ : Fin 1 => nA φ)) ℕ)
        (.disj (.neg (allsF (xs φ) (.disj (.neg (liftX (body φ))) (.rel (.inr 0) (xs φ)))))
          (.rel (.inr 0) (us φ)))).Sat (I.extN P)
        (Function.update (Function.update s (zV φ) zv) (oV φ) ov) ↔
      (zv ≠ ov → (∀ t, LFP1.op I (body φ) (xs φ)
        (Function.update (Function.update s (zV φ) zv) (oV φ) ov) (P 0) t → P 0 t) →
          P 0 ((Function.update (Function.update s (zV φ) zv) (oV φ) ov) ∘ us φ)) := by
  set σ := Function.update (Function.update s (zV φ) zv) (oV φ) ov with hσ
  have hz : σ (zV φ) = zv := upd_zV φ s zv ov
  have ho : σ (oV φ) = ov := upd_oV φ s zv ov
  have hclosed : (allsF (xs φ) (Formula.disj (.neg (liftX (body φ)))
      (.rel (.inr 0) (xs φ)) : Formula (τ.extN (fun _ : Fin 1 => nA φ)) ℕ)).Sat (I.extN P) σ ↔
      ∀ t, LFP1.op I (body φ) (xs φ) σ (P 0) t → P 0 t := by
    rw [sat_allsF]
    refine forall_congr' fun t => ?_
    show ¬ (liftX (body φ)).Sat (I.extN P) _ ∨ P 0 (updAll σ (xs φ) t ∘ xs φ) ↔ _
    rw [sat_liftX, updAll_comp σ (xs_injective φ) t]
    exact ⟨fun h h' => h.resolve_left (not_not.2 h'), fun h => (em _).elim
      (fun h' => Or.inr (h h')) Or.inl⟩
  show σ (zV φ) = σ (oV φ) ∨ ¬ _ ∨ P 0 (σ ∘ us φ) ↔ _
  rw [hclosed, hz, ho]
  constructor
  · rintro (h | h | h) hne hcl
    · exact absurd h hne
    · exact absurd hcl h
    · exact h
  · intro h
    by_cases hne : zv = ov
    · exact Or.inl hne
    · by_cases hcl : ∀ t, LFP1.op I (body φ) (xs φ) σ (P 0) t → P 0 t
      · exact Or.inr (Or.inr (h hne hcl))
      · exact Or.inr (Or.inl hcl)

/-- **Correctness**: `∀X usoθ` holds iff `φ` holds. -/
theorem sat_usoOf {A : Type u} (I : τ.Interp A) (s : ℕ → A) :
    (usoOf φ).Sat I s ↔ Holds I φ s := by
  show (∀ P : ∀ _ : Fin 1, (Fin (ToLFP1.nA φ) → A) → Prop, (usoθ φ).Sat (I.extN P) s) ↔ _
  have hne : ∀ P : ∀ _ : Fin 1, (Fin (ToLFP1.nA φ) → A) → Prop,
      (Formula.ex (ToLFP1.zV φ) (.ex (ToLFP1.oV φ) (.neg (.eq (ToLFP1.zV φ) (ToLFP1.oV φ)))) :
        Formula (τ.extN (fun _ : Fin 1 => ToLFP1.nA φ)) ℕ).Sat (I.extN P) s ↔
        ∃ zv ov : A, zv ≠ ov := by
    intro P
    show (∃ zv, ∃ ov, ¬ (_ = _)) ↔ _
    refine exists_congr fun zv => exists_congr fun ov => ?_
    rw [ToLFP1.upd_zV, ToLFP1.upd_oV]
  by_cases h2 : ∃ a b : A, a ≠ b
  · obtain ⟨a, b, hab⟩ := h2
    have key : ∀ P : ∀ _ : Fin 1, (Fin (ToLFP1.nA φ) → A) → Prop,
        (usoθ φ).Sat (I.extN P) s ↔ ∀ zv ov : A, zv ≠ ov →
          (∀ t, LFP1.op I (ToLFP1.body φ) (ToLFP1.xs φ)
            (Function.update (Function.update s (ToLFP1.zV φ) zv) (ToLFP1.oV φ) ov) (P 0) t →
              P 0 t) →
          P 0 ((Function.update (Function.update s (ToLFP1.zV φ) zv) (ToLFP1.oV φ) ov) ∘
            ToLFP1.us φ) := by
      intro P
      show (liftT (delta φ)).Sat (I.extN P) s ∨ (_ ∧ ∀ zv, ∀ ov, _) ↔ _
      rw [sat_liftT, hne]
      simp only [iff_false_intro (delta_not_sat I φ hab s), false_or]
      rw [and_iff_right ⟨a, b, hab⟩]
      exact forall_congr' fun zv => forall_congr' fun ov => sat_usoθ_main φ I P s zv ov
    simp only [key]
    constructor
    · intro h
      have hl := h (fun _ => LFP1.lfpRel I (ToLFP1.body φ) (ToLFP1.xs φ)
        (Function.update (Function.update s (ToLFP1.zV φ) a) (ToLFP1.oV φ) b)) a b hab
        ((LFP1.lfp_isLeast (I := I) (ToLFP1.xs φ) _ (ToLFP1.body_XPol φ)).1 · |>.1)
      exact (ToLFP1.sat_lfp_holds φ I a b hab s).1 hl
    · intro h P zv ov hzo hcl
      exact (ToLFP1.sat_lfp_holds φ I zv ov hzo s).2 h (P 0) hcl
  · have hsub : ∀ a b : A, a = b := fun a b => by
      by_contra hab
      exact h2 ⟨a, b, hab⟩
    have : Nonempty A := ⟨s 0⟩
    have key : ∀ P : ∀ _ : Fin 1, (Fin (ToLFP1.nA φ) → A) → Prop,
        (usoθ φ).Sat (I.extN P) s ↔ Holds I φ s := by
      intro P
      show (liftT (delta φ)).Sat (I.extN P) s ∨ (_ ∧ _) ↔ _
      rw [sat_liftT, hne, delta_sat_iff I hsub s s]
      constructor
      · rintro (h | ⟨⟨zv, ov, hzo⟩, -⟩)
        · exact h
        · exact absurd (hsub zv ov) hzo
      · exact Or.inl
    simp only [key]
    exact ⟨fun h => h fun _ _ => False, fun h _ => h⟩

end ToUSO

namespace Bounded

/-- **`SCL ≤ ∀SO` over `{<}`** (dissertation, Corollary 4.20; Theorem 4.17 without its bound on
the number of variables): every SCL formula is equivalent to a `∀SO` formula. -/
theorem sclToUSO : SCLtoUSO := fun φ =>
  ⟨ToUSO.usoOf φ, fun _ r s => (ToUSO.sat_usoOf φ (ordInterp r) s).symm⟩

end Bounded

end Dissertation
