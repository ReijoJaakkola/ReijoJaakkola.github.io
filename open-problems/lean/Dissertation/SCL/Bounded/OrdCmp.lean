import Dissertation.SCL.Bounded.Interp

/-!
# Comparing the order types of two interpreted well-orders

Lemmas `ord:arithmetic` and `ord:coding` of manuscript 012 compare the order types of two
interpreted well-orders. The manuscript does it with Lemma `ord:compare` (the `L`/`S` fixed point)
on the abstract descent arenas of the two orders. This file compares ranks directly, by the
back-and-forth recursion

  `x ≅ y  ⟺  (∀x' < x ∃y' < y x' ≅ y') ∧ (∀y' < y ∃x' < x x' ≅ y')`.

This is a reorganization. Its least fixed point holds exactly at pairs of equal rank
(`lfpF_iso`). From it, `<` and `≤` of order types, in both directions, are positive formulas
(`sat_ltF`, `sat_leF`, `sat_gtF`, `sat_geF`).

The two orders are given by templates (`Tmpl`) that are correct for surjections onto well-orders
(`Tmpl.Valid`), as in Lemma `ord:interpret`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace Bounded

open PF PF.Fml Ordinal

/-! ### Ranks -/

theorem type_le_of_typein_lt {B : Type u} (r : B → B → Prop) [IsWellOrder B r] {γ : Ordinal.{u}}
    (h : ∀ b, typein r b < γ) : type r ≤ γ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨b, hb⟩ := typein_surj r hlt
  exact lt_irrefl γ (hb ▸ h b)

/-! ### Blocks of variables -/

theorem le_of_mem_range' {a n v : ℕ} (h : v ∈ List.range' a n) : a ≤ v :=
  (List.mem_range'_1.1 h).1

theorem lt_of_mem_range' {a n v : ℕ} (h : v ∈ List.range' a n) : v < a + n :=
  (List.mem_range'_1.1 h).2

theorem not_mem_range'_of_lt {a n v : ℕ} (h : v < a) : v ∉ List.range' a n :=
  fun hv => absurd (le_of_mem_range' hv) (not_le.2 h)

theorem not_mem_range'_of_ge {a n v : ℕ} (h : a + n ≤ v) : v ∉ List.range' a n :=
  fun hv => absurd (lt_of_mem_range' hv) (not_lt.2 h)

theorem Tmpl.Good.updL {A : Type u} {off : ℕ} {s₀ s : ℕ → A}
    (h : Tmpl.Good off s₀ s) {l : List ℕ} (hl : ∀ v ∈ l, off ≤ v) (t : List A) :
    Tmpl.Good off s₀ (updL s l t) := fun p hp =>
  (updL_of_not_mem s l t fun hm => absurd (hl p hm) (not_le.2 hp)).trans (h p hp)

theorem map_updL_disj {A : Type u} (s : ℕ → A) {l l' : List ℕ} (t : List A)
    (h : ∀ v ∈ l, v ∉ l') : l.map (updL s l' t) = l.map s :=
  List.map_congr_left fun v hv => updL_of_not_mem s l' t (h v hv)

theorem map_updL_self {A : Type u} (s : ℕ → A) {l : List ℕ} (hnd : l.Nodup) {t : List A}
    (hl : t.length = l.length) : l.map (updL s l t) = t :=
  updL_map s l t hnd hl

variable {τ : Vocab}

section Blocks

/-- `x̄`: the first block above the parameters. -/
def xb (T₁ _T₂ : Tmpl τ) (off : ℕ) : List ℕ := List.range' off T₁.k
/-- `ȳ`. -/
def yb (T₁ T₂ : Tmpl τ) (off : ℕ) : List ℕ := List.range' (off + T₁.k) T₂.k
/-- `x̄'`. -/
def xb' (T₁ T₂ : Tmpl τ) (off : ℕ) : List ℕ := List.range' (off + T₁.k + T₂.k) T₁.k
/-- `ȳ'`. -/
def yb' (T₁ T₂ : Tmpl τ) (off : ℕ) : List ℕ :=
  List.range' (off + T₁.k + T₂.k + T₁.k) T₂.k

variable (T₁ T₂ : Tmpl τ) (off : ℕ)

theorem length_xb : (xb T₁ T₂ off).length = T₁.k := List.length_range'
theorem length_yb : (yb T₁ T₂ off).length = T₂.k := List.length_range'
theorem length_xb' : (xb' T₁ T₂ off).length = T₁.k := List.length_range'
theorem length_yb' : (yb' T₁ T₂ off).length = T₂.k := List.length_range'

theorem nodup_xb : (xb T₁ T₂ off).Nodup := List.nodup_range'
theorem nodup_yb : (yb T₁ T₂ off).Nodup := List.nodup_range'
theorem nodup_xb' : (xb' T₁ T₂ off).Nodup := List.nodup_range'
theorem nodup_yb' : (yb' T₁ T₂ off).Nodup := List.nodup_range'

theorem off_le_xb : ∀ v ∈ xb T₁ T₂ off, off ≤ v := fun _ h => le_of_mem_range' h
theorem off_le_yb : ∀ v ∈ yb T₁ T₂ off, off ≤ v := fun _ h => by
  have := le_of_mem_range' h
  omega
theorem off_le_xb' : ∀ v ∈ xb' T₁ T₂ off, off ≤ v := fun _ h => by
  have := le_of_mem_range' h
  omega
theorem off_le_yb' : ∀ v ∈ yb' T₁ T₂ off, off ≤ v := fun _ h => by
  have := le_of_mem_range' h
  omega

theorem xb_not_yb : ∀ v ∈ xb T₁ T₂ off, v ∉ yb T₁ T₂ off := fun _ h =>
  not_mem_range'_of_lt (lt_of_mem_range' h)
theorem xb_not_xb' : ∀ v ∈ xb T₁ T₂ off, v ∉ xb' T₁ T₂ off := fun _ h =>
  not_mem_range'_of_lt (by have := lt_of_mem_range' h; omega)
theorem xb_not_yb' : ∀ v ∈ xb T₁ T₂ off, v ∉ yb' T₁ T₂ off := fun _ h =>
  not_mem_range'_of_lt (by have := lt_of_mem_range' h; omega)
theorem yb_not_xb : ∀ v ∈ yb T₁ T₂ off, v ∉ xb T₁ T₂ off := fun _ h =>
  not_mem_range'_of_ge (le_of_mem_range' h)
theorem yb_not_xb' : ∀ v ∈ yb T₁ T₂ off, v ∉ xb' T₁ T₂ off := fun _ h =>
  not_mem_range'_of_lt (lt_of_mem_range' h)
theorem yb_not_yb' : ∀ v ∈ yb T₁ T₂ off, v ∉ yb' T₁ T₂ off := fun _ h =>
  not_mem_range'_of_lt (by have := lt_of_mem_range' h; omega)
theorem xb'_not_xb : ∀ v ∈ xb' T₁ T₂ off, v ∉ xb T₁ T₂ off := fun _ h =>
  not_mem_range'_of_ge (by have := le_of_mem_range' h; omega)
theorem xb'_not_yb : ∀ v ∈ xb' T₁ T₂ off, v ∉ yb T₁ T₂ off := fun _ h =>
  not_mem_range'_of_ge (by have := le_of_mem_range' h; omega)
theorem xb'_not_yb' : ∀ v ∈ xb' T₁ T₂ off, v ∉ yb' T₁ T₂ off := fun _ h =>
  not_mem_range'_of_lt (lt_of_mem_range' h)
theorem yb'_not_xb : ∀ v ∈ yb' T₁ T₂ off, v ∉ xb T₁ T₂ off := fun _ h =>
  not_mem_range'_of_ge (by have := le_of_mem_range' h; omega)
theorem yb'_not_yb : ∀ v ∈ yb' T₁ T₂ off, v ∉ yb T₁ T₂ off := fun _ h =>
  not_mem_range'_of_ge (by have := le_of_mem_range' h; omega)
theorem yb'_not_xb' : ∀ v ∈ yb' T₁ T₂ off, v ∉ xb' T₁ T₂ off := fun _ h =>
  not_mem_range'_of_ge (by have := le_of_mem_range' h; omega)

theorem nodup_xb_yb : (xb T₁ T₂ off ++ yb T₁ T₂ off).Nodup :=
  List.nodup_append.2 ⟨nodup_xb T₁ T₂ off, nodup_yb T₁ T₂ off,
    fun a ha _b hb hab => xb_not_yb T₁ T₂ off a ha (hab ▸ hb)⟩

/-! ### The back-and-forth fixed point -/

/-- The body of `x̄ ≅ ȳ`, for the relation variable `0`. -/
def isoBody : Fml τ :=
  .and (T₁.dP (xb T₁ T₂ off)) (.and (T₂.dP (yb T₁ T₂ off)) (.and
    (alls (xb' T₁ T₂ off) (.or (T₁.dN (xb' T₁ T₂ off))
      (.or (T₁.lN (xb' T₁ T₂ off ++ xb T₁ T₂ off))
        (exs (yb' T₁ T₂ off) (.and (T₂.dP (yb' T₁ T₂ off))
          (.and (T₂.lP (yb' T₁ T₂ off ++ yb T₁ T₂ off))
            (.rvar 0 (xb' T₁ T₂ off ++ yb' T₁ T₂ off))))))))
    (alls (yb' T₁ T₂ off) (.or (T₂.dN (yb' T₁ T₂ off))
      (.or (T₂.lN (yb' T₁ T₂ off ++ yb T₁ T₂ off))
        (exs (xb' T₁ T₂ off) (.and (T₁.dP (xb' T₁ T₂ off))
          (.and (T₁.lP (xb' T₁ T₂ off ++ xb T₁ T₂ off))
            (.rvar 0 (xb' T₁ T₂ off ++ yb' T₁ T₂ off))))))))))

/-- **`x̄ ≅ ȳ`**: the elements at `x̄` and `ȳ` have the same rank. -/
def isoF (args : List ℕ) : Fml τ := .lfp 0 (xb T₁ T₂ off ++ yb T₁ T₂ off) (isoBody T₁ T₂ off) args

/-- **`type₁ < type₂`**: some `ȳ` lies above copies of all `x̄`. -/
def ltF : Fml τ :=
  exs (yb T₁ T₂ off) (.and (T₂.dP (yb T₁ T₂ off)) (alls (xb T₁ T₂ off)
    (.or (T₁.dN (xb T₁ T₂ off)) (exs (yb' T₁ T₂ off) (.and (T₂.dP (yb' T₁ T₂ off))
      (.and (T₂.lP (yb' T₁ T₂ off ++ yb T₁ T₂ off))
        (isoF T₁ T₂ off (xb T₁ T₂ off ++ yb' T₁ T₂ off))))))))

/-- **`type₁ ≤ type₂`**: every `x̄` has a copy. -/
def leF : Fml τ :=
  alls (xb T₁ T₂ off) (.or (T₁.dN (xb T₁ T₂ off)) (exs (yb T₁ T₂ off)
    (.and (T₂.dP (yb T₁ T₂ off)) (isoF T₁ T₂ off (xb T₁ T₂ off ++ yb T₁ T₂ off)))))

/-- **`type₂ < type₁`**. -/
def gtF : Fml τ :=
  exs (xb T₁ T₂ off) (.and (T₁.dP (xb T₁ T₂ off)) (alls (yb T₁ T₂ off)
    (.or (T₂.dN (yb T₁ T₂ off)) (exs (xb' T₁ T₂ off) (.and (T₁.dP (xb' T₁ T₂ off))
      (.and (T₁.lP (xb' T₁ T₂ off ++ xb T₁ T₂ off))
        (isoF T₁ T₂ off (xb' T₁ T₂ off ++ yb T₁ T₂ off))))))))

/-- **`type₂ ≤ type₁`**. -/
def geF : Fml τ :=
  alls (yb T₁ T₂ off) (.or (T₂.dN (yb T₁ T₂ off)) (exs (xb T₁ T₂ off)
    (.and (T₁.dP (xb T₁ T₂ off)) (isoF T₁ T₂ off (xb T₁ T₂ off ++ yb T₁ T₂ off)))))

/-! ### Well-formedness -/

variable {T₁ T₂}

theorem wf_isoF (h₁ : T₁.WFT) (h₂ : T₂.WFT) (Γ : ℕ → Option ℕ) {args : List ℕ}
    (hargs : args.length = T₁.k + T₂.k) : (isoF T₁ T₂ off args).WF Γ := by
  have hl : ∀ (T : Tmpl τ) (l l' : List ℕ), l.length = T.k → l'.length = T.k →
      (l ++ l').length = 2 * T.k := fun T l l' h h' => by
    rw [List.length_append, h, h']
    omega
  refine ⟨nodup_xb_yb T₁ T₂ off, by rw [hargs, List.length_append, length_xb, length_yb], ?_⟩
  set Γ' := Function.update Γ 0 (some (xb T₁ T₂ off ++ yb T₁ T₂ off).length)
  have hr : (Fml.rvar 0 (xb' T₁ T₂ off ++ yb' T₁ T₂ off) : Fml τ).WF Γ' := by
    show Γ' 0 = some _
    simp only [Γ', Function.update_self, List.length_append, length_xb, length_yb, length_xb',
      length_yb']
  refine ⟨((h₁ _ Γ').1 (length_xb _ _ _)).1, ((h₂ _ Γ').1 (length_yb _ _ _)).1, ?_, ?_⟩
  · refine (wf_alls _ _ _).2 ⟨((h₁ _ Γ').1 (length_xb' _ _ _)).2,
      ((h₁ _ Γ').2 (hl T₁ _ _ (length_xb' _ _ _) (length_xb _ _ _))).2.2.2,
      (wf_exs _ _ _).2 ⟨((h₂ _ Γ').1 (length_yb' _ _ _)).1,
        ((h₂ _ Γ').2 (hl T₂ _ _ (length_yb' _ _ _) (length_yb _ _ _))).2.2.1, hr⟩⟩
  · refine (wf_alls _ _ _).2 ⟨((h₂ _ Γ').1 (length_yb' _ _ _)).2,
      ((h₂ _ Γ').2 (hl T₂ _ _ (length_yb' _ _ _) (length_yb _ _ _))).2.2.2,
      (wf_exs _ _ _).2 ⟨((h₁ _ Γ').1 (length_xb' _ _ _)).1,
        ((h₁ _ Γ').2 (hl T₁ _ _ (length_xb' _ _ _) (length_xb _ _ _))).2.2.1, hr⟩⟩

theorem wf_ltF (h₁ : T₁.WFT) (h₂ : T₂.WFT) (Γ : ℕ → Option ℕ) : (ltF T₁ T₂ off).WF Γ := by
  have hl : (yb' T₁ T₂ off ++ yb T₁ T₂ off).length = 2 * T₂.k := by
    rw [List.length_append, length_yb', length_yb]
    omega
  refine (wf_exs _ _ _).2 ⟨((h₂ _ Γ).1 (length_yb _ _ _)).1, (wf_alls _ _ _).2
    ⟨((h₁ _ Γ).1 (length_xb _ _ _)).2, (wf_exs _ _ _).2 ⟨((h₂ _ Γ).1 (length_yb' _ _ _)).1,
      ((h₂ _ Γ).2 hl).2.2.1, wf_isoF off h₁ h₂ Γ ?_⟩⟩⟩
  rw [List.length_append, length_xb, length_yb']

theorem wf_leF (h₁ : T₁.WFT) (h₂ : T₂.WFT) (Γ : ℕ → Option ℕ) : (leF T₁ T₂ off).WF Γ := by
  refine (wf_alls _ _ _).2 ⟨((h₁ _ Γ).1 (length_xb _ _ _)).2, (wf_exs _ _ _).2
    ⟨((h₂ _ Γ).1 (length_yb _ _ _)).1, wf_isoF off h₁ h₂ Γ ?_⟩⟩
  rw [List.length_append, length_xb, length_yb]

theorem wf_gtF (h₁ : T₁.WFT) (h₂ : T₂.WFT) (Γ : ℕ → Option ℕ) : (gtF T₁ T₂ off).WF Γ := by
  have hl : (xb' T₁ T₂ off ++ xb T₁ T₂ off).length = 2 * T₁.k := by
    rw [List.length_append, length_xb', length_xb]
    omega
  refine (wf_exs _ _ _).2 ⟨((h₁ _ Γ).1 (length_xb _ _ _)).1, (wf_alls _ _ _).2
    ⟨((h₂ _ Γ).1 (length_yb _ _ _)).2, (wf_exs _ _ _).2 ⟨((h₁ _ Γ).1 (length_xb' _ _ _)).1,
      ((h₁ _ Γ).2 hl).2.2.1, wf_isoF off h₁ h₂ Γ ?_⟩⟩⟩
  rw [List.length_append, length_xb', length_yb]

theorem wf_geF (h₁ : T₁.WFT) (h₂ : T₂.WFT) (Γ : ℕ → Option ℕ) : (geF T₁ T₂ off).WF Γ := by
  refine (wf_alls _ _ _).2 ⟨((h₂ _ Γ).1 (length_yb _ _ _)).2, (wf_exs _ _ _).2
    ⟨((h₁ _ Γ).1 (length_xb _ _ _)).1, wf_isoF off h₁ h₂ Γ ?_⟩⟩
  rw [List.length_append, length_xb, length_yb]

end Blocks

/-! ### Semantics -/

section Sem

variable {A : Type u} (I : τ.Interp A) {B₁ B₂ : Type u} {r₁ : B₁ → B₁ → Prop}
  {r₂ : B₂ → B₂ → Prop} [IsWellOrder B₁ r₁] [IsWellOrder B₂ r₂] {T₁ T₂ : Tmpl τ} {off : ℕ}
  {s₀ : ℕ → A} {D₁ D₂ : List A → Prop} {π₁ : List A → B₁} {π₂ : List A → B₂}

/-- The back-and-forth operator on tuples. -/
def BF (D₁ D₂ : List A → Prop) (π₁ : List A → B₁) (π₂ : List A → B₂) (r₁ : B₁ → B₁ → Prop)
    (r₂ : B₂ → B₂ → Prop) (k₁ k₂ : ℕ) (P : List A → Prop) (t₁ t₂ : List A) : Prop :=
  D₁ t₁ ∧ D₂ t₂ ∧
    (∀ t₁', t₁'.length = k₁ → D₁ t₁' → r₁ (π₁ t₁') (π₁ t₁) →
      ∃ t₂', t₂'.length = k₂ ∧ D₂ t₂' ∧ r₂ (π₂ t₂') (π₂ t₂) ∧ P (t₁' ++ t₂')) ∧
    (∀ t₂', t₂'.length = k₂ → D₂ t₂' → r₂ (π₂ t₂') (π₂ t₂) →
      ∃ t₁', t₁'.length = k₁ ∧ D₁ t₁' ∧ r₁ (π₁ t₁') (π₁ t₁) ∧ P (t₁' ++ t₂'))

variable (hv₁ : Tmpl.Valid I r₁ T₁ off s₀ D₁ π₁) (hv₂ : Tmpl.Valid I r₂ T₂ off s₀ D₂ π₂)
include hv₁ hv₂

omit [IsWellOrder B₁ r₁] [IsWellOrder B₂ r₂] in
theorem opF_iso (ρ : ℕ → List A → Prop) {s : ℕ → A} (hg : Tmpl.Good off s₀ s)
    (P : List A → Prop) {t₁ t₂ : List A} (h₁ : t₁.length = T₁.k) (h₂ : t₂.length = T₂.k) :
    opF I 0 (xb T₁ T₂ off ++ yb T₁ T₂ off) (isoBody T₁ T₂ off) ρ s P (t₁ ++ t₂) ↔
      BF D₁ D₂ π₁ π₂ r₁ r₂ T₁.k T₂.k P t₁ t₂ := by
  set X := xb T₁ T₂ off
  set Y := yb T₁ T₂ off
  set X' := xb' T₁ T₂ off
  set Y' := yb' T₁ T₂ off
  set ρ' := Function.update ρ 0 P
  set σ := updL s (X ++ Y) (t₁ ++ t₂) with hσ
  have hlen : (t₁ ++ t₂).length = (X ++ Y).length := by
    rw [List.length_append, List.length_append, h₁, h₂, length_xb, length_yb]
  have hgσ : Tmpl.Good off s₀ σ := hg.updL (fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · exact off_le_xb T₁ T₂ off v hv
    · exact off_le_yb T₁ T₂ off v hv) _
  have hXY : X.map σ = t₁ ∧ Y.map σ = t₂ := by
    have h := map_updL_self s (nodup_xb_yb T₁ T₂ off) hlen
    rw [List.map_append] at h
    exact List.append_inj h (by rw [List.length_map, length_xb, h₁])
  -- the forward clause
  have hfwd : D₁ t₁ → D₂ t₂ →
      ((alls X' (.or (T₁.dN X') (.or (T₁.lN (X' ++ X)) (exs Y' (.and (T₂.dP Y')
        (.and (T₂.lP (Y' ++ Y)) (.rvar 0 (X' ++ Y')))))))).Sat I ρ' σ ↔
      ∀ t₁', t₁'.length = T₁.k → D₁ t₁' → r₁ (π₁ t₁') (π₁ t₁) →
        ∃ t₂', t₂'.length = T₂.k ∧ D₂ t₂' ∧ r₂ (π₂ t₂') (π₂ t₂) ∧ P (t₁' ++ t₂')) := by
    intro hD₁ hD₂
    rw [sat_alls, length_xb']
    refine forall_congr' fun t₁' => forall_congr' fun ht₁' => ?_
    set σ₁ := updL σ X' t₁'
    have hg₁ : Tmpl.Good off s₀ σ₁ := hgσ.updL (off_le_xb' T₁ T₂ off) _
    have hX'₁ : X'.map σ₁ = t₁' := map_updL_self σ (nodup_xb' T₁ T₂ off)
      (by rw [ht₁', length_xb'])
    have hX₁ : X.map σ₁ = t₁ := (map_updL_disj σ t₁' (xb_not_xb' T₁ T₂ off)).trans hXY.1
    have hY₁ : Y.map σ₁ = t₂ := (map_updL_disj σ t₁' (yb_not_xb' T₁ T₂ off)).trans hXY.2
    show (T₁.dN X').Sat I ρ' σ₁ ∨ (T₁.lN (X' ++ X)).Sat I ρ' σ₁ ∨ _ ↔ _
    rw [hv₁.dN X' ρ' σ₁ (length_xb' _ _ _) hg₁, hX'₁]
    by_cases hD₁' : D₁ t₁'
    · rw [hv₁.lN X' X ρ' σ₁ (length_xb' _ _ _) (length_xb _ _ _) hg₁ (hX'₁ ▸ hD₁')
        (hX₁ ▸ hD₁), hX'₁, hX₁, sat_exs, length_yb']
      have hex : (∃ t₂', t₂'.length = T₂.k ∧ (Fml.and (T₂.dP Y') (.and (T₂.lP (Y' ++ Y))
          (.rvar 0 (X' ++ Y')))).Sat I ρ' (updL σ₁ Y' t₂')) ↔
          ∃ t₂', t₂'.length = T₂.k ∧ D₂ t₂' ∧ r₂ (π₂ t₂') (π₂ t₂) ∧ P (t₁' ++ t₂') := by
        refine exists_congr fun t₂' => and_congr_right fun ht₂' => ?_
        set σ₂ := updL σ₁ Y' t₂'
        have hg₂ : Tmpl.Good off s₀ σ₂ := hg₁.updL (off_le_yb' T₁ T₂ off) _
        have hY'₂ : Y'.map σ₂ = t₂' := map_updL_self σ₁ (nodup_yb' T₁ T₂ off)
          (by rw [ht₂', length_yb'])
        have hY₂ : Y.map σ₂ = t₂ := (map_updL_disj σ₁ t₂' (yb_not_yb' T₁ T₂ off)).trans hY₁
        have hX'₂ : X'.map σ₂ = t₁' :=
          (map_updL_disj σ₁ t₂' (xb'_not_yb' T₁ T₂ off)).trans hX'₁
        show (T₂.dP Y').Sat I ρ' σ₂ ∧ (T₂.lP (Y' ++ Y)).Sat I ρ' σ₂ ∧
          ρ' 0 ((X' ++ Y').map σ₂) ↔ _
        rw [hv₂.dP Y' ρ' σ₂ (length_yb' _ _ _) hg₂, hY'₂]
        simp only [ρ', Function.update_self, List.map_append, hX'₂, hY'₂]
        constructor
        · rintro ⟨hD, hl, hP⟩
          refine ⟨hD, ?_, hP⟩
          rwa [hv₂.lP Y' Y ρ' σ₂ (length_yb' _ _ _) (length_yb _ _ _) hg₂ (hY'₂ ▸ hD)
            (hY₂ ▸ hD₂), hY'₂, hY₂] at hl
        · rintro ⟨hD, hl, hP⟩
          refine ⟨hD, ?_, hP⟩
          rwa [hv₂.lP Y' Y ρ' σ₂ (length_yb' _ _ _) (length_yb _ _ _) hg₂ (hY'₂ ▸ hD)
            (hY₂ ▸ hD₂), hY'₂, hY₂]
      rw [hex]
      constructor
      · rintro (h | h | h) _ hr
        · exact absurd hD₁' h
        · exact absurd hr h
        · exact h
      · intro h
        by_cases hr : r₁ (π₁ t₁') (π₁ t₁)
        · exact Or.inr (Or.inr (h hD₁' hr))
        · exact Or.inr (Or.inl hr)
    · exact iff_of_true (Or.inl hD₁') fun h => absurd h hD₁'
  -- the backward clause
  have hbwd : D₁ t₁ → D₂ t₂ →
      ((alls Y' (.or (T₂.dN Y') (.or (T₂.lN (Y' ++ Y)) (exs X' (.and (T₁.dP X')
        (.and (T₁.lP (X' ++ X)) (.rvar 0 (X' ++ Y')))))))).Sat I ρ' σ ↔
      ∀ t₂', t₂'.length = T₂.k → D₂ t₂' → r₂ (π₂ t₂') (π₂ t₂) →
        ∃ t₁', t₁'.length = T₁.k ∧ D₁ t₁' ∧ r₁ (π₁ t₁') (π₁ t₁) ∧ P (t₁' ++ t₂')) := by
    intro hD₁ hD₂
    rw [sat_alls, length_yb']
    refine forall_congr' fun t₂' => forall_congr' fun ht₂' => ?_
    set σ₁ := updL σ Y' t₂'
    have hg₁ : Tmpl.Good off s₀ σ₁ := hgσ.updL (off_le_yb' T₁ T₂ off) _
    have hY'₁ : Y'.map σ₁ = t₂' := map_updL_self σ (nodup_yb' T₁ T₂ off)
      (by rw [ht₂', length_yb'])
    have hX₁ : X.map σ₁ = t₁ := (map_updL_disj σ t₂' (xb_not_yb' T₁ T₂ off)).trans hXY.1
    have hY₁ : Y.map σ₁ = t₂ := (map_updL_disj σ t₂' (yb_not_yb' T₁ T₂ off)).trans hXY.2
    show (T₂.dN Y').Sat I ρ' σ₁ ∨ (T₂.lN (Y' ++ Y)).Sat I ρ' σ₁ ∨ _ ↔ _
    rw [hv₂.dN Y' ρ' σ₁ (length_yb' _ _ _) hg₁, hY'₁]
    by_cases hD₂' : D₂ t₂'
    · rw [hv₂.lN Y' Y ρ' σ₁ (length_yb' _ _ _) (length_yb _ _ _) hg₁ (hY'₁ ▸ hD₂')
        (hY₁ ▸ hD₂), hY'₁, hY₁, sat_exs, length_xb']
      have hex : (∃ t₁', t₁'.length = T₁.k ∧ (Fml.and (T₁.dP X') (.and (T₁.lP (X' ++ X))
          (.rvar 0 (X' ++ Y')))).Sat I ρ' (updL σ₁ X' t₁')) ↔
          ∃ t₁', t₁'.length = T₁.k ∧ D₁ t₁' ∧ r₁ (π₁ t₁') (π₁ t₁) ∧ P (t₁' ++ t₂') := by
        refine exists_congr fun t₁' => and_congr_right fun ht₁' => ?_
        set σ₂ := updL σ₁ X' t₁'
        have hg₂ : Tmpl.Good off s₀ σ₂ := hg₁.updL (off_le_xb' T₁ T₂ off) _
        have hX'₂ : X'.map σ₂ = t₁' := map_updL_self σ₁ (nodup_xb' T₁ T₂ off)
          (by rw [ht₁', length_xb'])
        have hX₂ : X.map σ₂ = t₁ := (map_updL_disj σ₁ t₁' (xb_not_xb' T₁ T₂ off)).trans hX₁
        have hY'₂ : Y'.map σ₂ = t₂' :=
          (map_updL_disj σ₁ t₁' (yb'_not_xb' T₁ T₂ off)).trans hY'₁
        show (T₁.dP X').Sat I ρ' σ₂ ∧ (T₁.lP (X' ++ X)).Sat I ρ' σ₂ ∧
          ρ' 0 ((X' ++ Y').map σ₂) ↔ _
        rw [hv₁.dP X' ρ' σ₂ (length_xb' _ _ _) hg₂, hX'₂]
        simp only [ρ', Function.update_self, List.map_append, hX'₂, hY'₂]
        constructor
        · rintro ⟨hD, hl, hP⟩
          refine ⟨hD, ?_, hP⟩
          rwa [hv₁.lP X' X ρ' σ₂ (length_xb' _ _ _) (length_xb _ _ _) hg₂ (hX'₂ ▸ hD)
            (hX₂ ▸ hD₁), hX'₂, hX₂] at hl
        · rintro ⟨hD, hl, hP⟩
          refine ⟨hD, ?_, hP⟩
          rwa [hv₁.lP X' X ρ' σ₂ (length_xb' _ _ _) (length_xb _ _ _) hg₂ (hX'₂ ▸ hD)
            (hX₂ ▸ hD₁), hX'₂, hX₂]
      rw [hex]
      constructor
      · rintro (h | h | h) _ hr
        · exact absurd hD₂' h
        · exact absurd hr h
        · exact h
      · intro h
        by_cases hr : r₂ (π₂ t₂') (π₂ t₂)
        · exact Or.inr (Or.inr (h hD₂' hr))
        · exact Or.inr (Or.inl hr)
    · exact iff_of_true (Or.inl hD₂') fun h => absurd h hD₂'
  show (t₁ ++ t₂).length = (X ++ Y).length ∧ (T₁.dP X).Sat I ρ' σ ∧ (T₂.dP Y).Sat I ρ' σ ∧
    _ ∧ _ ↔ _
  rw [hv₁.dP X ρ' σ (length_xb _ _ _) hgσ, hv₂.dP Y ρ' σ (length_yb _ _ _) hgσ, hXY.1, hXY.2]
  constructor
  · rintro ⟨-, hD₁, hD₂, hf, hb⟩
    exact ⟨hD₁, hD₂, (hfwd hD₁ hD₂).1 hf, (hbwd hD₁ hD₂).1 hb⟩
  · rintro ⟨hD₁, hD₂, hf, hb⟩
    exact ⟨hlen, hD₁, hD₂, (hfwd hD₁ hD₂).2 hf, (hbwd hD₁ hD₂).2 hb⟩

/-- **The back-and-forth fixed point is equality of ranks.** -/
theorem lfpF_iso (ρ : ℕ → List A → Prop) {s : ℕ → A} (hg : Tmpl.Good off s₀ s)
    {t₁ t₂ : List A} (h₁ : t₁.length = T₁.k) (h₂ : t₂.length = T₂.k) :
    lfpF I 0 (xb T₁ T₂ off ++ yb T₁ T₂ off) (isoBody T₁ T₂ off) ρ s (t₁ ++ t₂) ↔
      D₁ t₁ ∧ D₂ t₂ ∧ typein r₁ (π₁ t₁) = typein r₂ (π₂ t₂) := by
  constructor
  · intro h
    let E : List A → Prop := fun t => ∀ t₁ t₂ : List A, t = t₁ ++ t₂ → t₁.length = T₁.k →
      t₂.length = T₂.k → D₁ t₁ ∧ D₂ t₂ ∧ typein r₁ (π₁ t₁) = typein r₂ (π₂ t₂)
    have hE : ∀ t, opF I 0 (xb T₁ T₂ off ++ yb T₁ T₂ off) (isoBody T₁ T₂ off) ρ s E t → E t := by
      intro t ht u₁ u₂ htu hu₁ hu₂
      subst htu
      obtain ⟨hD₁, hD₂, hf, hb⟩ := (opF_iso I hv₁ hv₂ ρ hg E hu₁ hu₂).1 ht
      refine ⟨hD₁, hD₂, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨b, hb'⟩ := typein_surj r₂ (hlt.trans (typein_lt_type r₂ _))
        obtain ⟨u₂', hl', hD', hπ⟩ := hv₂.surj b
        have hr : r₂ (π₂ u₂') (π₂ u₂) := by
          rw [← typein_lt_typein r₂, hπ, hb']
          exact hlt
        obtain ⟨u₁', hl₁, hD₁', hr₁, hE'⟩ := hb u₂' hl' hD' hr
        have := (hE' u₁' u₂' rfl hl₁ hl').2.2
        rw [hπ, hb'] at this
        exact absurd ((typein_lt_typein r₁).2 hr₁) (by rw [this]; exact lt_irrefl _)
      · obtain ⟨b, hb'⟩ := typein_surj r₁ (hlt.trans (typein_lt_type r₁ _))
        obtain ⟨u₁', hl', hD', hπ⟩ := hv₁.surj b
        have hr : r₁ (π₁ u₁') (π₁ u₁) := by
          rw [← typein_lt_typein r₁, hπ, hb']
          exact hlt
        obtain ⟨u₂', hl₂, hD₂', hr₂, hE'⟩ := hf u₁' hl' hD' hr
        have := (hE' u₁' u₂' rfl hl' hl₂).2.2
        rw [hπ, hb'] at this
        exact absurd ((typein_lt_typein r₂).2 hr₂) (by rw [← this]; exact lt_irrefl _)
    exact lfpF_least hE h t₁ t₂ rfl h₁ h₂
  · rintro ⟨hD₁, hD₂, heq⟩
    suffices key : ∀ γ : Ordinal.{u}, ∀ t₁ t₂ : List A, t₁.length = T₁.k → t₂.length = T₂.k →
        D₁ t₁ → D₂ t₂ → typein r₁ (π₁ t₁) = γ → typein r₂ (π₂ t₂) = γ →
        lfpF I 0 (xb T₁ T₂ off ++ yb T₁ T₂ off) (isoBody T₁ T₂ off) ρ s (t₁ ++ t₂) from
      key _ t₁ t₂ h₁ h₂ hD₁ hD₂ rfl heq.symm
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro u₁ u₂ hu₁ hu₂ hD₁ hD₂ hγ₁ hγ₂
      apply lfpF_pre
      refine (opF_iso I hv₁ hv₂ ρ hg _ hu₁ hu₂).2 ⟨hD₁, hD₂, ?_, ?_⟩
      · intro u₁' hl' hD' hr
        have hlt : typein r₁ (π₁ u₁') < γ := hγ₁ ▸ (typein_lt_typein r₁).2 hr
        obtain ⟨b, hb⟩ := typein_surj r₂ (hlt.trans_le (hγ₂ ▸ (typein_lt_type r₂ _).le))
        obtain ⟨u₂', hl₂, hD₂', hπ⟩ := hv₂.surj b
        refine ⟨u₂', hl₂, hD₂', ?_, ih _ hlt u₁' u₂' hl' hl₂ hD' hD₂' rfl (by rw [hπ, hb])⟩
        rw [← typein_lt_typein r₂, hπ, hb, hγ₂]
        exact hlt
      · intro u₂' hl' hD' hr
        have hlt : typein r₂ (π₂ u₂') < γ := hγ₂ ▸ (typein_lt_typein r₂).2 hr
        obtain ⟨b, hb⟩ := typein_surj r₁ (hlt.trans_le (hγ₁ ▸ (typein_lt_type r₁ _).le))
        obtain ⟨u₁', hl₁, hD₁', hπ⟩ := hv₁.surj b
        refine ⟨u₁', hl₁, hD₁', ?_, ih _ hlt u₁' u₂' hl₁ hl' hD₁' hD' (by rw [hπ, hb]) rfl⟩
        rw [← typein_lt_typein r₁, hπ, hb, hγ₁]
        exact hlt

/-- `x̄ ≅ ȳ` at an assignment that keeps the parameters. -/
theorem sat_isoF (ρ : ℕ → List A → Prop) {s : ℕ → A} (hg : Tmpl.Good off s₀ s)
    {as bs : List ℕ} (ha : as.length = T₁.k) (hb : bs.length = T₂.k) :
    (isoF T₁ T₂ off (as ++ bs)).Sat I ρ s ↔
      D₁ (as.map s) ∧ D₂ (bs.map s) ∧ typein r₁ (π₁ (as.map s)) = typein r₂ (π₂ (bs.map s)) := by
  show lfpF I 0 _ _ ρ s ((as ++ bs).map s) ↔ _
  rw [List.map_append]
  exact lfpF_iso I hv₁ hv₂ ρ hg (by rw [List.length_map, ha]) (by rw [List.length_map, hb])

theorem sat_ltF (ρ : ℕ → List A → Prop) {s : ℕ → A} (hg : Tmpl.Good off s₀ s) :
    (ltF T₁ T₂ off).Sat I ρ s ↔ type r₁ < type r₂ := by
  rw [ltF, sat_exs, length_yb]
  constructor
  · rintro ⟨t₂, ht₂, hsat⟩
    set σ := updL s (yb T₁ T₂ off) t₂
    have hgσ : Tmpl.Good off s₀ σ := hg.updL (off_le_yb T₁ T₂ off) _
    have hY : (yb T₁ T₂ off).map σ = t₂ :=
      map_updL_self s (nodup_yb T₁ T₂ off) (by rw [ht₂, length_yb])
    obtain ⟨hD, hall⟩ := hsat
    rw [hv₂.dP _ ρ σ (length_yb _ _ _) hgσ, hY] at hD
    rw [sat_alls, length_xb] at hall
    refine (type_le_of_typein_lt r₁ fun b₁ => ?_).trans_lt (typein_lt_type r₂ (π₂ t₂))
    obtain ⟨t₁, ht₁, hD₁, hπ⟩ := hv₁.surj b₁
    have h := hall t₁ ht₁
    set σ₁ := updL σ (xb T₁ T₂ off) t₁
    have hg₁ : Tmpl.Good off s₀ σ₁ := hgσ.updL (off_le_xb T₁ T₂ off) _
    have hX₁ : (xb T₁ T₂ off).map σ₁ = t₁ :=
      map_updL_self σ (nodup_xb T₁ T₂ off) (by rw [ht₁, length_xb])
    have hY₁ : (yb T₁ T₂ off).map σ₁ = t₂ :=
      (map_updL_disj σ t₁ (yb_not_xb T₁ T₂ off)).trans hY
    rcases h with h | h
    · rw [hv₁.dN _ ρ σ₁ (length_xb _ _ _) hg₁, hX₁] at h
      exact absurd hD₁ h
    · rw [sat_exs, length_yb'] at h
      obtain ⟨t₂', ht₂', hD₂', hl, hiso⟩ := h
      set σ₂ := updL σ₁ (yb' T₁ T₂ off) t₂'
      have hg₂ : Tmpl.Good off s₀ σ₂ := hg₁.updL (off_le_yb' T₁ T₂ off) _
      have hY'₂ : (yb' T₁ T₂ off).map σ₂ = t₂' :=
        map_updL_self σ₁ (nodup_yb' T₁ T₂ off) (by rw [ht₂', length_yb'])
      have hY₂ : (yb T₁ T₂ off).map σ₂ = t₂ :=
        (map_updL_disj σ₁ t₂' (yb_not_yb' T₁ T₂ off)).trans hY₁
      have hX₂ : (xb T₁ T₂ off).map σ₂ = t₁ :=
        (map_updL_disj σ₁ t₂' (xb_not_yb' T₁ T₂ off)).trans hX₁
      rw [hv₂.dP _ ρ σ₂ (length_yb' _ _ _) hg₂, hY'₂] at hD₂'
      rw [hv₂.lP _ _ ρ σ₂ (length_yb' _ _ _) (length_yb _ _ _) hg₂ (hY'₂ ▸ hD₂') (hY₂ ▸ hD),
        hY'₂, hY₂] at hl
      rw [sat_isoF I hv₁ hv₂ ρ hg₂ (length_xb _ _ _) (length_yb' _ _ _), hX₂, hY'₂] at hiso
      rw [← hπ, hiso.2.2]
      exact (typein_lt_typein r₂).2 hl
  · intro hlt
    obtain ⟨b₂, hb₂⟩ := typein_surj r₂ hlt
    obtain ⟨t₂, ht₂, hD₂, hπ₂⟩ := hv₂.surj b₂
    refine ⟨t₂, ht₂, ?_⟩
    set σ := updL s (yb T₁ T₂ off) t₂
    have hgσ : Tmpl.Good off s₀ σ := hg.updL (off_le_yb T₁ T₂ off) _
    have hY : (yb T₁ T₂ off).map σ = t₂ :=
      map_updL_self s (nodup_yb T₁ T₂ off) (by rw [ht₂, length_yb])
    refine ⟨by rw [hv₂.dP _ ρ σ (length_yb _ _ _) hgσ, hY]; exact hD₂, ?_⟩
    rw [sat_alls, length_xb]
    intro t₁ ht₁
    set σ₁ := updL σ (xb T₁ T₂ off) t₁
    have hg₁ : Tmpl.Good off s₀ σ₁ := hgσ.updL (off_le_xb T₁ T₂ off) _
    have hX₁ : (xb T₁ T₂ off).map σ₁ = t₁ :=
      map_updL_self σ (nodup_xb T₁ T₂ off) (by rw [ht₁, length_xb])
    have hY₁ : (yb T₁ T₂ off).map σ₁ = t₂ :=
      (map_updL_disj σ t₁ (yb_not_xb T₁ T₂ off)).trans hY
    by_cases hD₁ : D₁ t₁
    · right
      have hγ : typein r₁ (π₁ t₁) < typein r₂ b₂ := hb₂ ▸ typein_lt_type r₁ _
      obtain ⟨b₂', hb₂'⟩ := typein_surj r₂ (hγ.trans (typein_lt_type r₂ _))
      obtain ⟨t₂', ht₂', hD₂', hπ₂'⟩ := hv₂.surj b₂'
      rw [sat_exs, length_yb']
      refine ⟨t₂', ht₂', ?_⟩
      set σ₂ := updL σ₁ (yb' T₁ T₂ off) t₂'
      have hg₂ : Tmpl.Good off s₀ σ₂ := hg₁.updL (off_le_yb' T₁ T₂ off) _
      have hY'₂ : (yb' T₁ T₂ off).map σ₂ = t₂' :=
        map_updL_self σ₁ (nodup_yb' T₁ T₂ off) (by rw [ht₂', length_yb'])
      have hY₂ : (yb T₁ T₂ off).map σ₂ = t₂ :=
        (map_updL_disj σ₁ t₂' (yb_not_yb' T₁ T₂ off)).trans hY₁
      have hX₂ : (xb T₁ T₂ off).map σ₂ = t₁ :=
        (map_updL_disj σ₁ t₂' (xb_not_yb' T₁ T₂ off)).trans hX₁
      refine ⟨by rw [hv₂.dP _ ρ σ₂ (length_yb' _ _ _) hg₂, hY'₂]; exact hD₂', ?_, ?_⟩
      · rw [hv₂.lP _ _ ρ σ₂ (length_yb' _ _ _) (length_yb _ _ _) hg₂ (hY'₂ ▸ hD₂') (hY₂ ▸ hD₂),
          hY'₂, hY₂, ← typein_lt_typein r₂, hπ₂', hπ₂, hb₂']
        exact hγ
      · rw [sat_isoF I hv₁ hv₂ ρ hg₂ (length_xb _ _ _) (length_yb' _ _ _), hX₂, hY'₂, hπ₂', hb₂']
        exact ⟨hD₁, hD₂', rfl⟩
    · left
      rw [hv₁.dN _ ρ σ₁ (length_xb _ _ _) hg₁, hX₁]
      exact hD₁

theorem sat_leF (ρ : ℕ → List A → Prop) {s : ℕ → A} (hg : Tmpl.Good off s₀ s) :
    (leF T₁ T₂ off).Sat I ρ s ↔ type r₁ ≤ type r₂ := by
  rw [leF, sat_alls, length_xb]
  constructor
  · intro hall
    refine type_le_of_typein_lt r₁ fun b₁ => ?_
    obtain ⟨t₁, ht₁, hD₁, hπ⟩ := hv₁.surj b₁
    set σ₁ := updL s (xb T₁ T₂ off) t₁
    have hg₁ : Tmpl.Good off s₀ σ₁ := hg.updL (off_le_xb T₁ T₂ off) _
    have hX₁ : (xb T₁ T₂ off).map σ₁ = t₁ :=
      map_updL_self s (nodup_xb T₁ T₂ off) (by rw [ht₁, length_xb])
    rcases hall t₁ ht₁ with h | h
    · rw [hv₁.dN _ ρ σ₁ (length_xb _ _ _) hg₁, hX₁] at h
      exact absurd hD₁ h
    · rw [sat_exs, length_yb] at h
      obtain ⟨t₂, ht₂, -, hiso⟩ := h
      set σ₂ := updL σ₁ (yb T₁ T₂ off) t₂
      have hg₂ : Tmpl.Good off s₀ σ₂ := hg₁.updL (off_le_yb T₁ T₂ off) _
      have hY₂ : (yb T₁ T₂ off).map σ₂ = t₂ :=
        map_updL_self σ₁ (nodup_yb T₁ T₂ off) (by rw [ht₂, length_yb])
      have hX₂ : (xb T₁ T₂ off).map σ₂ = t₁ :=
        (map_updL_disj σ₁ t₂ (xb_not_yb T₁ T₂ off)).trans hX₁
      rw [sat_isoF I hv₁ hv₂ ρ hg₂ (length_xb _ _ _) (length_yb _ _ _), hX₂, hY₂] at hiso
      rw [← hπ, hiso.2.2]
      exact typein_lt_type r₂ _
  · intro hle t₁ ht₁
    set σ₁ := updL s (xb T₁ T₂ off) t₁
    have hg₁ : Tmpl.Good off s₀ σ₁ := hg.updL (off_le_xb T₁ T₂ off) _
    have hX₁ : (xb T₁ T₂ off).map σ₁ = t₁ :=
      map_updL_self s (nodup_xb T₁ T₂ off) (by rw [ht₁, length_xb])
    by_cases hD₁ : D₁ t₁
    · right
      obtain ⟨b₂, hb₂⟩ := typein_surj r₂ ((typein_lt_type r₁ (π₁ t₁)).trans_le hle)
      obtain ⟨t₂, ht₂, hD₂, hπ₂⟩ := hv₂.surj b₂
      rw [sat_exs, length_yb]
      refine ⟨t₂, ht₂, ?_⟩
      set σ₂ := updL σ₁ (yb T₁ T₂ off) t₂
      have hg₂ : Tmpl.Good off s₀ σ₂ := hg₁.updL (off_le_yb T₁ T₂ off) _
      have hY₂ : (yb T₁ T₂ off).map σ₂ = t₂ :=
        map_updL_self σ₁ (nodup_yb T₁ T₂ off) (by rw [ht₂, length_yb])
      have hX₂ : (xb T₁ T₂ off).map σ₂ = t₁ :=
        (map_updL_disj σ₁ t₂ (xb_not_yb T₁ T₂ off)).trans hX₁
      refine ⟨by rw [hv₂.dP _ ρ σ₂ (length_yb _ _ _) hg₂, hY₂]; exact hD₂, ?_⟩
      rw [sat_isoF I hv₁ hv₂ ρ hg₂ (length_xb _ _ _) (length_yb _ _ _), hX₂, hY₂, hπ₂, hb₂]
      exact ⟨hD₁, hD₂, rfl⟩
    · left
      rw [hv₁.dN _ ρ σ₁ (length_xb _ _ _) hg₁, hX₁]
      exact hD₁

theorem sat_gtF (ρ : ℕ → List A → Prop) {s : ℕ → A} (hg : Tmpl.Good off s₀ s) :
    (gtF T₁ T₂ off).Sat I ρ s ↔ type r₂ < type r₁ := by
  rw [gtF, sat_exs, length_xb]
  constructor
  · rintro ⟨t₁, ht₁, hsat⟩
    set σ := updL s (xb T₁ T₂ off) t₁
    have hgσ : Tmpl.Good off s₀ σ := hg.updL (off_le_xb T₁ T₂ off) _
    have hX : (xb T₁ T₂ off).map σ = t₁ :=
      map_updL_self s (nodup_xb T₁ T₂ off) (by rw [ht₁, length_xb])
    obtain ⟨hD, hall⟩ := hsat
    rw [hv₁.dP _ ρ σ (length_xb _ _ _) hgσ, hX] at hD
    rw [sat_alls, length_yb] at hall
    refine (type_le_of_typein_lt r₂ fun b₂ => ?_).trans_lt (typein_lt_type r₁ (π₁ t₁))
    obtain ⟨t₂, ht₂, hD₂, hπ⟩ := hv₂.surj b₂
    set σ₁ := updL σ (yb T₁ T₂ off) t₂
    have hg₁ : Tmpl.Good off s₀ σ₁ := hgσ.updL (off_le_yb T₁ T₂ off) _
    have hY₁ : (yb T₁ T₂ off).map σ₁ = t₂ :=
      map_updL_self σ (nodup_yb T₁ T₂ off) (by rw [ht₂, length_yb])
    have hX₁ : (xb T₁ T₂ off).map σ₁ = t₁ :=
      (map_updL_disj σ t₂ (xb_not_yb T₁ T₂ off)).trans hX
    rcases hall t₂ ht₂ with h | h
    · rw [hv₂.dN _ ρ σ₁ (length_yb _ _ _) hg₁, hY₁] at h
      exact absurd hD₂ h
    · rw [sat_exs, length_xb'] at h
      obtain ⟨t₁', ht₁', hD₁', hl, hiso⟩ := h
      set σ₂ := updL σ₁ (xb' T₁ T₂ off) t₁'
      have hg₂ : Tmpl.Good off s₀ σ₂ := hg₁.updL (off_le_xb' T₁ T₂ off) _
      have hX'₂ : (xb' T₁ T₂ off).map σ₂ = t₁' :=
        map_updL_self σ₁ (nodup_xb' T₁ T₂ off) (by rw [ht₁', length_xb'])
      have hX₂ : (xb T₁ T₂ off).map σ₂ = t₁ :=
        (map_updL_disj σ₁ t₁' (xb_not_xb' T₁ T₂ off)).trans hX₁
      have hY₂ : (yb T₁ T₂ off).map σ₂ = t₂ :=
        (map_updL_disj σ₁ t₁' (yb_not_xb' T₁ T₂ off)).trans hY₁
      rw [hv₁.dP _ ρ σ₂ (length_xb' _ _ _) hg₂, hX'₂] at hD₁'
      rw [hv₁.lP _ _ ρ σ₂ (length_xb' _ _ _) (length_xb _ _ _) hg₂ (hX'₂ ▸ hD₁') (hX₂ ▸ hD),
        hX'₂, hX₂] at hl
      rw [sat_isoF I hv₁ hv₂ ρ hg₂ (length_xb' _ _ _) (length_yb _ _ _), hX'₂, hY₂] at hiso
      rw [← hπ, ← hiso.2.2]
      exact (typein_lt_typein r₁).2 hl
  · intro hlt
    obtain ⟨b₁, hb₁⟩ := typein_surj r₁ hlt
    obtain ⟨t₁, ht₁, hD₁, hπ₁⟩ := hv₁.surj b₁
    refine ⟨t₁, ht₁, ?_⟩
    set σ := updL s (xb T₁ T₂ off) t₁
    have hgσ : Tmpl.Good off s₀ σ := hg.updL (off_le_xb T₁ T₂ off) _
    have hX : (xb T₁ T₂ off).map σ = t₁ :=
      map_updL_self s (nodup_xb T₁ T₂ off) (by rw [ht₁, length_xb])
    refine ⟨by rw [hv₁.dP _ ρ σ (length_xb _ _ _) hgσ, hX]; exact hD₁, ?_⟩
    rw [sat_alls, length_yb]
    intro t₂ ht₂
    set σ₁ := updL σ (yb T₁ T₂ off) t₂
    have hg₁ : Tmpl.Good off s₀ σ₁ := hgσ.updL (off_le_yb T₁ T₂ off) _
    have hY₁ : (yb T₁ T₂ off).map σ₁ = t₂ :=
      map_updL_self σ (nodup_yb T₁ T₂ off) (by rw [ht₂, length_yb])
    have hX₁ : (xb T₁ T₂ off).map σ₁ = t₁ :=
      (map_updL_disj σ t₂ (xb_not_yb T₁ T₂ off)).trans hX
    by_cases hD₂ : D₂ t₂
    · right
      have hγ : typein r₂ (π₂ t₂) < typein r₁ b₁ := hb₁ ▸ typein_lt_type r₂ _
      obtain ⟨b₁', hb₁'⟩ := typein_surj r₁ (hγ.trans (typein_lt_type r₁ _))
      obtain ⟨t₁', ht₁', hD₁', hπ₁'⟩ := hv₁.surj b₁'
      rw [sat_exs, length_xb']
      refine ⟨t₁', ht₁', ?_⟩
      set σ₂ := updL σ₁ (xb' T₁ T₂ off) t₁'
      have hg₂ : Tmpl.Good off s₀ σ₂ := hg₁.updL (off_le_xb' T₁ T₂ off) _
      have hX'₂ : (xb' T₁ T₂ off).map σ₂ = t₁' :=
        map_updL_self σ₁ (nodup_xb' T₁ T₂ off) (by rw [ht₁', length_xb'])
      have hX₂ : (xb T₁ T₂ off).map σ₂ = t₁ :=
        (map_updL_disj σ₁ t₁' (xb_not_xb' T₁ T₂ off)).trans hX₁
      have hY₂ : (yb T₁ T₂ off).map σ₂ = t₂ :=
        (map_updL_disj σ₁ t₁' (yb_not_xb' T₁ T₂ off)).trans hY₁
      refine ⟨by rw [hv₁.dP _ ρ σ₂ (length_xb' _ _ _) hg₂, hX'₂]; exact hD₁', ?_, ?_⟩
      · rw [hv₁.lP _ _ ρ σ₂ (length_xb' _ _ _) (length_xb _ _ _) hg₂ (hX'₂ ▸ hD₁') (hX₂ ▸ hD₁),
          hX'₂, hX₂, ← typein_lt_typein r₁, hπ₁', hπ₁, hb₁']
        exact hγ
      · rw [sat_isoF I hv₁ hv₂ ρ hg₂ (length_xb' _ _ _) (length_yb _ _ _), hX'₂, hY₂, hπ₁', hb₁']
        exact ⟨hD₁', hD₂, rfl⟩
    · left
      rw [hv₂.dN _ ρ σ₁ (length_yb _ _ _) hg₁, hY₁]
      exact hD₂

theorem sat_geF (ρ : ℕ → List A → Prop) {s : ℕ → A} (hg : Tmpl.Good off s₀ s) :
    (geF T₁ T₂ off).Sat I ρ s ↔ type r₂ ≤ type r₁ := by
  rw [geF, sat_alls, length_yb]
  constructor
  · intro hall
    refine type_le_of_typein_lt r₂ fun b₂ => ?_
    obtain ⟨t₂, ht₂, hD₂, hπ⟩ := hv₂.surj b₂
    set σ₁ := updL s (yb T₁ T₂ off) t₂
    have hg₁ : Tmpl.Good off s₀ σ₁ := hg.updL (off_le_yb T₁ T₂ off) _
    have hY₁ : (yb T₁ T₂ off).map σ₁ = t₂ :=
      map_updL_self s (nodup_yb T₁ T₂ off) (by rw [ht₂, length_yb])
    rcases hall t₂ ht₂ with h | h
    · rw [hv₂.dN _ ρ σ₁ (length_yb _ _ _) hg₁, hY₁] at h
      exact absurd hD₂ h
    · rw [sat_exs, length_xb] at h
      obtain ⟨t₁, ht₁, -, hiso⟩ := h
      set σ₂ := updL σ₁ (xb T₁ T₂ off) t₁
      have hg₂ : Tmpl.Good off s₀ σ₂ := hg₁.updL (off_le_xb T₁ T₂ off) _
      have hX₂ : (xb T₁ T₂ off).map σ₂ = t₁ :=
        map_updL_self σ₁ (nodup_xb T₁ T₂ off) (by rw [ht₁, length_xb])
      have hY₂ : (yb T₁ T₂ off).map σ₂ = t₂ :=
        (map_updL_disj σ₁ t₁ (yb_not_xb T₁ T₂ off)).trans hY₁
      rw [sat_isoF I hv₁ hv₂ ρ hg₂ (length_xb _ _ _) (length_yb _ _ _), hX₂, hY₂] at hiso
      rw [← hπ, ← hiso.2.2]
      exact typein_lt_type r₁ _
  · intro hle t₂ ht₂
    set σ₁ := updL s (yb T₁ T₂ off) t₂
    have hg₁ : Tmpl.Good off s₀ σ₁ := hg.updL (off_le_yb T₁ T₂ off) _
    have hY₁ : (yb T₁ T₂ off).map σ₁ = t₂ :=
      map_updL_self s (nodup_yb T₁ T₂ off) (by rw [ht₂, length_yb])
    by_cases hD₂ : D₂ t₂
    · right
      obtain ⟨b₁, hb₁⟩ := typein_surj r₁ ((typein_lt_type r₂ (π₂ t₂)).trans_le hle)
      obtain ⟨t₁, ht₁, hD₁, hπ₁⟩ := hv₁.surj b₁
      rw [sat_exs, length_xb]
      refine ⟨t₁, ht₁, ?_⟩
      set σ₂ := updL σ₁ (xb T₁ T₂ off) t₁
      have hg₂ : Tmpl.Good off s₀ σ₂ := hg₁.updL (off_le_xb T₁ T₂ off) _
      have hX₂ : (xb T₁ T₂ off).map σ₂ = t₁ :=
        map_updL_self σ₁ (nodup_xb T₁ T₂ off) (by rw [ht₁, length_xb])
      have hY₂ : (yb T₁ T₂ off).map σ₂ = t₂ :=
        (map_updL_disj σ₁ t₁ (yb_not_xb T₁ T₂ off)).trans hY₁
      refine ⟨by rw [hv₁.dP _ ρ σ₂ (length_xb _ _ _) hg₂, hX₂]; exact hD₁, ?_⟩
      rw [sat_isoF I hv₁ hv₂ ρ hg₂ (length_xb _ _ _) (length_yb _ _ _), hX₂, hY₂, hπ₁, hb₁]
      exact ⟨hD₁, hD₂, rfl⟩
    · left
      rw [hv₂.dN _ ρ σ₁ (length_yb _ _ _) hg₁, hY₁]
      exact hD₂

end Sem

end Bounded

end Dissertation
