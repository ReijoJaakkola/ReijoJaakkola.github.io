import OpenProblems.AlgLower.TilingModel

/-!
# Corollary `alg:cor:profiles`: quadruply exponentially many profiles

The term `profTerm m = out (largeSys m ++ gridSys)` combines Lemma `alg:lem:large` and Lemma
`alg:lem:grid` without tile formulas (manuscript, Corollary `alg:cor:profiles` and its proof). It
is a term of `GRA(s, E, ¬, C, ∩, ∃)` (`profTerm_uses`) of maximum arity five
(`profTerm_predArity`) and of size quadratic in `m` (`profTerm_size`), and it has a finite model
(`profTerm_finSat`).

Complete two-types are taken over an arbitrary finite list `S` of symbols that contains the
order `Tour` (`TwoType`, `ty`): the type of `(a, b)` records whether `a = b` and which atomic
facts of the symbols of `S` hold on the tuples of `a`s and `b`s. The profile of `a` assigns to
each complete two-type `τ` the cardinality of `{b | tp(a, b) = τ}` (`profile`).

* `profTerm_grid`: in every model of `profTerm m`, finite or infinite, `V` is an
  `exp4 m × exp4 m` grid (Lemma `alg:lem:grid` with the size `exp4 m` of Lemma `alg:lem:large`).
* `profTerm_profiles`: in every model of `profTerm m`, finite or infinite, there are `exp4 m ^ 2`
  elements with pairwise distinct profiles. The proof is the manuscript's: the profile of an
  element `x` of `V` determines the number of elements below `x` in the order, which is the rank
  of `x`, and there are `exp4 m ^ 2` ranks.
* `profTerm_coord`: in every model of `profTerm m`, finite or infinite, and for every finite set
  `Ω` of two-types containing all realized two-types (for example the set of all complete
  two-types), some finite profile coordinate `c` satisfies `|Ω| · c ≥ exp4 m ^ 2 - 1`, that is,
  `c ≥ (exp4 m ^ 2 - 1) / |Ω|`.

The manuscript states the second claim for countable models; it holds in every model.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

/-! ### The terms -/

/-- The formulas of the corollary: the cardinality formulas and the grid formulas. -/
def profSys (m : ℕ) : List (Fm voc) := largeSys m ++ gridSys

theorem profSys_scoped (m : ℕ) : ∀ φ ∈ profSys m, φ.Scoped 5 0 := by
  intro φ hφ
  simp only [profSys, List.mem_append] at hφ
  rcases hφ with h | h
  · exact largeSys_scoped m φ h
  · exact gridSys_scoped φ h

/-- The terms of Corollary `alg:cor:profiles`. -/
def profTerm (m : ℕ) : Term (ext voc) := out (profSys m)

/-- `profTerm m` uses only the operations of `GRA(s, E, ¬, C, ∩, ∃)`. -/
theorem profTerm_uses (m : ℕ) : (profTerm m).Uses Alg.algOps := uses_out _

/-- `profTerm m` has maximum arity five. -/
theorem profTerm_predArity (m : ℕ) : PredArityLe 5 (profTerm m) :=
  predArityLe_out (profSys_scoped m)

/-- The size of `profTerm m` is quadratic in `m`. -/
theorem profTerm_size (m : ℕ) : (profTerm m).size ≤ 240000 * (m + 2) ^ 2 + 12000007 := by
  have h0 := size_out (profSys_scoped m)
  have h1 := fsize_largeSys m
  have h2 := fsize_gridSys
  unfold profTerm
  simp only [profSys, fsize, List.map_append, List.sum_append] at h0 h1 h2 ⊢
  omega

/-- The formulas of the corollary have a model on `LE m ⊕ Fin (gridN (exp4 m))`. -/
theorem profSys_model (m : ℕ) :
    ∃ J : LInterp voc (LE m ⊕ Fin (gridN (exp4 m))), ∀ φ ∈ profSys m, φ.Holds J [] := by
  have hk : 0 < exp4 m := by rw [exp4_eq]; exact Nat.two_pow_pos _
  have hJ0 : LargeModel (lmJ (m := m) (β := LE m ⊕ Fin (gridN (exp4 m))) (ι := Sum.inl)
      Sum.inl_injective) m := lm_model _
  obtain ⟨hAf, hAc⟩ := large_card hJ0
  obtain ⟨J1, hJ1a, hJ1⟩ := grid_complete hk hAf hAc Sum.inr Sum.inr_injective
  refine ⟨J1, fun φ hφ => ?_⟩
  simp only [profSys, List.mem_append] at hφ
  rcases hφ with hφ | hφ
  · exact (Fm.holds_congr (fun s hs => (hJ1a s (large_not_grid hs)).symm) φ
      (largeSys_symIn m φ hφ) []).1 (hJ0 φ hφ)
  · exact hJ1 φ hφ

/-- `profTerm m` has a finite model. -/
theorem profTerm_finSat (m : ℕ) : FinSat (profTerm m) := by
  obtain ⟨J, hJ⟩ := profSys_model m
  exact (finSat_out_iff (profSys_scoped m)).2
    ⟨_, ⟨Sum.inl (LE.ip 0 (Nat.two_pow_pos _))⟩, inferInstance, J, hJ⟩

/-! ### Two-types and profiles -/

section Types

variable {σ : Vocab} {β : Type}

/-- The complete two-types over the symbols `S`: the truth value of `x = y`, and for each symbol
`S.get i` and each tuple of the variables `x, y` (given by `f`, where `true` stands for `y`), the
truth value of the atomic formula on that tuple. -/
def TwoType (S : List σ.Sym) : Type :=
  Prop × ((i : Fin S.length) → (Fin (σ.arity (S.get i)) → Bool) → Prop)

instance (S : List σ.Sym) : Finite (TwoType S) :=
  inferInstanceAs (Finite (Prop × ((i : Fin S.length) → (Fin (σ.arity (S.get i)) → Bool) → Prop)))

/-- The complete two-type of `(a, b)` over `S` in the structure `I`. -/
def ty (I : σ.Interp β) (S : List σ.Sym) (a b : β) : TwoType S :=
  (a = b, fun i f => I (S.get i) (fun c => if f c then b else a))

/-- The profile of `a`: for each complete two-type `τ`, the cardinality of the set of elements
`b` such that `(a, b)` has type `τ`. -/
noncomputable def profile (I : σ.Interp β) (S : List σ.Sym) (a : β) : TwoType S → Cardinal.{0} :=
  fun τ => Cardinal.mk {b // ty I S a b = τ}

/-- The two-types containing the atomic formula `R(y, x)` of the binary symbol `R = S.get i`. -/
def lowerAt (S : List σ.Sym) (i : Fin S.length) (τ : TwoType S) : Prop :=
  τ.2 i (fun c => decide ((c : ℕ) = 0))

/-- The elements `b` whose type over `a` satisfies `P`, sorted by their type. -/
def fiberEquiv (I : σ.Interp β) (S : List σ.Sym) (P : TwoType S → Prop) (a : β) :
    {b // P (ty I S a b)} ≃ Σ τ : {τ // P τ}, {b // ty I S a b = τ.1} where
  toFun b := ⟨⟨ty I S a b.1, b.2⟩, ⟨b.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [p.2.2]; exact p.1.2⟩
  left_inv b := rfl
  right_inv p := by
    obtain ⟨⟨τ, hτ⟩, ⟨b, hb⟩⟩ := p
    have hb' : ty I S a b = τ := hb
    subst hb'
    rfl

/-- Elements with the same profile have equally many elements `b` whose type over them satisfies
`P`. -/
theorem profile_count {I : σ.Interp β} {S : List σ.Sym} {a a' : β}
    (h : profile I S a = profile I S a') (P : TwoType S → Prop) :
    Nonempty ({b // P (ty I S a b)} ≃ {b // P (ty I S a' b)}) := by
  have e : ∀ τ : {τ // P τ}, {b // ty I S a b = τ.1} ≃ {b // ty I S a' b = τ.1} :=
    fun τ => (Cardinal.eq.1 (congrFun h τ.1)).some
  exact ⟨((fiberEquiv I S P a).trans (Equiv.sigmaCongrRight e)).trans
    (fiberEquiv I S P a').symm⟩

end Types

/-! ### The corollary -/

section Profiles

open GRA.Term

variable {β : Type} {I : (ext voc).Interp β}

theorem fact_tour {R : (ext voc).Sym} (hR : R = bs Sym.Tour) (a b : β) :
    I R (fun c => if decide ((c : ℕ) = 0) = true then b else a) ↔ toL I .Tour [b, a] := by
  subst hR
  show _ ↔ ∃ h : [b, a].length = 2, I (bs Sym.Tour) (fun c => [b, a].get (c.cast h.symm))
  have hf : (fun c : Fin 2 => if decide ((c : ℕ) = 0) = true then b else a) =
      (fun c => [b, a].get (c.cast rfl)) := by
    funext c
    obtain ⟨c, hc⟩ := c
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl
  constructor
  · intro h
    exact ⟨rfl, hf ▸ h⟩
  · rintro ⟨_, h⟩
    exact hf ▸ h

theorem lowerAt_ty {S : List (ext voc).Sym} {i : Fin S.length} (hi : S.get i = bs Sym.Tour)
    (a b : β) : lowerAt S i (ty I S a b) ↔ toL I .Tour [b, a] :=
  fact_tour hi a b

/-- **Lemmas `alg:lem:large` and `alg:lem:grid` for the term `profTerm m`**: in every model of
`profTerm m`, finite or infinite, `V` is an `exp4 m × exp4 m` grid with the horizontal steps `Hor`
and the vertical steps `Ver`. -/
theorem profTerm_grid {m : ℕ} {l : List β} (h : Holds I (profTerm m) l) :
    IsGrid (toL I) (exp4 m) := by
  have hl : l = [] := List.length_eq_zero_iff.mp ((holds_length _ h).trans (arity_out _))
  subst hl
  have hsys := out_sound (profSys_scoped m) h
  have hL : LargeModel (toL I) m := fun φ hφ => hsys φ (by simp [profSys, hφ])
  obtain ⟨hAf, hAc⟩ := large_card hL
  exact grid_sound hAf hAc (fun φ hφ => hsys φ (by simp [profSys, hφ]))

/-- **Corollary `alg:cor:profiles`, distinct profiles**: every model of `profTerm m`, finite or
infinite, realizes at least `exp4 m ^ 2` distinct profiles, the two-types being taken over any
finite list of symbols containing the order `Tour`. -/
theorem profTerm_profiles {m : ℕ} {l : List β} (h : Holds I (profTerm m) l)
    (S : List (ext voc).Sym) (hS : bs Sym.Tour ∈ S) :
    ∃ f : Fin (exp4 m ^ 2) → β, Function.Injective (fun j => profile I S (f j)) := by
  have hl : l = [] := List.length_eq_zero_iff.mp ((holds_length _ h).trans (arity_out _))
  subst hl
  have hsys := out_sound (profSys_scoped m) h
  have hL : LargeModel (toL I) m := fun φ hφ => hsys φ (by simp [profSys, hφ])
  obtain ⟨hAf, hAc⟩ := large_card hL
  have ho := ord_sound hAf hAc (fun φ hφ => hsys φ (by simp [profSys, gridSys, hφ]))
  obtain ⟨e, he⟩ := ho.rank
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hS
  have hk : exp4 m ^ 2 = exp4 m * exp4 m := sq _
  refine ⟨fun j => (e.symm (Fin.cast hk j)).1, fun j j' hjj => ?_⟩
  obtain ⟨E⟩ := profile_count hjj (lowerAt S i)
  have e1 : ∀ v : {x // toL I .V [x]},
      {b // lowerAt S i (ty I S v.1 b)} ≃ {b // toL I .Tour [b, v.1]} :=
    fun v => Equiv.subtypeEquivRight (fun b => lowerAt_ty hi v.1 b)
  have hc := Nat.card_congr (((e1 _).symm.trans E).trans (e1 _))
  rw [(card_In ho e he _).2, (card_In ho e he _).2] at hc
  simp only [Equiv.apply_symm_apply, Fin.val_cast] at hc
  exact Fin.ext hc

/-- **Corollary `alg:cor:profiles`, a large finite coordinate**: in every model of `profTerm m`,
finite or infinite, and for every finite set `Ω` of two-types containing all realized two-types
(for example the set of all complete two-types), some element has a finite profile coordinate
`c` with `|Ω| · c ≥ exp4 m ^ 2 - 1`, that is, `c ≥ (exp4 m ^ 2 - 1) / |Ω|`. -/
theorem profTerm_coord {m : ℕ} {l : List β} (h : Holds I (profTerm m) l)
    (S : List (ext voc).Sym) (hS : bs Sym.Tour ∈ S) (Ω : Finset (TwoType S))
    (hΩ : ∀ a b, ty I S a b ∈ Ω) :
    ∃ a τ, Finite {b // ty I S a b = τ} ∧
      exp4 m ^ 2 - 1 ≤ Ω.card * Nat.card {b // ty I S a b = τ} := by
  classical
  have hl : l = [] := List.length_eq_zero_iff.mp ((holds_length _ h).trans (arity_out _))
  subst hl
  have hsys := out_sound (profSys_scoped m) h
  have hL : LargeModel (toL I) m := fun φ hφ => hsys φ (by simp [profSys, hφ])
  obtain ⟨hAf, hAc⟩ := large_card hL
  have ho := ord_sound hAf hAc (fun φ hφ => hsys φ (by simp [profSys, gridSys, hφ]))
  obtain ⟨e, he⟩ := ho.rank
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hS
  have hk2 : 2 ≤ exp4 m := by rw [exp4_eq]; exact Nat.le_self_pow (Nat.two_pow_pos _).ne' 2
  have hM : 4 ≤ exp4 m * exp4 m := Nat.mul_le_mul hk2 hk2
  have hk : exp4 m ^ 2 = exp4 m * exp4 m := sq _
  -- the element of maximal rank and the element of rank `0`
  obtain ⟨a, ha⟩ : ∃ a : {x // toL I .V [x]}, (e a : ℕ) = exp4 m * exp4 m - 1 :=
    ⟨e.symm ⟨exp4 m * exp4 m - 1, by omega⟩, by simp⟩
  obtain ⟨b0, hb0⟩ : ∃ b : {x // toL I .V [x]}, (e b : ℕ) = 0 :=
    ⟨e.symm ⟨0, by omega⟩, by simp⟩
  obtain ⟨hsf, hsc⟩ := card_In ho e he a
  rw [ha] at hsc
  have hb0a : toL I .Tour [b0.1, a.1] := (he b0 a).2 (by rw [Fin.lt_def]; omega)
  -- the two-types below `a`
  let Ω' := Ω.filter (lowerAt S i)
  have hfib : ∀ τ ∈ Ω', Finite {b // ty I S a.1 b = τ} := fun τ hτ =>
    Finite.of_injective
      (fun b : {b // ty I S a.1 b = τ} => (⟨b.1, (lowerAt_ty hi a.1 b.1).1
        (by rw [b.2]; exact (Finset.mem_filter.1 hτ).2)⟩ : {y // toL I .Tour [y, a.1]}))
      (fun b b' hbb => by
        have := congrArg Subtype.val hbb
        exact Subtype.ext this)
  let E : {y // toL I .Tour [y, a.1]} ≃ Σ τ : {τ // τ ∈ Ω'}, {b // ty I S a.1 b = τ.1} :=
    { toFun := fun y =>
        ⟨⟨ty I S a.1 y.1, Finset.mem_filter.2 ⟨hΩ _ _, (lowerAt_ty hi _ _).2 y.2⟩⟩, ⟨y.1, rfl⟩⟩
      invFun := fun p => ⟨p.2.1, (lowerAt_ty hi _ _).1
        (by rw [p.2.2]; exact (Finset.mem_filter.1 p.1.2).2)⟩
      left_inv := fun y => rfl
      right_inv := fun p => by
        obtain ⟨⟨τ, hτ⟩, ⟨b, hb⟩⟩ := p
        have hb' : ty I S a.1 b = τ := hb
        subst hb'
        rfl }
  have hsum : ∑ τ ∈ Ω', Nat.card {b // ty I S a.1 b = τ} = exp4 m * exp4 m - 1 := by
    have : ∀ τ : {τ // τ ∈ Ω'}, Finite {b // ty I S a.1 b = τ.1} := fun τ => hfib τ.1 τ.2
    rw [← hsc, Nat.card_congr E, Nat.card_sigma]
    exact (Finset.sum_coe_sort Ω' (fun τ => Nat.card {b // ty I S a.1 b = τ})).symm
  have hne : Ω'.Nonempty :=
    ⟨ty I S a.1 b0.1, Finset.mem_filter.2 ⟨hΩ _ _, (lowerAt_ty hi _ _).2 hb0a⟩⟩
  have hle : ∑ _τ ∈ Ω', (exp4 m * exp4 m - 1) ≤
      ∑ τ ∈ Ω', Ω'.card * Nat.card {b // ty I S a.1 b = τ} := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hsum]
  obtain ⟨τ, hτ, hτle⟩ := Finset.exists_le_of_sum_le hne hle
  refine ⟨a.1, τ, hfib τ hτ, ?_⟩
  have hcard : Ω'.card ≤ Ω.card := Finset.card_filter_le _ _
  have := Nat.mul_le_mul_right (Nat.card {b // ty I S a.1 b = τ}) hcard
  omega

end Profiles

end AlgLower

end OpenProblems
