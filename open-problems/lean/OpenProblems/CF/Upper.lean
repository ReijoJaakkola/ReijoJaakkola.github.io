import OpenProblems.CF.Marker

/-!
# 013: the witness bounds (upper bounds of Theorem `exp:thm:main`)

013 (`Counterfactual-Explanations-December-14-2026`), Section "The polynomial-size cases",
paragraph "Membership", and the membership part of the last row (end of Section "Binary bounds
with CNF outputs"). Each upper bound is stated as a witness bound: the threshold question has a
positive answer exactly when there is a feasible triple of bounded cost whose representation
(`Triple.nodes`) is at most `3 · cost + 6` and which uses only input symbols. The condition
`Feasible` is decidable by finite evaluation (`entails_iff_fin`).

* `upper_arb` (first row, unary or binary `k`): cost at most `min k (size s + n)`, `n` the number
  of input symbols.
* `upper_cnf_cnf` (second row): the same bound with CNF triples, when the formulas of `S` are CNF.
* `upper_arb_cnf` (third and fourth rows): CNF triples of cost at most `min k (n 2ⁿ + n)`. For
  unary `k` this is polynomial in the input and `k`; for binary `k` it is exponential.

The proofs follow the manuscript. Pushing negations inward and simplifying constants (`nrm`, and
`cnfNorm` for CNF) gives a representation of length linear in the cost. Symbols outside the input
vocabulary are fixed to their values in a model of `E'` and the triple is simplified
(`feasible_transfer`), which preserves the conditions. If `s` is inconsistent, `(⊥, ⊥, ⊤)` is
feasible. Otherwise feasibility gives `s ⊨ A` and a model of `B`, and `(s, T, ⊤)` is feasible for
the term `T` fixing that model on the input symbols (`feasible_wTriple`). With CNF outputs and
arbitrary inputs `s` is replaced by its canonical CNF (`canonCNF`).
-/

namespace OpenProblems

namespace CF

open Fml

/-! ### Constants simplified, negations pushed inward -/

/-- `f ∧ g`, simplified when one side is a constant. -/
def mkAnd (f g : Fml) : Fml :=
  if f = bot ∨ g = bot then bot else if f = top then g else if g = top then f else and f g

/-- `f ∨ g`, simplified when one side is a constant. -/
def mkOr (f g : Fml) : Fml :=
  if f = top ∨ g = top then top else if f = bot then g else if g = bot then f else or f g

theorem eval_mkAnd (f g : Fml) (a : ℕ → Bool) : (mkAnd f g).eval a = (f.eval a && g.eval a) := by
  unfold mkAnd
  split_ifs with h1 h2 h3
  · rcases h1 with rfl | rfl <;> simp
  · subst h2; simp
  · subst h3; simp
  · rfl

theorem eval_mkOr (f g : Fml) (a : ℕ → Bool) : (mkOr f g).eval a = (f.eval a || g.eval a) := by
  unfold mkOr
  split_ifs with h1 h2 h3
  · rcases h1 with rfl | rfl <;> simp
  · subst h2; simp
  · subst h3; simp
  · rfl

theorem size_mkAnd_le (f g : Fml) : (mkAnd f g).size ≤ f.size + g.size := by
  unfold mkAnd
  split_ifs
  · simp
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _
  · exact le_rfl

theorem size_mkOr_le (f g : Fml) : (mkOr f g).size ≤ f.size + g.size := by
  unfold mkOr
  split_ifs
  · simp
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _
  · exact le_rfl

theorem vars_mkAnd_sub (f g : Fml) : (mkAnd f g).vars ⊆ f.vars ∪ g.vars := by
  unfold mkAnd
  split_ifs
  · simp
  · exact Finset.subset_union_right
  · exact Finset.subset_union_left
  · exact subset_rfl

theorem vars_mkOr_sub (f g : Fml) : (mkOr f g).vars ⊆ f.vars ∪ g.vars := by
  unfold mkOr
  split_ifs
  · simp
  · exact Finset.subset_union_right
  · exact Finset.subset_union_left
  · exact subset_rfl

/-- Formulas in negation normal form without constants. -/
inductive Pure : Fml → Prop
  | var (v : ℕ) : Pure (.var v)
  | negVar (v : ℕ) : Pure (.neg (.var v))
  | and {f g : Fml} : Pure f → Pure g → Pure (.and f g)
  | or {f g : Fml} : Pure f → Pure g → Pure (.or f g)

/-- `⊥`, `⊤`, or a formula in negation normal form without constants. -/
def Good (f : Fml) : Prop := f = bot ∨ f = top ∨ Pure f

theorem Pure.nodes_le {f : Fml} (h : Pure f) : f.nodes + 1 ≤ 3 * f.size := by
  induction h with
  | var v => simp
  | negVar v => simp
  | and _ _ ih1 ih2 => simp only [nodes_and, size_and]; omega
  | or _ _ ih1 ih2 => simp only [nodes_or, size_or]; omega

theorem Good.nodes_le {f : Fml} (h : Good f) : f.nodes ≤ 3 * f.size + 2 := by
  rcases h with rfl | rfl | h
  · simp
  · simp
  · have := h.nodes_le; omega

theorem Pure.ne_bot {f : Fml} (h : Pure f) : f ≠ bot := by cases h <;> simp

theorem Pure.ne_top {f : Fml} (h : Pure f) : f ≠ top := by cases h <;> simp [top]

theorem good_mkAnd {f g : Fml} (hf : Good f) (hg : Good g) : Good (mkAnd f g) := by
  unfold mkAnd
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · exact hg
  · exact hf
  · rw [not_or] at h1
    right; right
    rcases hf with hf | hf | hf
    · exact absurd hf h1.1
    · exact absurd hf h2
    rcases hg with hg | hg | hg
    · exact absurd hg h1.2
    · exact absurd hg h3
    exact Pure.and hf hg

theorem good_mkOr {f g : Fml} (hf : Good f) (hg : Good g) : Good (mkOr f g) := by
  unfold mkOr
  split_ifs with h1 h2 h3
  · exact Or.inr (Or.inl rfl)
  · exact hg
  · exact hf
  · rw [not_or] at h1
    right; right
    rcases hf with hf | hf | hf
    · exact absurd hf h2
    · exact absurd hf h1.1
    rcases hg with hg | hg | hg
    · exact absurd hg h3
    · exact absurd hg h1.2
    exact Pure.or hf hg

/-- Push negations inward and simplify constants; `nrm false f` normalizes `¬f`. -/
def nrm : Bool → Fml → Fml
  | true, .bot => bot
  | false, .bot => top
  | true, .var v => var v
  | false, .var v => neg (var v)
  | b, .neg f => nrm (!b) f
  | true, .and f g => mkAnd (nrm true f) (nrm true g)
  | false, .and f g => mkOr (nrm false f) (nrm false g)
  | true, .or f g => mkOr (nrm true f) (nrm true g)
  | false, .or f g => mkAnd (nrm false f) (nrm false g)

theorem eval_nrm (a : ℕ → Bool) : ∀ (b : Bool) (f : Fml), (nrm b f).eval a = (f.eval a == b)
  | true, .bot => rfl
  | false, .bot => rfl
  | true, .var v => by simp [nrm]
  | false, .var v => by simp [nrm]
  | b, .neg f => by
      simp only [nrm, eval_neg, eval_nrm a (!b) f]
      generalize f.eval a = x
      cases b <;> cases x <;> rfl
  | true, .and f g => by
      simp only [nrm, eval_mkAnd, eval_and, eval_nrm a true f, eval_nrm a true g]
      generalize f.eval a = x; generalize g.eval a = y
      cases x <;> cases y <;> rfl
  | false, .and f g => by
      simp only [nrm, eval_mkOr, eval_and, eval_nrm a false f, eval_nrm a false g]
      generalize f.eval a = x; generalize g.eval a = y
      cases x <;> cases y <;> rfl
  | true, .or f g => by
      simp only [nrm, eval_mkOr, eval_or, eval_nrm a true f, eval_nrm a true g]
      generalize f.eval a = x; generalize g.eval a = y
      cases x <;> cases y <;> rfl
  | false, .or f g => by
      simp only [nrm, eval_mkAnd, eval_or, eval_nrm a false f, eval_nrm a false g]
      generalize f.eval a = x; generalize g.eval a = y
      cases x <;> cases y <;> rfl

theorem size_nrm_le : ∀ (b : Bool) (f : Fml), (nrm b f).size ≤ f.size
  | true, .bot => le_rfl
  | false, .bot => le_rfl
  | true, .var v => le_rfl
  | false, .var v => le_rfl
  | b, .neg f => by simp only [nrm, size_neg]; exact size_nrm_le (!b) f
  | true, .and f g => by
      have := size_mkAnd_le (nrm true f) (nrm true g)
      have := size_nrm_le true f; have := size_nrm_le true g
      simp only [nrm, size_and]; omega
  | false, .and f g => by
      have := size_mkOr_le (nrm false f) (nrm false g)
      have := size_nrm_le false f; have := size_nrm_le false g
      simp only [nrm, size_and]; omega
  | true, .or f g => by
      have := size_mkOr_le (nrm true f) (nrm true g)
      have := size_nrm_le true f; have := size_nrm_le true g
      simp only [nrm, size_or]; omega
  | false, .or f g => by
      have := size_mkAnd_le (nrm false f) (nrm false g)
      have := size_nrm_le false f; have := size_nrm_le false g
      simp only [nrm, size_or]; omega

theorem vars_nrm_sub : ∀ (b : Bool) (f : Fml), (nrm b f).vars ⊆ f.vars
  | true, .bot => subset_rfl
  | false, .bot => by simp [nrm]
  | true, .var v => subset_rfl
  | false, .var v => by simp [nrm]
  | b, .neg f => by simp only [nrm, vars_neg]; exact vars_nrm_sub (!b) f
  | true, .and f g => (vars_mkAnd_sub _ _).trans
      (Finset.union_subset_union (vars_nrm_sub true f) (vars_nrm_sub true g))
  | false, .and f g => (vars_mkOr_sub _ _).trans
      (Finset.union_subset_union (vars_nrm_sub false f) (vars_nrm_sub false g))
  | true, .or f g => (vars_mkOr_sub _ _).trans
      (Finset.union_subset_union (vars_nrm_sub true f) (vars_nrm_sub true g))
  | false, .or f g => (vars_mkAnd_sub _ _).trans
      (Finset.union_subset_union (vars_nrm_sub false f) (vars_nrm_sub false g))

theorem good_nrm : ∀ (b : Bool) (f : Fml), Good (nrm b f)
  | true, .bot => Or.inl rfl
  | false, .bot => Or.inr (Or.inl rfl)
  | true, .var v => Or.inr (Or.inr (Pure.var v))
  | false, .var v => Or.inr (Or.inr (Pure.negVar v))
  | b, .neg f => by simp only [nrm]; exact good_nrm (!b) f
  | true, .and f g => good_mkAnd (good_nrm true f) (good_nrm true g)
  | false, .and f g => good_mkOr (good_nrm false f) (good_nrm false g)
  | true, .or f g => good_mkOr (good_nrm true f) (good_nrm true g)
  | false, .or f g => good_mkAnd (good_nrm false f) (good_nrm false g)

/-! ### Simplifying clause lists -/

/-- Substitute truth values into a clause list and simplify: drop the clauses with a true literal,
and drop the false literals. -/
def cnfSubst (σ : ℕ → Option Bool) (C : List (List Lit)) : List (List Lit) :=
  (C.filter fun c => !c.any fun l => decide (σ l.1 = some l.2)).map
    (List.filter fun l => decide (σ l.1 = none))

theorem eval_cnfSubst (σ : ℕ → Option Bool) (C : List (List Lit)) (a : ℕ → Bool) :
    (cnfFml (cnfSubst σ C)).eval a = (cnfFml C).eval (fun v => (σ v).getD (a v)) := by
  rw [Bool.eq_iff_iff, eval_cnfFml, eval_cnfFml]
  simp only [cnfSubst, List.mem_map, List.mem_filter, forall_exists_index, and_imp, CSat]
  constructor
  · intro h c hc
    by_cases hx : ∃ l ∈ c, σ l.1 = some l.2
    · obtain ⟨l, hl, hσ⟩ := hx
      exact ⟨l, hl, by simp [hσ]⟩
    · simp only [not_exists, not_and] at hx
      obtain ⟨l, hl, hal⟩ := h _ c hc (by simpa using hx) rfl
      rw [List.mem_filter] at hl
      have hn : σ l.1 = none := by simpa using hl.2
      exact ⟨l, hl.1, by simp [hn, hal]⟩
  · rintro h _ c hc hnot rfl
    have hnot' : ∀ l ∈ c, σ l.1 ≠ some l.2 := by simpa using hnot
    obtain ⟨l, hl, hal⟩ := h c hc
    cases hσ : σ l.1 with
    | none =>
      refine ⟨l, List.mem_filter.2 ⟨hl, by simp [hσ]⟩, ?_⟩
      simpa [hσ] using hal
    | some b =>
      simp only [hσ, Option.getD_some] at hal
      exact absurd (hσ.trans (congrArg some hal)) (hnot' l hl)

theorem lits_cnfSubst_le (σ : ℕ → Option Bool) (C : List (List Lit)) :
    lits (cnfSubst σ C) ≤ lits C := by
  unfold cnfSubst
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [List.filter_cons]
    have hle : (c.filter fun l => decide (σ l.1 = none)).length ≤ c.length :=
      List.length_filter_le _ _
    split
    · simp only [List.map_cons, lits_cons] at ih ⊢; omega
    · simp only [lits_cons]; omega

theorem mem_vars_cnfSubst {σ : ℕ → Option Bool} {C : List (List Lit)} {v : ℕ}
    (h : v ∈ (cnfFml (cnfSubst σ C)).vars) : v ∈ (cnfFml C).vars ∧ σ v = none := by
  rw [mem_vars_cnfFml] at h ⊢
  obtain ⟨_, hc, l, hl, rfl⟩ := h
  simp only [cnfSubst, List.mem_map, List.mem_filter] at hc
  obtain ⟨c, ⟨hc, -⟩, rfl⟩ := hc
  rw [List.mem_filter] at hl
  exact ⟨⟨c, hc, l, hl.1, rfl⟩, by simpa using hl.2⟩

/-- A clause list with an empty clause becomes `[[]]`, that is `⊥`. -/
def cnfNorm (C : List (List Lit)) : List (List Lit) := if [] ∈ C then [[]] else C

theorem eval_cnfNorm (C : List (List Lit)) (a : ℕ → Bool) :
    (cnfFml (cnfNorm C)).eval a = (cnfFml C).eval a := by
  unfold cnfNorm
  split_ifs with h
  · rw [Bool.eq_iff_iff, eval_cnfFml, eval_cnfFml]
    constructor
    · intro h'
      obtain ⟨l, hl, -⟩ := h' [] (by simp)
      simp at hl
    · intro h'
      obtain ⟨l, hl, -⟩ := h' [] h
      simp at hl
  · rfl

theorem lits_cnfNorm_le (C : List (List Lit)) : lits (cnfNorm C) ≤ lits C := by
  unfold cnfNorm; split_ifs <;> simp

theorem mem_vars_cnfNorm {C : List (List Lit)} {v : ℕ} (h : v ∈ (cnfFml (cnfNorm C)).vars) :
    v ∈ (cnfFml C).vars := by
  unfold cnfNorm at h
  split_ifs at h
  · simp [cnfFml, clauseFml] at h
  · exact h

theorem nodes_clauseFml_le : ∀ c : List Lit, c ≠ [] → (clauseFml c).nodes + 1 ≤ 3 * c.length
  | [], h => absurd rfl h
  | [l], _ => by have := Lit.nodes_fml_le l; simp [clauseFml]; omega
  | l :: l' :: ls, _ => by
      have h1 := Lit.nodes_fml_le l
      have h2 := nodes_clauseFml_le (l' :: ls) (List.cons_ne_nil _ _)
      simp only [clauseFml, nodes_or, List.length_cons] at h2 ⊢
      omega

theorem nodes_cnfFml_le_aux : ∀ C : List (List Lit), C ≠ [] → [] ∉ C →
    (cnfFml C).nodes + 1 ≤ 3 * lits C
  | [], h, _ => absurd rfl h
  | [c], _, hC => by
      have := nodes_clauseFml_le c (fun h => hC (by simp [h]))
      simpa [cnfFml] using this
  | c :: c' :: cs, _, hC => by
      have h1 := nodes_clauseFml_le c (fun h => hC (by simp [h]))
      have h2 := nodes_cnfFml_le_aux (c' :: cs) (List.cons_ne_nil _ _)
        (fun h => hC (List.mem_cons_of_mem _ h))
      simp only [cnfFml, nodes_and, lits_cons] at h2 ⊢
      omega

theorem nodes_cnfNorm_le (C : List (List Lit)) :
    (cnfFml (cnfNorm C)).nodes ≤ 3 * lits (cnfNorm C) + 2 := by
  unfold cnfNorm
  split_ifs with h
  · simp [cnfFml, clauseFml]
  · rcases C with _ | ⟨c, C⟩
    · simp [cnfFml]
    · have := nodes_cnfFml_le_aux (c :: C) (List.cons_ne_nil _ _) h
      omega

/-! ### Restriction to the input vocabulary -/

/-- `a` on `V`, `c` outside `V`. -/
def mix (V : Finset ℕ) (a c : ℕ → Bool) : ℕ → Bool := fun v => if v ∈ V then a v else c v

/-- Fix the symbols outside `V` to their values under `c`. -/
def outside (V : Finset ℕ) (c : ℕ → Bool) : ℕ → Option Bool :=
  fun v => if v ∈ V then none else some (c v)

theorem getD_outside (V : Finset ℕ) (a c : ℕ → Bool) :
    (fun v => (outside V c v).getD (a v)) = mix V a c := by
  funext v; by_cases hv : v ∈ V <;> simp [outside, mix, hv]

theorem eq_none_outside {V : Finset ℕ} {c : ℕ → Bool} {v : ℕ} (h : outside V c v = none) :
    v ∈ V := by
  by_contra hv; simp [outside, hv] at h

/-- Replacing the components of a feasible triple by formulas that agree with them after the
symbols outside `V ⊇` the input vocabulary are fixed to their values in a model `c` of `E'`
preserves feasibility. -/
theorem feasible_transfer {π : Problem} {I : Inst} {t t' : Triple} {V : Finset ℕ}
    (hV : I.vars ⊆ V) {c : ℕ → Bool} (hc : I.s.Sat → t.E'.eval c = true)
    (h1 : ∀ a, t'.θ.eval a = t.θ.eval (mix V a c))
    (h2 : ∀ a, t'.θ'.eval a = t.θ'.eval (mix V a c))
    (h3 : ∀ a, t'.χ.eval a = t.χ.eval (mix V a c)) (hF : Feasible π I t) :
    Feasible π I t' := by
  have hg : ∀ g : Fml, g.vars ⊆ V → ∀ a, g.eval (mix V a c) = g.eval a :=
    fun g hg a => eval_congr (fun v hv => by simp [mix, hg hv])
  have hE : ∀ a, t'.E.eval a = t.E.eval (mix V a c) := fun a => by
    simp only [Triple.E, eval_and, h1, h3]
  have hE' : ∀ a, t'.E'.eval a = t.E'.eval (mix V a c) := fun a => by
    simp only [Triple.E', eval_and, h2, h3]
  have hs := hg I.s (I.vars_s_sub.trans hV)
  have hA := hg I.A (I.vars_A_sub.trans hV)
  have hB := hg I.B (I.vars_B_sub.trans hV)
  obtain ⟨hsE, hEA, hE'B, hsat, hdiff⟩ := hF
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, ⟨fun hs' => ?_, fun hs' => ?_⟩,
    fun hd a ha => ?_⟩
  · rw [hE]; exact hsE _ (by rw [hs]; exact ha)
  · rw [← hA]; exact hEA _ (by rw [← hE]; exact ha)
  · rw [← hB]; exact hE'B _ (by rw [← hE']; exact ha)
  · obtain ⟨a, ha⟩ := hs'
    exact hsat.1 ⟨_, by rw [← hE']; exact ha⟩
  · refine ⟨c, ?_⟩
    rw [hE']
    have : mix V c c = c := by funext v; simp [mix]
    rw [this]; exact hc hs'
  · rw [← hs]; exact hdiff hd _ (by rw [← hE]; exact ha)

/-- A model of `E'` when `s` is satisfiable. -/
theorem exists_model_E' {π : Problem} {I : Inst} {t : Triple} (hF : Feasible π I t) :
    ∃ c : ℕ → Bool, I.s.Sat → t.E'.eval c = true := by
  by_cases hs : I.s.Sat
  · obtain ⟨c, hc⟩ := hF.2.2.2.1.2 hs
    exact ⟨c, fun _ => hc⟩
  · exact ⟨fun _ => false, fun h => absurd h hs⟩

/-- Restrict and normalize a triple of arbitrary formulas. -/
def restrictArb (V : Finset ℕ) (c : ℕ → Bool) (t : Triple) : Triple :=
  ⟨nrm true (t.θ.subst (outside V c)), nrm true (t.θ'.subst (outside V c)),
    nrm true (t.χ.subst (outside V c))⟩

theorem eval_restrict_comp (V : Finset ℕ) (c : ℕ → Bool) (f : Fml) (a : ℕ → Bool) :
    (nrm true (f.subst (outside V c))).eval a = f.eval (mix V a c) := by
  rw [eval_nrm, eval_subst, getD_outside]; simp

theorem restrict_comp_bounds (V : Finset ℕ) (c : ℕ → Bool) (f : Fml) :
    (nrm true (f.subst (outside V c))).size ≤ f.size ∧
      (nrm true (f.subst (outside V c))).vars ⊆ V ∧
      (nrm true (f.subst (outside V c))).nodes ≤
        3 * (nrm true (f.subst (outside V c))).size + 2 :=
  ⟨(size_nrm_le _ _).trans (size_subst_le _ _),
    fun _ hv => eq_none_outside (mem_vars_subst (vars_nrm_sub _ _ hv)).2,
    (good_nrm _ _).nodes_le⟩

/-- From a feasible triple, a feasible triple over the input vocabulary of no larger cost whose
representation is linear in its cost. -/
theorem small_arb {π : Problem} {I : Inst} {t : Triple} (hF : Feasible π I t) :
    ∃ t' : Triple, Feasible π I t' ∧ t'.cost ≤ t.cost ∧ t'.vars ⊆ I.vars ∧
      t'.nodes ≤ 3 * t'.cost + 6 := by
  obtain ⟨c, hc⟩ := exists_model_E' hF
  refine ⟨restrictArb I.vars c t, feasible_transfer subset_rfl hc
    (eval_restrict_comp _ _ _) (eval_restrict_comp _ _ _) (eval_restrict_comp _ _ _) hF, ?_⟩
  obtain ⟨a1, b1, c1⟩ := restrict_comp_bounds I.vars c t.θ
  obtain ⟨a2, b2, c2⟩ := restrict_comp_bounds I.vars c t.θ'
  obtain ⟨a3, b3, c3⟩ := restrict_comp_bounds I.vars c t.χ
  refine ⟨?_, ?_, ?_⟩
  · simp only [Triple.cost, restrictArb]; omega
  · simp only [Triple.vars, restrictArb]
    exact Finset.union_subset (Finset.union_subset b1 b2) b3
  · simp only [Triple.nodes, Triple.cost, restrictArb]; omega

/-- Restrict and normalize a clause list. -/
def restrictCNF (V : Finset ℕ) (c : ℕ → Bool) (C : List (List Lit)) : List (List Lit) :=
  cnfNorm (cnfSubst (outside V c) C)

theorem eval_restrictCNF (V : Finset ℕ) (c : ℕ → Bool) (C : List (List Lit)) (a : ℕ → Bool) :
    (cnfFml (restrictCNF V c C)).eval a = (cnfFml C).eval (mix V a c) := by
  rw [restrictCNF, eval_cnfNorm, eval_cnfSubst, getD_outside]

theorem restrictCNF_bounds (V : Finset ℕ) (c : ℕ → Bool) (C : List (List Lit)) :
    (cnfFml (restrictCNF V c C)).size ≤ (cnfFml C).size ∧
      (cnfFml (restrictCNF V c C)).vars ⊆ V ∧
      (cnfFml (restrictCNF V c C)).nodes ≤ 3 * (cnfFml (restrictCNF V c C)).size + 2 := by
  refine ⟨?_, fun v hv => eq_none_outside (mem_vars_cnfSubst (mem_vars_cnfNorm hv)).2, ?_⟩
  · rw [size_cnfFml, size_cnfFml]
    exact (lits_cnfNorm_le _).trans (lits_cnfSubst_le _ _)
  · rw [size_cnfFml]; exact nodes_cnfNorm_le _

/-- The CNF version of `small_arb`. -/
theorem small_cnf {π : Problem} {I : Inst} {t : Triple} (hO : t.In IsCNF)
    (hF : Feasible π I t) :
    ∃ t' : Triple, t'.In IsCNF ∧ Feasible π I t' ∧ t'.cost ≤ t.cost ∧ t'.vars ⊆ I.vars ∧
      t'.nodes ≤ 3 * t'.cost + 6 := by
  obtain ⟨c, hc⟩ := exists_model_E' hF
  obtain ⟨⟨C₁, h₁⟩, ⟨C₂, h₂⟩, ⟨C₃, h₃⟩⟩ := hO
  let t' : Triple := ⟨cnfFml (restrictCNF I.vars c C₁), cnfFml (restrictCNF I.vars c C₂),
    cnfFml (restrictCNF I.vars c C₃)⟩
  refine ⟨t', ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩, feasible_transfer subset_rfl hc
    (fun a => by rw [← h₁]; exact eval_restrictCNF _ _ _ _)
    (fun a => by rw [← h₂]; exact eval_restrictCNF _ _ _ _)
    (fun a => by rw [← h₃]; exact eval_restrictCNF _ _ _ _) hF, ?_⟩
  obtain ⟨a1, b1, c1⟩ := restrictCNF_bounds I.vars c C₁
  obtain ⟨a2, b2, c2⟩ := restrictCNF_bounds I.vars c C₂
  obtain ⟨a3, b3, c3⟩ := restrictCNF_bounds I.vars c C₃
  rw [h₁] at a1; rw [h₂] at a2; rw [h₃] at a3
  refine ⟨?_, ?_, ?_⟩
  · simp only [Triple.cost, t']; omega
  · simp only [Triple.vars, t']
    exact Finset.union_subset (Finset.union_subset b1 b2) b3
  · simp only [Triple.nodes, Triple.cost, t']; omega

/-! ### The triples `(⊥, ⊥, ⊤)` and `(s, T, ⊤)` -/

/-- `(⊥, ⊥, ⊤)`. -/
def botTriple : Triple := ⟨cnfFml [[]], cnfFml [[]], cnfFml []⟩

theorem botTriple_in : botTriple.In IsCNF := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem botTriple_cost : botTriple.cost = 0 := rfl

/-- If `s` is inconsistent, `(⊥, ⊥, ⊤)` is feasible. -/
theorem feasible_botTriple {π : Problem} {I : Inst} (hs : ¬ I.s.Sat) : Feasible π I botTriple := by
  have hE : ∀ a, botTriple.E.eval a = false := fun a => by
    simp [botTriple, Triple.E, cnfFml, clauseFml]
  have hE' : ∀ a, botTriple.E'.eval a = false := fun a => by
    simp [botTriple, Triple.E', cnfFml, clauseFml]
  refine ⟨fun a ha => absurd ⟨a, ha⟩ hs, fun a ha => by rw [hE] at ha; exact absurd ha (by simp),
    fun a ha => by rw [hE'] at ha; exact absurd ha (by simp), ⟨fun ⟨a, ha⟩ => ?_, fun h => absurd h hs⟩,
    fun _ a ha => by rw [hE] at ha; exact absurd ha (by simp)⟩
  rw [hE'] at ha; exact absurd ha (by simp)

/-- The unit clauses of a term. -/
def units (T : List Lit) : List (List Lit) := T.map fun l => [l]

theorem eval_units (T : List Lit) (a : ℕ → Bool) :
    (cnfFml (units T)).eval a = true ↔ TSat a T := by
  rw [eval_cnfFml]
  constructor
  · intro h l hl
    obtain ⟨l', hl', he⟩ := h [l] (List.mem_map.2 ⟨l, hl, rfl⟩)
    rw [List.mem_singleton] at hl'
    rw [← hl']; exact he
  · intro h c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
    exact ⟨l, List.mem_singleton.2 rfl, h l hl⟩

theorem lits_units (T : List Lit) : lits (units T) = T.length := by
  induction T with
  | nil => rfl
  | cons l T ih =>
    simp only [units, List.map_cons, lits_cons, List.length_cons, List.length_nil] at ih ⊢
    rw [ih]; omega

/-- `(θs, T, ⊤)` with `T` fixing `b` on `V`. -/
def wTriple (θs : Fml) (V : List ℕ) (b : ℕ → Bool) : Triple :=
  ⟨θs, cnfFml (units (fixTerm V b)), cnfFml []⟩

theorem wTriple_cost (θs : Fml) (V : List ℕ) (b : ℕ → Bool) :
    (wTriple θs V b).cost = θs.size + V.length := by
  simp [wTriple, Triple.cost, size_cnfFml, lits_units, fixTerm]

/-- If `s` is satisfiable, `s ⊨ A`, `b` is a model of `B` and `V` contains the symbols of `B`, then
`(θs, T, ⊤)` is feasible for every `θs ≡ s`. -/
theorem feasible_wTriple {π : Problem} {I : Inst} {θs : Fml} {V : List ℕ} {b : ℕ → Bool}
    (hθ : Equiv θs I.s) (hsA : Entails I.s I.A) (hssat : I.s.Sat) (hb : I.B.eval b = true)
    (hV : ∀ v ∈ I.B.vars, v ∈ V) : Feasible π I (wTriple θs V b) := by
  have hE : ∀ a, (wTriple θs V b).E.eval a = I.s.eval a := fun a => by
    simp [wTriple, Triple.E, cnfFml, hθ a]
  have hE' : ∀ a, (wTriple θs V b).E'.eval a = true ↔ ∀ v ∈ V, a v = b v := fun a => by
    simp only [wTriple, Triple.E', eval_and, Bool.and_eq_true, eval_units, tsat_fixTerm]
    simp [cnfFml]
  refine ⟨fun a ha => by rw [hE]; exact ha, fun a ha => hsA a (by rw [← hE]; exact ha),
    fun a ha => ?_, ⟨fun _ => hssat, fun _ => ⟨b, (hE' b).2 fun _ _ => rfl⟩⟩,
    fun _ a ha => by rw [← hE]; exact ha⟩
  rw [hE'] at ha
  rw [eval_congr (fun v hv => ha v (hV v hv))]
  exact hb

/-- Feasibility with a satisfiable `s` gives `s ⊨ A` and a model of `B`. -/
theorem sA_and_B_of_feasible {π : Problem} {I : Inst} {t : Triple} (hF : Feasible π I t)
    (hs : I.s.Sat) : Entails I.s I.A ∧ ∃ b, I.B.eval b = true := by
  obtain ⟨hsE, hEA, hE'B, hsat, -⟩ := hF
  obtain ⟨b, hb⟩ := hsat.2 hs
  exact ⟨hsE.trans hEA, b, hE'B b hb⟩

/-! ### Canonical CNF -/

/-- The canonical CNF of `G` over the list `V`: one clause excluding each falsifying assignment. -/
def canonCNF (G : Fml) (V : List ℕ) : List (List Lit) :=
  ((assigns V).filter fun β => !G.eval β).map fun β => V.map fun v => (v, !β v)

theorem eval_canonCNF {G : Fml} {V : List ℕ} (hV : ∀ v ∈ G.vars, v ∈ V) (a : ℕ → Bool) :
    (cnfFml (canonCNF G V)).eval a = G.eval a := by
  rw [Bool.eq_iff_iff, eval_cnfFml]
  simp only [canonCNF, List.mem_map, List.mem_filter, forall_exists_index, and_imp, CSat]
  constructor
  · intro h
    by_contra hG
    simp only [Bool.not_eq_true] at hG
    have hβ : G.eval (restr V a) = false := by
      rw [eval_congr (fun v hv => (show restr V a v = a v by simp [restr, hV v hv]))]
      exact hG
    obtain ⟨l, hl, hal⟩ := h _ (restr V a) (restr_mem_assigns V a) (by simp [hβ]) rfl
    simp only [List.mem_map] at hl
    obtain ⟨v, hv, rfl⟩ := hl
    simp [restr, hv] at hal
  · rintro ha _ β - hβ rfl
    by_contra hno
    simp only [List.mem_map, not_exists, not_and] at hno
    have hagree : ∀ v ∈ V, a v = β v := fun v hv => by
      have := hno (v, !β v) ⟨v, hv, rfl⟩
      cases h1 : a v <;> cases h2 : β v <;> simp_all
    have : G.eval β = true := by
      rw [← eval_congr (fun v hv => hagree v (hV v hv))]; exact ha
    simp [this] at hβ

theorem lits_canonCNF (G : Fml) (V : List ℕ) : lits (canonCNF G V) ≤ V.length * 2 ^ V.length := by
  have h1 : lits (canonCNF G V) = ((assigns V).filter fun β => !G.eval β).length * V.length := by
    simp only [lits, canonCNF, List.map_map]
    have : (List.length ∘ fun β : ℕ → Bool => V.map fun v => (v, !β v)) = fun _ => V.length := by
      funext β; simp
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul]
  have h2 := List.length_filter_le (fun β => !G.eval β) (assigns V)
  rw [length_assigns] at h2
  rw [h1, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ h2

/-- The clause lists of a list of CNF formulas, concatenated: a CNF for `⋀S` of the same size. -/
theorem exists_cnf_conj : ∀ {S : List Fml}, (∀ f ∈ S, IsCNF f) →
    ∃ C, (∀ a, (cnfFml C).eval a = (conj S).eval a) ∧ lits C = (conj S).size
  | [], _ => ⟨[], fun _ => rfl, rfl⟩
  | f :: S, hS => by
      obtain ⟨Cf, rfl⟩ := hS f (by simp)
      obtain ⟨C, hC, hl⟩ := exists_cnf_conj (S := S) (fun g hg => hS g (by simp [hg]))
      refine ⟨Cf ++ C, fun a => ?_, ?_⟩
      · rw [Bool.eq_iff_iff, eval_cnfFml, eval_conj]
        simp only [List.mem_append, List.mem_cons, forall_eq_or_imp]
        rw [eval_cnfFml, ← eval_conj, ← hC, eval_cnfFml]
        constructor
        · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
        · rintro ⟨h1, h2⟩ c (hc | hc)
          · exact h1 c hc
          · exact h2 c hc
      · rw [lits_append, hl, size_conj, size_conj]
        simp [size_cnfFml]

/-! ### The witness bounds -/

theorem size_le_nodes (f : Fml) : f.size ≤ f.nodes := by
  induction f with
  | bot => simp
  | var v => simp
  | neg f ih => simp only [size_neg, nodes_neg]; omega
  | and f g ihf ihg => simp only [size_and, nodes_and]; omega
  | or f g ihf ihg => simp only [size_or, nodes_or]; omega

/-- **Theorem `exp:thm:main`, first row, upper bound (unary or binary `k`).** With arbitrary
inputs and outputs, a feasible triple of cost at most `k` exists exactly when one exists of cost at
most `min k (size s + n)`, over the input symbols, with representation of length at most
`3 · cost + 6`. Here `n` is the number of input symbols. -/
theorem upper_arb (π : Problem) (I : Inst) (k : ℕ) :
    Yes Arb π I k ↔ ∃ t : Triple, Feasible π I t ∧ t.cost ≤ min k (I.s.size + I.vars.card) ∧
      t.vars ⊆ I.vars ∧ t.nodes ≤ 3 * t.cost + 6 := by
  constructor
  · rintro ⟨t₀, -, hF₀, hk⟩
    obtain ⟨t₁, hF₁, hc₁⟩ : ∃ t₁, Feasible π I t₁ ∧ t₁.cost ≤ min k (I.s.size + I.vars.card) := by
      by_cases hs : I.s.Sat
      · by_cases hle : t₀.cost ≤ I.s.size + I.vars.card
        · exact ⟨t₀, hF₀, le_min hk hle⟩
        · obtain ⟨hsA, b, hb⟩ := sA_and_B_of_feasible hF₀ hs
          refine ⟨wTriple I.s I.vars.toList b, feasible_wTriple (fun _ => rfl) hsA hs hb
            (fun v hv => by simpa using I.vars_B_sub hv), ?_⟩
          rw [wTriple_cost, Finset.length_toList]
          omega
      · exact ⟨botTriple, feasible_botTriple hs, by simp [botTriple_cost]⟩
    obtain ⟨t₂, hF₂, hc₂, hv₂, hn₂⟩ := small_arb hF₁
    exact ⟨t₂, hF₂, hc₂.trans hc₁, hv₂, hn₂⟩
  · rintro ⟨t, hF, hk, -, -⟩
    exact ⟨t, ⟨trivial, trivial, trivial⟩, hF, hk.trans (min_le_left _ _)⟩

/-- **Theorem `exp:thm:main`, second row, upper bound (unary or binary `k`).** With CNF outputs
and with the formulas of `S` in CNF, a feasible triple of cost at most `k` exists exactly when a
CNF one exists of cost at most `min k (size s + n)`, over the input symbols, with representation
of length at most `3 · cost + 6`. -/
theorem upper_cnf_cnf (π : Problem) (I : Inst) (hS : ∀ f ∈ I.S, IsCNF f) (k : ℕ) :
    Yes IsCNF π I k ↔ ∃ t : Triple, t.In IsCNF ∧ Feasible π I t ∧
      t.cost ≤ min k (I.s.size + I.vars.card) ∧ t.vars ⊆ I.vars ∧ t.nodes ≤ 3 * t.cost + 6 := by
  constructor
  · rintro ⟨t₀, hO₀, hF₀, hk⟩
    obtain ⟨t₁, hO₁, hF₁, hc₁⟩ : ∃ t₁, t₁.In IsCNF ∧ Feasible π I t₁ ∧
        t₁.cost ≤ min k (I.s.size + I.vars.card) := by
      by_cases hs : I.s.Sat
      · by_cases hle : t₀.cost ≤ I.s.size + I.vars.card
        · exact ⟨t₀, hO₀, hF₀, le_min hk hle⟩
        · obtain ⟨hsA, b, hb⟩ := sA_and_B_of_feasible hF₀ hs
          obtain ⟨C, hC, hl⟩ := exists_cnf_conj hS
          have hl' : lits C = I.s.size := hl
          refine ⟨wTriple (cnfFml C) I.vars.toList b, ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩,
            feasible_wTriple hC hsA hs hb (fun v hv => by simpa using I.vars_B_sub hv), ?_⟩
          rw [wTriple_cost, Finset.length_toList, size_cnfFml, hl']
          exact le_min (by omega) le_rfl
      · exact ⟨botTriple, botTriple_in, feasible_botTriple hs, by simp [botTriple_cost]⟩
    obtain ⟨t₂, hO₂, hF₂, hc₂, hv₂, hn₂⟩ := small_cnf hO₁ hF₁
    exact ⟨t₂, hO₂, hF₂, hc₂.trans hc₁, hv₂, hn₂⟩
  · rintro ⟨t, hO, hF, hk, -, -⟩
    exact ⟨t, hO, hF, hk.trans (min_le_left _ _)⟩

/-- **Theorem `exp:thm:main`, third and fourth rows, upper bound.** With arbitrary inputs and CNF
outputs, a feasible triple of cost at most `k` exists exactly when a CNF one exists of cost at most
`min k (n 2ⁿ + n)`, over the input symbols, with representation of length at most `3 · cost + 6`.
For unary `k` the certificate is polynomial in the input and `k`; for binary `k` it is at most
exponential in the input. -/
theorem upper_arb_cnf (π : Problem) (I : Inst) (k : ℕ) :
    Yes IsCNF π I k ↔ ∃ t : Triple, t.In IsCNF ∧ Feasible π I t ∧
      t.cost ≤ min k (I.vars.card * 2 ^ I.vars.card + I.vars.card) ∧ t.vars ⊆ I.vars ∧
      t.nodes ≤ 3 * t.cost + 6 := by
  constructor
  · rintro ⟨t₀, hO₀, hF₀, hk⟩
    obtain ⟨t₁, hO₁, hF₁, hc₁⟩ : ∃ t₁, t₁.In IsCNF ∧ Feasible π I t₁ ∧
        t₁.cost ≤ min k (I.vars.card * 2 ^ I.vars.card + I.vars.card) := by
      by_cases hs : I.s.Sat
      · by_cases hle : t₀.cost ≤ I.vars.card * 2 ^ I.vars.card + I.vars.card
        · exact ⟨t₀, hO₀, hF₀, le_min hk hle⟩
        · obtain ⟨hsA, b, hb⟩ := sA_and_B_of_feasible hF₀ hs
          refine ⟨wTriple (cnfFml (canonCNF I.s I.vars.toList)) I.vars.toList b,
            ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩,
            feasible_wTriple (eval_canonCNF (fun v hv => by simpa using I.vars_s_sub hv)) hsA hs
              hb (fun v hv => by simpa using I.vars_B_sub hv), ?_⟩
          rw [wTriple_cost, Finset.length_toList, size_cnfFml]
          have := lits_canonCNF I.s I.vars.toList
          rw [Finset.length_toList] at this
          exact le_min (by omega) (by omega)
      · exact ⟨botTriple, botTriple_in, feasible_botTriple hs, by simp [botTriple_cost]⟩
    obtain ⟨t₂, hO₂, hF₂, hc₂, hv₂, hn₂⟩ := small_cnf hO₁ hF₁
    exact ⟨t₂, hO₂, hF₂, hc₂.trans hc₁, hv₂, hn₂⟩
  · rintro ⟨t, hO, hF, hk, -, -⟩
    exact ⟨t, hO, hF, hk.trans (min_le_left _ _)⟩

theorem sum_size_le_sum_nodes : ∀ S : List Fml, (S.map size).sum ≤ (S.map nodes).sum
  | [] => le_rfl
  | f :: S => by
      have := size_le_nodes f
      have := sum_size_le_sum_nodes S
      simp only [List.map_cons, List.sum_cons]; omega

theorem size_s_le_nodes (I : Inst) : I.s.size ≤ I.nodes := by
  have := sum_size_le_sum_nodes I.S
  rw [Inst.s, size_conj]; simp only [Inst.nodes]; omega

theorem card_vars_le_nodes (I : Inst) : I.vars.card ≤ I.nodes := by
  have hsub : I.vars.card ≤ I.s.vars.card + I.φ.vars.card + I.ψ.vars.card := by
    unfold Inst.vars
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have := card_vars_le_size I.s
  have := card_vars_le_size I.φ
  have := card_vars_le_size I.ψ
  have := size_le_nodes I.φ
  have := size_le_nodes I.ψ
  have := size_s_le_nodes I
  have := sum_size_le_sum_nodes I.S
  have hs : I.s.size = (I.S.map size).sum := by rw [Inst.s, size_conj]
  simp only [Inst.nodes] at *; omega

/-- The bound of `upper_arb` in terms of the length of the input: whatever the encoding of `k`,
the certificate has at most `6 · |I| + 6` nodes. -/
theorem upper_arb_nodes (π : Problem) (I : Inst) (k : ℕ) (h : Yes Arb π I k) :
    ∃ t : Triple, Feasible π I t ∧ t.cost ≤ k ∧ t.vars ⊆ I.vars ∧ t.nodes ≤ 6 * I.nodes + 6 := by
  obtain ⟨t, hF, hk, hv, hn⟩ := (upper_arb π I k).1 h
  refine ⟨t, hF, hk.trans (min_le_left _ _), hv, ?_⟩
  have := size_s_le_nodes I
  have := card_vars_le_nodes I
  have := min_le_right k (I.s.size + I.vars.card)
  omega

end CF

end OpenProblems
