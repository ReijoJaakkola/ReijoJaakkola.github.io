import OpenProblems.CF.Basic

/-!
# 013: the marker lemma

013 (`Counterfactual-Explanations-December-14-2026`), Lemma `exp:lem:marker`: let `p` be fresh
for `F`, let `s = p`, and suppose `p ⊨ A` and `B ≡ ¬p ∧ F`. For either problem the optimum is
`si F + 2`, for arbitrary outputs and for CNF outputs (`marker`, `marker_yes`). The hypothesis
`s = p` is used in the semantic form `s ≡ p`. The output class may be any class containing the
CNF formulas.

The proof follows the manuscript. A shortest implicant `T` gives the triple `(p, ¬p ∧ T, ⊤)`.
Conversely, a model `a` of `E'` has `a(p) = 0`; `E` is false at `a` and true after changing `p` to
`1`, so `E` has a positive occurrence of `p`, and `E'` has a negative one (`eval_update_of_occ`).
Fixing the other symbols of `E'` to their values at `a` gives an implicant of `F` with at most
`cost - 2` literals.

The file also contains the remark of the paragraph "Decision problem" that maximizing `size χ`
among minimum-cost triples does not change the threshold answer (`yes_iff_lexOpt`), the facts on
implicants used later (`implicant_filter`, `SI_vars_card`), and the worked example and the figure:
`si (q ∨ r) = 1` (`si_or_var`), so the marker instance of `q ∨ r` has optimum `3`
(`marker_example`).
-/

namespace OpenProblems

namespace CF

open Fml

/-! ### Implicants -/

/-- Literals on symbols that do not occur in `F` can be dropped from an implicant of `F`. -/
theorem implicant_filter {F : Fml} {T : List Lit} (hT : IsImplicant F T) (V : Finset ℕ)
    (hV : F.vars ⊆ V) : IsImplicant F (T.filter fun l => decide (l.1 ∈ V)) := by
  refine ⟨fun l hl l' hl' he => hT.1 l (List.mem_of_mem_filter hl) l'
    (List.mem_of_mem_filter hl') he, fun a ha => ?_⟩
  let a' : ℕ → Bool := fun v => if v ∈ V then a v else tval T v
  have h' : TSat a' T := by
    intro l hl
    by_cases hv : l.1 ∈ V
    · simp only [a', hv, ↓reduceIte]
      exact ha l (List.mem_filter.2 ⟨hl, by simp [hv]⟩)
    · simp only [a', hv, ↓reduceIte]
      exact tsat_tval hT.1 l hl
  have := hT.2 a' h'
  rwa [eval_congr (fun v hv => show a' v = a v by simp [a', hV hv])] at this

/-- A satisfiable formula on `n` symbols has an implicant of length `n`. -/
theorem SI_vars_card {F : Fml} (hF : F.Sat) : SI F F.vars.card := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨fixTerm F.vars.toList a, ⟨consistent_of_tsat (a := a) (tsat_fixTerm.2 fun _ _ => rfl),
    fun b hb => ?_⟩, by simp [fixTerm]⟩
  rw [tsat_fixTerm] at hb
  rw [eval_congr (fun v hv => hb v (by simpa using hv))]
  exact ha

theorem SI_mono {F : Fml} {h h' : ℕ} (hh : h ≤ h') (hF : SI F h) : SI F h' := by
  obtain ⟨T, hT, hl⟩ := hF
  exact ⟨T, hT, hl.trans hh⟩

theorem sat_of_SI {F : Fml} {h : ℕ} (hF : SI F h) : F.Sat := by
  obtain ⟨T, hT, -⟩ := hF
  exact ⟨tval T, hT.2 _ (tsat_tval hT.1)⟩

/-! ### The triple of a shortest implicant -/

/-- The triple `(p, ¬p ∧ T, ⊤)`, written with CNF formulas. -/
def markerTriple (p : ℕ) (T : List Lit) : Triple where
  θ := cnfFml [[(p, true)]]
  θ' := cnfFml ([(p, false)] :: T.map fun l => [l])
  χ := cnfFml []

theorem markerTriple_cost (p : ℕ) (T : List Lit) : (markerTriple p T).cost = T.length + 2 := by
  simp only [Triple.cost, markerTriple, size_cnfFml, lits_cons, lits_nil, List.length_cons,
    List.length_nil]
  have : lits (T.map fun l => [l]) = T.length := by
    induction T with
    | nil => rfl
    | cons l T ih =>
      simp only [List.map_cons, lits_cons, List.length_cons, List.length_nil, ih]
      omega
  rw [this]; omega

theorem markerTriple_in {O : Fml → Prop} (hO : ∀ C, O (cnfFml C)) (p : ℕ) (T : List Lit) :
    (markerTriple p T).In O := ⟨hO _, hO _, hO _⟩

theorem eval_markerTriple_E (p : ℕ) (T : List Lit) (a : ℕ → Bool) :
    (markerTriple p T).E.eval a = a p := by
  simp [Triple.E, markerTriple, cnfFml, clauseFml, Lit.fml]

theorem eval_markerTriple_E' (p : ℕ) (T : List Lit) (a : ℕ → Bool) :
    (markerTriple p T).E'.eval a = true ↔ a p = false ∧ TSat a T := by
  simp only [Triple.E', markerTriple, eval_and, Bool.and_eq_true, eval_cnfFml,
    List.mem_cons, List.mem_map, forall_eq_or_imp, CSat, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.not_mem_nil, false_implies,
    implies_true, and_true]
  simp [TSat]

/-! ### The marker lemma -/

section Marker

variable {I : Inst} {F : Fml} {p : ℕ}

/-- The two-sided bound of Lemma `exp:lem:marker`, at every threshold. -/
theorem marker_yes {O : Fml → Prop} (hO : ∀ C, O (cnfFml C)) (π : Problem)
    (hp : p ∉ F.vars) (hs : Equiv I.s (var p)) (hA : Entails (var p) I.A)
    (hB : Equiv I.B (and (neg (var p)) F)) (k : ℕ) :
    Yes O π I k ↔ 2 ≤ k ∧ SI F (k - 2) := by
  have hBv : ∀ a, I.B.eval a = true ↔ a p = false ∧ F.eval a = true := fun a => by
    rw [hB a]; simp
  have hsv : ∀ a, I.s.eval a = a p := fun a => by rw [hs a]; rfl
  have hssat : I.s.Sat := ⟨fun _ => true, by rw [hsv]⟩
  constructor
  · -- the lower bound: a feasible triple costs at least `si F + 2`
    rintro ⟨t, -, ⟨hsE, hEA, hE'B, hsat, -⟩, hk⟩
    obtain ⟨a, ha⟩ := hsat.2 hssat
    have hap : a p = false := ((hBv a).1 (hE'B a ha)).1
    have hEa : t.E.eval a = false := by
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      exact I.not_A_and_B a ⟨hEA a hc, hE'B a ha⟩
    have hupd : Function.update a p false = a := by
      funext v; by_cases hv : v = p
      · subst hv; simp [hap]
      · simp [Function.update_of_ne hv]
    have hE1 : t.E.eval (Function.update a p true) = true :=
      hsE _ (by rw [hsv]; simp)
    have hE'1 : t.E'.eval (Function.update a p true) = false := by
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      have := ((hBv _).1 (hE'B _ hc)).1
      simp at this
    -- a positive occurrence of `p` in `E` and a negative one in `E'`
    have hposE : t.E.occ p true ≠ 0 := by
      intro h0
      have := eval_update_of_occ (a := a) false t.E (by simpa using h0) (by simpa using hE1)
      rw [hupd, hEa] at this
      exact Bool.noConfusion this
    have hnegE' : t.E'.occ p false ≠ 0 := by
      intro h0
      have := eval_update_of_occ (a := a) true t.E' (by simpa using h0) (by rw [Bool.not_true, hupd]; exact ha)
      rw [hE'1] at this
      exact Bool.noConfusion this
    simp only [Triple.E, Triple.E', occ] at hposE hnegE'
    have h1 := size_eq_occ p true t.θ
    have h2 := size_eq_occ p true t.θ'
    have h3 := size_eq_occ p true t.χ
    simp only [Bool.not_true] at h1 h2 h3
    have hcost : t.θ'.sizeOff p + t.χ.sizeOff p + 2 ≤ t.cost := by
      simp only [Triple.cost]; omega
    -- the implicant fixing the other symbols of `E'`
    refine ⟨by omega, fixTerm (t.E'.vars.erase p).toList a,
      ⟨consistent_of_tsat (a := a) (tsat_fixTerm.2 fun _ _ => rfl), fun b hb => ?_⟩, ?_⟩
    · rw [tsat_fixTerm] at hb
      have hE'b : t.E'.eval (Function.update b p false) = true := by
        rw [eval_congr (b := a) (fun v hv => ?_)]
        · exact ha
        · by_cases hvp : v = p
          · subst hvp; simp [hap]
          · rw [Function.update_of_ne hvp]
            exact hb v (by simp [hvp, hv])
      have hF := ((hBv _).1 (hE'B _ hE'b)).2
      rwa [eval_congr (fun v hv => show Function.update b p false v = b v from
        Function.update_of_ne (fun h : v = p => hp (by rw [← h]; exact hv)) _ _)] at hF
    · have hc := card_erase_vars_le p t.E'
      simp only [Triple.E', vars_and, sizeOff] at hc
      simp only [fixTerm, List.length_map, Finset.length_toList, Triple.E', vars_and]
      omega
  · -- the upper bound: the triple `(p, ¬p ∧ T, ⊤)`
    rintro ⟨hk, T, hT, hlen⟩
    let T' := T.filter fun l => decide (l.1 ∈ F.vars)
    have hT' : IsImplicant F T' := implicant_filter hT F.vars subset_rfl
    have hT'p : ∀ l ∈ T', l.1 ≠ p := fun l hl h => by
      rw [List.mem_filter] at hl
      have h2 : l.1 ∈ F.vars := by simpa using hl.2
      rw [h] at h2
      exact hp h2
    refine ⟨markerTriple p T', markerTriple_in hO p T', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha
      rw [hsv] at ha
      rw [eval_markerTriple_E]; exact ha
    · intro a ha
      rw [eval_markerTriple_E] at ha
      exact hA a ha
    · intro a ha
      rw [eval_markerTriple_E'] at ha
      exact (hBv a).2 ⟨ha.1, hT'.2 a ha.2⟩
    · refine ⟨fun _ => hssat, fun _ => ⟨Function.update (tval T') p false, ?_⟩⟩
      rw [eval_markerTriple_E']
      refine ⟨by simp, fun l hl => ?_⟩
      rw [Function.update_of_ne (hT'p l hl)]
      exact tsat_tval hT'.1 l hl
    · intro _ a ha
      rw [eval_markerTriple_E] at ha
      rw [hsv]; exact ha
    · rw [markerTriple_cost]
      have : T'.length ≤ T.length := List.length_filter_le _ _
      omega

theorem enat_add_two_le_iff {x : ℕ∞} {k : ℕ} : x + 2 ≤ k ↔ 2 ≤ k ∧ x ≤ (k - 2 : ℕ) := by
  induction x using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [show (n : ℕ∞) + 2 = ((n + 2 : ℕ) : ℕ∞) by norm_cast, Nat.cast_le, Nat.cast_le]
    omega

/-- **Lemma `exp:lem:marker`.** Let `p` be fresh for `F`, `s ≡ p`, `p ⊨ A` and
`B ≡ ¬p ∧ F`. For either problem, and for every output class containing the CNF formulas (in
particular for arbitrary outputs and for CNF outputs), the optimum is `si F + 2`. Both sides are
`⊤` when `F` is unsatisfiable. -/
theorem marker {O : Fml → Prop} (hO : ∀ C, O (cnfFml C)) (π : Problem)
    (hp : p ∉ F.vars) (hs : Equiv I.s (var p)) (hA : Entails (var p) I.A)
    (hB : Equiv I.B (and (neg (var p)) F)) :
    opt O π I = si F + 2 := by
  refine enat_eq_of_le_iff fun k => ?_
  rw [opt_le_iff, marker_yes hO π hp hs hA hB k, enat_add_two_le_iff, si_le_iff]

end Marker

/-- The output class of all formulas contains the CNF formulas. -/
theorem arb_cnf (C : List (List Lit)) : Arb (cnfFml C) := trivial

/-- The class of CNF formulas contains the CNF formulas. -/
theorem isCNF_cnf (C : List (List Lit)) : IsCNF (cnfFml C) := ⟨C, rfl⟩

/-! ### The worked example and the figure -/

/-- The worked example (`q ∨ r`) and the figure (`p ∨ q`): a disjunction of two symbols has a
shortest implicant of length one. -/
theorem si_or_var (q r : ℕ) : si (or (var q) (var r)) = 1 := by
  refine enat_eq_of_le_iff fun k => ?_
  rw [si_le_iff]
  constructor
  · rintro ⟨T, hT, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hnil : T = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hk)
      subst hnil
      have := hT.2 (fun _ => false) (by simp [TSat])
      simp at this
    · exact_mod_cast hk0
  · intro hk
    have hk' : 1 ≤ k := by exact_mod_cast hk
    refine ⟨[(q, true)], ⟨by simp [Consistent], fun a ha => ?_⟩, by simpa using hk'⟩
    have := ha (q, true) (by simp)
    simp [this]

/-- The marker instance of `F`: `S = {p}`, `φ = p`, `ψ = ¬p ∧ F`. -/
def markerInst (p : ℕ) (F : Fml) : Inst := ⟨[var p], var p, and (neg (var p)) F⟩

theorem markerInst_s (p : ℕ) (F : Fml) : (markerInst p F).s = var p := rfl

theorem markerInst_A (p : ℕ) (F : Fml) : Equiv (markerInst p F).A (var p) := fun a => by
  cases h : a p <;> simp [markerInst, Inst.A, h]

theorem markerInst_B (p : ℕ) (F : Fml) :
    Equiv (markerInst p F).B (and (neg (var p)) F) := fun a => by
  cases h : a p <;> simp [markerInst, Inst.B, h]

/-- The marker instance satisfies the hypotheses of Lemma `exp:lem:marker`. -/
theorem opt_markerInst {O : Fml → Prop} (hO : ∀ C, O (cnfFml C)) (π : Problem) {p : ℕ}
    {F : Fml} (hp : p ∉ F.vars) : opt O π (markerInst p F) = si F + 2 :=
  marker hO π hp (fun _ => rfl) (markerInst_A p F).symm.entails (markerInst_B p F)

/-- The worked example: for `F = q ∨ r` and a fresh `p`, both problems have optimum `3`, for
arbitrary and for CNF outputs. -/
theorem marker_example {O : Fml → Prop} (hO : ∀ C, O (cnfFml C)) (π : Problem) {p q r : ℕ}
    (hq : p ≠ q) (hr : p ≠ r) : opt O π (markerInst p (or (var q) (var r))) = 3 := by
  rw [opt_markerInst hO π (by simp [hq, hr]), si_or_var]
  rfl

/-! ### Lexicographic optima -/

/-- A triple of minimum cost that maximizes `size χ` among the triples of minimum cost. -/
def LexOpt (O : Fml → Prop) (π : Problem) (I : Inst) (t : Triple) : Prop :=
  t.In O ∧ Feasible π I t ∧ (∀ t', t'.In O → Feasible π I t' → t.cost ≤ t'.cost) ∧
    ∀ t', t'.In O → Feasible π I t' → t'.cost = t.cost → t'.χ.size ≤ t.χ.size

/-- The remark of the paragraph "Decision problem": maximizing `size χ` among minimum-cost triples
preserves the minimum total cost, hence the threshold answer. -/
theorem yes_iff_lexOpt {O : Fml → Prop} {π : Problem} {I : Inst} {k : ℕ} :
    Yes O π I k ↔ ∃ t, LexOpt O π I t ∧ t.cost ≤ k := by
  classical
  constructor
  · rintro ⟨t₀, hO₀, hF₀, hk⟩
    have hex : ∃ c, ∃ t, t.In O ∧ Feasible π I t ∧ t.cost = c := ⟨_, t₀, hO₀, hF₀, rfl⟩
    obtain ⟨c, hc, hcmin⟩ : ∃ c, (∃ t, t.In O ∧ Feasible π I t ∧ t.cost = c) ∧
        ∀ t, t.In O → Feasible π I t → c ≤ t.cost :=
      ⟨Nat.find hex, Nat.find_spec hex, fun t hO hF => Nat.find_min' hex ⟨t, hO, hF, rfl⟩⟩
    have hex' : ∃ j, ∃ t, t.In O ∧ Feasible π I t ∧ t.cost = c ∧ t.χ.size + j = c := by
      obtain ⟨t, hO, hF, htc⟩ := hc
      exact ⟨c - t.χ.size, t, hO, hF, htc, by simp only [Triple.cost] at htc; omega⟩
    obtain ⟨j, ⟨t, hO, hF, htc, hj⟩, hjmin⟩ : ∃ j,
        (∃ t, t.In O ∧ Feasible π I t ∧ t.cost = c ∧ t.χ.size + j = c) ∧
          ∀ j', (∃ t, t.In O ∧ Feasible π I t ∧ t.cost = c ∧ t.χ.size + j' = c) → j ≤ j' :=
      ⟨Nat.find hex', Nat.find_spec hex', fun j' hj' => Nat.find_min' hex' hj'⟩
    refine ⟨t, ⟨hO, hF, fun t' hO' hF' => htc ▸ hcmin t' hO' hF', fun t' hO' hF' he => ?_⟩, ?_⟩
    · have h1 : t'.χ.size ≤ t'.cost := by simp only [Triple.cost]; omega
      have hle := hjmin (c - t'.χ.size) ⟨t', hO', hF', he.trans htc, by omega⟩
      omega
    · have := hcmin t₀ hO₀ hF₀
      omega
  · rintro ⟨t, ⟨hO, hF, -, -⟩, hk⟩
    exact ⟨t, hO, hF, hk⟩

end CF

end OpenProblems
