import OpenProblems.CF.Dnf

/-!
# 013: the last row of Theorem `exp:thm:main`

013 (`Counterfactual-Explanations-December-14-2026`), Section "Binary bounds with CNF outputs",
paragraph "Transfer to the two explanation problems": arbitrary input formulas, CNF output
formulas, budget in binary.

For a formula `G` that is false somewhere and a symbol `p` that does not occur in `G`, the input
`transInst p G` has `S = {p ∧ ¬G}`, `φ = p ∧ ¬G` and `ψ = ¬p`. Then `A ≡ s` and `B ≡ ¬p`
(`transInst_A`, `transInst_B`), and for both problems the optimum with CNF outputs is
`dnf G + 2` (`transfer_opt`, at every threshold `transfer_yes`):

* the triple `(p ∧ C, ¬p, ⊤)`, with `C` the CNF of `¬G` obtained from a minimum DNF of `G` by
  De Morgan duality (`negD`), is feasible and costs `dnf G + 2`;
* a feasible CNF triple `(C₁, C₂, C₃)` has a positive occurrence of `p` in `E = C₁ ∧ C₃` and a
  negative one in `E' = C₂ ∧ C₃`; setting `p = 1` in `C₁` and `C₃` (`cnfSubst`) gives a CNF for
  `¬G` with at most `cost - 2` literal occurrences, also when both occurrences lie in `C₃`; its
  De Morgan dual is a DNF for `G`.

The map `Succ.cnfRed` sends a succinct 3-CNF to `(transInst p G, K + 2)` with `(G, K)` from
Proposition `exp:prop:dnf` and a fresh `p`. It is correct for `m ≥ 1` and both problems
(`Succ.cnfRed_correct`) and has polynomial size (`Succ.cnfRed_size`). `G` is false at the point
with the sentinel in all blocks (`Succ.Gf_sentinel`). The witness bound for this row is
`upper_arb_cnf` (file `Upper`).

The `NExpTime`-hardness of succinct 3-SAT is not stated.
-/

namespace OpenProblems

namespace CF

open Fml

/-! ### De Morgan duality between DNFs and CNFs -/

/-- Each term `l₁ ∧ ⋯ ∧ lₖ` becomes the clause `¬l₁ ∨ ⋯ ∨ ¬lₖ` (and each clause a term). -/
def negD (D : List (List Lit)) : List (List Lit) := D.map (List.map negLit)

theorem csat_map_negLit (a : ℕ → Bool) (T : List Lit) : CSat a (T.map negLit) ↔ ¬ TSat a T := by
  unfold CSat TSat
  constructor
  · rintro ⟨_, hl, h⟩ hT
    obtain ⟨⟨v, b⟩, hvb, rfl⟩ := List.mem_map.1 hl
    have := hT _ hvb
    simp only [negLit] at h this
    rw [this] at h
    cases b <;> simp at h
  · intro h
    by_contra hc
    apply h
    rintro ⟨v, b⟩ hl
    by_contra hne
    apply hc
    refine ⟨negLit (v, b), List.mem_map.2 ⟨_, hl, rfl⟩, ?_⟩
    simp only [negLit] at hne ⊢
    cases h1 : a v <;> cases b <;> simp_all

theorem tsat_map_negLit (a : ℕ → Bool) (c : List Lit) : TSat a (c.map negLit) ↔ ¬ CSat a c := by
  unfold TSat CSat
  rw [List.forall_mem_map]
  constructor
  · rintro h ⟨⟨v, b⟩, hl, hab⟩
    have := h _ hl
    simp only [negLit] at this hab
    rw [hab] at this
    cases b <;> simp at this
  · intro h ⟨v, b⟩ hl
    simp only [negLit]
    cases h1 : a v <;> cases b
    · exact absurd ⟨(v, false), hl, h1⟩ h
    · rfl
    · rfl
    · exact absurd ⟨(v, true), hl, h1⟩ h

theorem eval_negD (a : ℕ → Bool) (D : List (List Lit)) :
    (cnfFml (negD D)).eval a = true ↔ ¬ DSat a D := by
  rw [eval_cnfFml]
  unfold negD DSat
  rw [List.forall_mem_map]
  constructor
  · rintro h ⟨T, hT, hTa⟩
    exact (csat_map_negLit a T).1 (h T hT) hTa
  · intro h T hT
    exact (csat_map_negLit a T).2 fun hTa => h ⟨T, hT, hTa⟩

theorem dsat_negD (a : ℕ → Bool) (C : List (List Lit)) :
    DSat a (negD C) ↔ ¬ ∀ c ∈ C, CSat a c := by
  unfold DSat negD
  constructor
  · rintro ⟨_, hT, hTa⟩ h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT
    exact (tsat_map_negLit a c).1 hTa (h c hc)
  · intro h
    by_contra hn
    apply h
    intro c hc
    by_contra hcs
    exact hn ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, (tsat_map_negLit a c).2 hcs⟩

theorem lits_negD : ∀ D : List (List Lit), lits (negD D) = lits D
  | [] => rfl
  | T :: D => by
      have ih := lits_negD D
      simp only [negD, List.map_cons, lits_cons, List.length_map] at ih ⊢
      rw [ih]

/-! ### Setting `p = 1` in a CNF -/

/-- The partial assignment `p ↦ 1`. -/
def setTrue (p : ℕ) : ℕ → Option Bool := fun v => if v = p then some true else none

theorem sizeOff_litFml (p : ℕ) (l : Lit) : l.fml.sizeOff p = if l.1 = p then 0 else 1 := by
  rcases l with ⟨v, _ | _⟩ <;> rfl

theorem sizeOff_clauseFml (p : ℕ) : ∀ c : List Lit,
    (clauseFml c).sizeOff p = (c.map fun l => if l.1 = p then 0 else 1).sum
  | [] => rfl
  | [l] => by simp [clauseFml, sizeOff_litFml]
  | l :: l' :: ls => by
      have ih := sizeOff_clauseFml p (l' :: ls)
      simp only [clauseFml, sizeOff, sizeOff_litFml] at ih ⊢
      rw [ih]
      simp

theorem sizeOff_cnfFml (p : ℕ) : ∀ C : List (List Lit),
    (cnfFml C).sizeOff p = (C.map fun c => (c.map fun l => if l.1 = p then 0 else 1).sum).sum
  | [] => rfl
  | [c] => by simp [cnfFml, sizeOff_clauseFml]
  | c :: c' :: C => by
      have ih := sizeOff_cnfFml p (c' :: C)
      simp only [cnfFml, sizeOff, sizeOff_clauseFml] at ih ⊢
      rw [ih]
      simp

theorem length_filter_ne (p : ℕ) (c : List Lit) :
    (c.filter fun l => !decide (l.1 = p)).length =
      (c.map fun l => if l.1 = p then 0 else 1).sum := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    by_cases h : l.1 = p
    · simp [h, ih]
    · simp [h, ih]; omega

/-- Setting `p = 1` removes every occurrence of `p`. -/
theorem lits_cnfSubst_setTrue (p : ℕ) (C : List (List Lit)) :
    lits (cnfSubst (setTrue p) C) ≤ (cnfFml C).sizeOff p := by
  have hdec : ∀ l : Lit, decide (setTrue p l.1 = none) = !decide (l.1 = p) := by
    intro l; by_cases h : l.1 = p <;> simp [setTrue, h]
  rw [sizeOff_cnfFml]
  unfold cnfSubst
  simp only [hdec]
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [List.filter_cons]
    split_ifs
    · simp only [List.map_cons, lits_cons, List.sum_cons, length_filter_ne]
      omega
    · simp only [List.map_cons, List.sum_cons]
      omega

theorem getD_setTrue (p : ℕ) (a : ℕ → Bool) :
    (fun v => (setTrue p v).getD (a v)) = Function.update a p true := by
  funext v
  by_cases hv : v = p
  · subst hv; simp [setTrue]
  · simp [setTrue, hv]

/-! ### The input and the optimum -/

/-- `S = {p ∧ ¬G}`, `φ = p ∧ ¬G`, `ψ = ¬p`. -/
def transInst (p : ℕ) (G : Fml) : Inst := ⟨[and (var p) (neg G)], and (var p) (neg G), neg (var p)⟩

theorem transInst_s (p : ℕ) (G : Fml) : (transInst p G).s = and (var p) (neg G) := rfl

/-- `A ≡ s`. -/
theorem transInst_A (p : ℕ) (G : Fml) : Equiv (transInst p G).A (transInst p G).s := by
  intro a
  simp only [Inst.A, Inst.s, conj, transInst, eval_and, eval_neg, eval_var, Bool.not_not]
  cases a p <;> simp

/-- `B ≡ ¬p`. -/
theorem transInst_B (p : ℕ) (G : Fml) : Equiv (transInst p G).B (neg (var p)) := by
  intro a
  simp only [Inst.B, transInst, eval_and, eval_neg, eval_var]
  cases a p <;> simp

theorem transInst_nodes (p : ℕ) (G : Fml) : (transInst p G).nodes = 2 * G.nodes + 8 := by
  simp only [Inst.nodes, transInst, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    nodes_and, nodes_neg, nodes_var]
  omega

/-- The triple `(p ∧ ¬D, ¬p, ⊤)` for a DNF `D`, with `¬D` written as the CNF `negD D`. -/
def transTriple (p : ℕ) (D : List (List Lit)) : Triple :=
  ⟨cnfFml ([(p, true)] :: negD D), cnfFml [[(p, false)]], cnfFml []⟩

theorem transTriple_cost (p : ℕ) (D : List (List Lit)) : (transTriple p D).cost = lits D + 2 := by
  simp only [transTriple, Triple.cost, size_cnfFml, lits_cons, lits_nil, lits_negD,
    List.length_singleton]
  omega

theorem eval_transTriple_E (p : ℕ) {G : Fml} {D : List (List Lit)}
    (hD : ∀ a, DSat a D ↔ G.eval a = true) (a : ℕ → Bool) :
    (transTriple p D).E.eval a = true ↔ a p = true ∧ G.eval a = false := by
  have h2 : (∀ c ∈ negD D, CSat a c) ↔ ¬ DSat a D :=
    (eval_cnfFml a (negD D)).symm.trans (eval_negD a D)
  have h1 : (cnfFml ([(p, true)] :: negD D)).eval a = true ↔ a p = true ∧ ¬ DSat a D := by
    rw [eval_cnfFml, List.forall_mem_cons, h2]
    simp [CSat]
  simp only [transTriple, Triple.E, eval_and, Bool.and_eq_true, h1, hD a]
  simp [cnfFml]

theorem eval_transTriple_E' (p : ℕ) (D : List (List Lit)) (a : ℕ → Bool) :
    (transTriple p D).E'.eval a = true ↔ a p = false := by
  simp [transTriple, Triple.E', cnfFml, clauseFml, Lit.fml]

/-- **Last row of Theorem `exp:thm:main`, the transfer, at every threshold.** For `p` not in `G`
and `G` false somewhere, a feasible CNF triple of cost at most `k` exists exactly when
`dnf G + 2 ≤ k`, for both problems. -/
theorem transfer_yes {p : ℕ} {G : Fml} (hp : p ∉ G.vars) (hG : ∃ a, G.eval a = false)
    (π : Problem) (k : ℕ) : Yes IsCNF π (transInst p G) k ↔ dnf G + 2 ≤ k := by
  have hsv : ∀ a, (transInst p G).s.eval a = true ↔ a p = true ∧ G.eval a = false := by
    intro a; simp [transInst_s]
  have hAv : ∀ a, (transInst p G).A.eval a = true ↔ (transInst p G).s.eval a = true :=
    fun a => by rw [transInst_A p G a]
  have hBv : ∀ a, (transInst p G).B.eval a = true ↔ a p = false :=
    fun a => by rw [transInst_B p G a]; simp
  have hGp : ∀ a b, G.eval (Function.update a p b) = G.eval a := fun a b =>
    eval_congr (fun v hv => Function.update_of_ne (fun h => hp (by rw [← h]; exact hv)) _ _)
  obtain ⟨a0, ha0⟩ := hG
  have hs1 : (transInst p G).s.eval (Function.update a0 p true) = true :=
    (hsv _).2 ⟨by simp, by rw [hGp]; exact ha0⟩
  have hssat : (transInst p G).s.Sat := ⟨_, hs1⟩
  constructor
  · -- the lower bound
    rintro ⟨t, ⟨⟨C1, h1⟩, ⟨C2, h2⟩, ⟨C3, h3⟩⟩, ⟨hsE, hEA, hE'B, hsat, -⟩, hk⟩
    have hEs : ∀ a, t.E.eval a = true ↔ (transInst p G).s.eval a = true :=
      fun a => ⟨fun h => (hAv a).1 (hEA a h), fun h => hsE a h⟩
    obtain ⟨b, hb⟩ := hsat.2 hssat
    have hbp : b p = false := (hBv b).1 (hE'B b hb)
    -- a positive occurrence of `p` in `E`
    have hposE : t.E.occ p true ≠ 0 := by
      intro h0
      have := eval_update_of_occ (a := a0) false t.E (by simpa using h0)
        (by simpa using (hEs _).2 hs1)
      have := ((hsv _).1 ((hEs _).1 this)).1
      simp at this
    -- a negative occurrence of `p` in `E'`
    have hnegE' : t.E'.occ p false ≠ 0 := by
      intro h0
      have hupd : Function.update b p false = b := by
        funext v; by_cases hv : v = p
        · subst hv; simp [hbp]
        · simp [Function.update_of_ne hv]
      have := eval_update_of_occ (a := b) true t.E' (by simpa using h0)
        (by rw [Bool.not_true, hupd]; exact hb)
      have := (hBv _).1 (hE'B _ this)
      simp at this
    simp only [Triple.E, Triple.E', occ] at hposE hnegE'
    have e1 := size_eq_occ p true t.θ
    have e2 := size_eq_occ p true t.θ'
    have e3 := size_eq_occ p true t.χ
    simp only [Bool.not_true] at e1 e2 e3
    have hcost : t.θ.sizeOff p + t.χ.sizeOff p + 2 ≤ t.cost := by
      simp only [Triple.cost]; omega
    -- setting `p = 1` in `E` gives a CNF for `¬G`
    let C' := cnfSubst (setTrue p) C1 ++ cnfSubst (setTrue p) C3
    have hC' : ∀ a, (∀ c ∈ C', CSat a c) ↔ G.eval a = false := by
      intro a
      have k1 := eval_cnfSubst (setTrue p) C1 a
      have k3 := eval_cnfSubst (setTrue p) C3 a
      rw [getD_setTrue, h1] at k1
      rw [getD_setTrue, h3] at k3
      rw [Bool.eq_iff_iff, eval_cnfFml] at k1 k3
      have hE := hEs (Function.update a p true)
      simp only [Triple.E, eval_and, Bool.and_eq_true] at hE
      rw [hsv, hGp] at hE
      simp only [C', List.mem_append]
      constructor
      · intro h
        exact (hE.1 ⟨k1.1 fun c hc => h c (Or.inl hc), k3.1 fun c hc => h c (Or.inr hc)⟩).2
      · intro h c hc
        have hE2 := hE.2 ⟨by simp, h⟩
        rcases hc with hc | hc
        · exact k1.2 hE2.1 c hc
        · exact k3.2 hE2.2 c hc
    have hD : ∀ a, DSat a (negD C') ↔ G.eval a = true := by
      intro a
      rw [dsat_negD, hC']
      simp
    have hdnf := dnf_le hD
    rw [lits_negD] at hdnf
    have hl1 := lits_cnfSubst_setTrue p C1
    have hl3 := lits_cnfSubst_setTrue p C3
    rw [h1] at hl1
    rw [h3] at hl3
    have hl : lits C' ≤ t.θ.sizeOff p + t.χ.sizeOff p := by
      simp only [C', lits_append]; omega
    omega
  · -- the upper bound
    intro hk
    obtain ⟨D, hD, hlD⟩ := dnf_spec G
    have hE := eval_transTriple_E p hD.1
    have hE' := eval_transTriple_E' p D
    refine ⟨transTriple p D, ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact fun a ha => (hE a).2 ((hsv a).1 ha)
    · exact fun a ha => (hAv a).2 ((hsv a).2 ((hE a).1 ha))
    · exact fun a ha => (hBv a).2 ((hE' a).1 ha)
    · exact ⟨fun _ => hssat, fun _ => ⟨fun _ => false, (hE' _).2 rfl⟩⟩
    · exact fun _ a ha => (hsv a).2 ((hE a).1 ha)
    · rw [transTriple_cost, hlD]; exact hk

/-- **Last row of Theorem `exp:thm:main`, the transfer.** For `p` not in `G` and `G` false
somewhere, the optimum with CNF outputs is `dnf G + 2`, for both problems. -/
theorem transfer_opt {p : ℕ} {G : Fml} (hp : p ∉ G.vars) (hG : ∃ a, G.eval a = false)
    (π : Problem) : opt IsCNF π (transInst p G) = (dnf G : ℕ∞) + 2 := by
  apply enat_eq_of_le_iff
  intro k
  rw [opt_le_iff, transfer_yes hp hG π k]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-! ### The reduction from succinct 3-SAT -/

namespace Succ

variable (C : Succ)

/-- The reduction for the last row: `(transInst p G, K + 2)` with `(G, K)` from Proposition
`exp:prop:dnf` and `p` fresh for `G`. -/
def cnfRed : Inst × ℕ := (transInst (fresh C.Gf) C.Gf, C.Kb + 2)

/-- **Last row of Theorem `exp:thm:main`, hardness: correctness of the reduction**, for both
problems and `m ≥ 1`. -/
theorem cnfRed_correct (hm : 1 ≤ C.m) (π : Problem) :
    Yes IsCNF π C.cnfRed.1 C.cnfRed.2 ↔ C.Sat := by
  have h1 := C.dnfRed_correct hm
  simp only [dnfRed] at h1
  simp only [cnfRed]
  rw [transfer_yes (fresh_not_mem _) ⟨sentX C.m, C.Gf_sentinel hm⟩ π, ← h1]
  constructor
  · intro h; omega
  · intro h; omega

/-- **Last row of Theorem `exp:thm:main`, hardness: size of the reduction.** -/
theorem cnfRed_size : C.cnfRed.1.nodes ≤ 2000 * (C.m + C.a + C.gates.length + 1) + 8 ∧
    C.cnfRed.2 ≤ 2 ^ (40 * (C.m + C.a + C.gates.length + 1)) + 1 := by
  have h1 := C.nodes_Gf_le
  have h2 := C.Kb_lt
  simp only [cnfRed, transInst_nodes]
  omega

end Succ

end CF

end OpenProblems
