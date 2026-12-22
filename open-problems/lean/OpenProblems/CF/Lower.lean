import OpenProblems.CF.Upper

/-!
# 013: the reductions of the first three rows

013 (`Counterfactual-Explanations-December-14-2026`), Section "The polynomial-size cases".

* **Rows 1 and 3 (arbitrary inputs).** A Shortest Implicant instance `(F, h)` goes to the marker
  instance `S = {p}`, `φ = p`, `ψ = ¬p ∧ F` with `p` fresh and budget `min h n + 2`, `n` the number
  of symbols of `F` (`siRed`). By Lemma `exp:lem:marker` the threshold question has a positive
  answer exactly when `F` has an implicant of at most `h` literals (`siRed_correct`), for both
  problems and for arbitrary and CNF outputs. The cap `n` keeps the budget polynomial even in
  unary (`SI_vars_card`).
* **Row 2 (CNF inputs).** A quantified formula `∃x₁⋯x_m ∀ȳ ξ` with `ξ` in DNF goes to the CNF
  instance `S = {p}`, `φ = p ∨ ¬D` (in CNF: one clause `p ∨ ¬t` per term `t` of `D`),
  `ψ = ¬p ∧ H` with budget `m + 2` (`eaRed`). Here every `xᵢ` gets the signals `uᵢ`, `vᵢ`,
  `H = ⋀ᵢ (uᵢ ∨ vᵢ)` and `D = ξ[xᵢ ↦ uᵢ, ¬xᵢ ↦ vᵢ]`. The key step is `si (H ∧ D) ≤ m` exactly
  when the quantified formula is true (`SI_eaF`); then Lemma `exp:lem:marker` applies
  (`eaRed_correct`). If the terms of `ξ` have at most three literals, the clauses of `φ` have at
  most four and those of `ψ` at most two (`eaRed_width`).

The hardness of the source problems (Shortest Implicant and `∃∀`-SAT) is not stated.
-/

namespace OpenProblems

namespace CF

open Fml

/-! ### Rows 1 and 3: Shortest Implicant -/

/-- A symbol that does not occur in `F`. -/
def fresh (F : Fml) : ℕ := F.vars.sup id + 1

theorem fresh_not_mem (F : Fml) : fresh F ∉ F.vars := by
  intro h
  have := Finset.le_sup (f := id) h
  simp only [id, fresh] at this
  omega

/-- The reduction of rows 1 and 3: the marker instance of `F` with budget `min h n + 2`. -/
def siRed (F : Fml) (h : ℕ) : Inst × ℕ := (markerInst (fresh F) F, min h F.vars.card + 2)

/-- **Theorem `exp:thm:main`, rows 1 and 3, lower bound: correctness of the reduction.** For both
problems and every output class containing the CNF formulas (arbitrary or CNF outputs), the
reduced instance has a positive answer exactly when `F` has an implicant of at most `h`
literals. -/
theorem siRed_correct {O : Fml → Prop} (hO : ∀ C, O (cnfFml C)) (π : Problem) (F : Fml)
    (h : ℕ) : Yes O π (siRed F h).1 (siRed F h).2 ↔ SI F h := by
  simp only [siRed]
  rw [marker_yes hO π (fresh_not_mem F) (fun _ => rfl) (markerInst_A _ F).symm.entails
    (markerInst_B _ F), Nat.add_sub_cancel]
  constructor
  · rintro ⟨-, hs⟩
    exact SI_mono (min_le_left _ _) hs
  · intro hs
    refine ⟨by omega, ?_⟩
    rcases le_total h F.vars.card with hle | hle
    · rwa [min_eq_left hle]
    · rw [min_eq_right hle]; exact SI_vars_card (sat_of_SI hs)

/-- **Rows 1 and 3, lower bound: size of the reduction.** The instance has `|F| + 5` nodes and the
budget is at most `|F| + 2`, so it is polynomial even in unary. -/
theorem siRed_size (F : Fml) (h : ℕ) :
    (siRed F h).1.nodes = F.nodes + 5 ∧ (siRed F h).2 ≤ F.nodes + 2 := by
  refine ⟨?_, ?_⟩
  · simp only [siRed, markerInst, Inst.nodes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, nodes_var, nodes_and, nodes_neg]
    omega
  · have := card_vars_le_size F
    have := size_le_nodes F
    simp only [siRed]
    have := min_le_right h F.vars.card
    omega

/-! ### Conjunctions of literals and DNF formulas -/

/-- A term as a formula: `⊤` for the empty term, otherwise `l₁ ∧ (l₂ ∧ ⋯)`. -/
def termFml : List Lit → Fml
  | [] => top
  | [l] => l.fml
  | l :: l' :: ls => and l.fml (termFml (l' :: ls))

/-- A list of terms as a DNF formula: `⊥` for the empty list, otherwise `T₁ ∨ (T₂ ∨ ⋯)`. -/
def dnfFml : List (List Lit) → Fml
  | [] => bot
  | [T] => termFml T
  | T :: T' :: Ts => or (termFml T) (dnfFml (T' :: Ts))

theorem eval_termFml (a : ℕ → Bool) : ∀ T : List Lit, (termFml T).eval a = true ↔ TSat a T
  | [] => by simp [termFml, TSat]
  | [l] => by simp [termFml, TSat]
  | l :: l' :: ls => by
      simp only [termFml, eval_and, Bool.and_eq_true, Lit.eval_fml]
      rw [eval_termFml a (l' :: ls)]
      simp [TSat]

theorem eval_dnfFml (a : ℕ → Bool) : ∀ D : List (List Lit), (dnfFml D).eval a = true ↔ DSat a D
  | [] => by simp [dnfFml, DSat]
  | [T] => by simp [dnfFml, DSat, eval_termFml]
  | T :: T' :: Ts => by
      simp only [dnfFml, eval_or, Bool.or_eq_true]
      rw [eval_termFml, eval_dnfFml a (T' :: Ts)]
      simp [DSat]

theorem mem_vars_termFml {v : ℕ} : ∀ T : List Lit, v ∈ (termFml T).vars ↔ ∃ l ∈ T, l.1 = v
  | [] => by simp [termFml]
  | [l] => by simp [termFml, eq_comm]
  | l :: l' :: ls => by
      simp only [termFml, vars_and, Finset.mem_union, Lit.vars_fml, Finset.mem_singleton]
      rw [mem_vars_termFml (l' :: ls)]
      simp [eq_comm]

theorem mem_vars_dnfFml {v : ℕ} :
    ∀ D : List (List Lit), v ∈ (dnfFml D).vars ↔ ∃ T ∈ D, ∃ l ∈ T, l.1 = v
  | [] => by simp [dnfFml]
  | [T] => by simp [dnfFml, mem_vars_termFml]
  | T :: T' :: Ts => by
      simp only [dnfFml, vars_or, Finset.mem_union]
      rw [mem_vars_termFml, mem_vars_dnfFml (T' :: Ts)]
      simp

/-! ### Row 2: quantified formulas -/

/-- A quantified formula `∃x₀⋯x_{m-1} ∀ȳ ξ` with `ξ` a DNF (a list of terms). A literal is
`(Sum.inl i, b)` for `xᵢ` and `(Sum.inr j, b)` for `yⱼ`; `b` is the value that makes it true. -/
structure EA where
  m : ℕ
  ξ : List (List ((ℕ ⊕ ℕ) × Bool))

namespace EA

/-- Only `x₀, …, x_{m-1}` occur. -/
def WF (Q : EA) : Prop := ∀ T ∈ Q.ξ, ∀ l ∈ T, ∀ i, l.1 = Sum.inl i → i < Q.m

/-- The quantified formula is true. -/
def Holds (Q : EA) : Prop :=
  ∃ α : ℕ → Bool, ∀ β : ℕ → Bool, ∃ T ∈ Q.ξ, ∀ l ∈ T, Sum.elim α β l.1 = l.2

/-- The length of the quantified formula: `m` plus one per term and per literal. -/
def size (Q : EA) : ℕ := Q.m + (Q.ξ.map fun T => T.length + 1).sum

end EA

/-- The signal `uᵢ`. -/
def uV (i : ℕ) : ℕ := 3 * i + 1

/-- The signal `vᵢ`. -/
def vV (i : ℕ) : ℕ := 3 * i + 2

/-- The symbol of `yⱼ`. -/
def yV (j : ℕ) : ℕ := 3 * j + 3

/-- The substitution on signed literals: `xᵢ ↦ uᵢ`, `¬xᵢ ↦ vᵢ`, `y` literals unchanged. -/
def sig : (ℕ ⊕ ℕ) × Bool → Lit
  | (.inl i, true) => (uV i, true)
  | (.inl i, false) => (vV i, true)
  | (.inr j, b) => (yV j, b)

/-- `D = ξ[xᵢ ↦ uᵢ, ¬xᵢ ↦ vᵢ]`. -/
def eaD (Q : EA) : List (List Lit) := Q.ξ.map (List.map sig)

/-- The clauses `uᵢ ∨ vᵢ` of `H`. -/
def eaH (Q : EA) : List (List Lit) := (List.range Q.m).map fun i => [(uV i, true), (vV i, true)]

/-- `F = H ∧ D`. -/
def eaF (Q : EA) : Fml := and (cnfFml (eaH Q)) (dnfFml (eaD Q))

/-- The complementary literal. -/
def negLit (l : Lit) : Lit := (l.1, !l.2)

/-- The clauses `p ∨ ¬t` of `φ = p ∨ ¬D`, with `p = 0`. -/
def eaPhi (Q : EA) : List (List Lit) := (eaD Q).map fun T => (0, true) :: T.map negLit

/-- The clauses of `ψ = ¬p ∧ H`. -/
def eaPsi (Q : EA) : List (List Lit) := [(0, false)] :: eaH Q

/-- The reduction of row 2: the CNF instance `S = {p}`, `φ = p ∨ ¬D`, `ψ = ¬p ∧ H` with budget
`m + 2`. -/
def eaRed (Q : EA) : Inst × ℕ := (⟨[var 0], cnfFml (eaPhi Q), cnfFml (eaPsi Q)⟩, Q.m + 2)

theorem eval_eaH (Q : EA) (a : ℕ → Bool) :
    (cnfFml (eaH Q)).eval a = true ↔ ∀ i < Q.m, a (uV i) = true ∨ a (vV i) = true := by
  rw [eval_cnfFml]
  constructor
  · intro h i hi
    obtain ⟨l, hl, hal⟩ := h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl hal
    · exact Or.inr hal
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    rcases h i (List.mem_range.1 hi) with h' | h'
    · exact ⟨_, List.mem_cons_self .., h'⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), h'⟩

theorem tsat_sig (a : ℕ → Bool) (T : List ((ℕ ⊕ ℕ) × Bool)) :
    TSat a (T.map sig) ↔ ∀ l ∈ T, a (sig l).1 = (sig l).2 := by
  constructor
  · intro h l hl; exact h _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  · intro h l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact h l' hl'

theorem lits_eaH (Q : EA) : lits (eaH Q) = 2 * Q.m := by
  unfold eaH lits
  rw [List.map_map]
  have : (List.length ∘ fun i : ℕ => [(uV i, true), (vV i, true)]) = fun _ => 2 := rfl
  rw [this, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.mul_comm]

/-- A clause `p ∨ ¬t`. -/
theorem csat_phi_clause (a : ℕ → Bool) (T : List Lit) :
    CSat a ((0, true) :: T.map negLit) ↔ a 0 = true ∨ ¬ TSat a T := by
  constructor
  · rintro ⟨l, hl, hal⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · exact Or.inl hal
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      right; intro hT
      have := hT l' hl'
      simp only [negLit] at hal
      rw [this] at hal
      cases h : l'.2 <;> simp [h] at hal
  · rintro (h | h)
    · exact ⟨_, List.mem_cons_self .., h⟩
    · simp only [TSat, not_forall] at h
      obtain ⟨l', hl', hne⟩ := h
      refine ⟨negLit l', List.mem_cons_of_mem _ (List.mem_map.2 ⟨l', hl', rfl⟩), ?_⟩
      simp only [negLit]
      cases h1 : a l'.1 <;> cases h2 : l'.2 <;> simp_all

/-- **The key step of row 2.** `si (H ∧ D) ≤ m` exactly when `∃x̄ ∀ȳ ξ` is true. -/
theorem SI_eaF {Q : EA} (hQ : Q.WF) : SI (eaF Q) Q.m ↔ Q.Holds := by
  constructor
  · rintro ⟨T, ⟨hcons, himp⟩, hlen⟩
    have hF : ∀ b, TSat b T → (∀ i < Q.m, b (uV i) = true ∨ b (vV i) = true) ∧
        DSat b (eaD Q) := fun b hb => by
      have := himp b hb
      simp only [eaF, eval_and, Bool.and_eq_true] at this
      exact ⟨(eval_eaH Q b).1 this.1, (eval_dnfFml b _).1 this.2⟩
    -- an implicant contains a positive signal from each pair
    have hpair : ∀ i < Q.m, (uV i, true) ∈ T ∨ (vV i, true) ∈ T := by
      intro i hi
      by_contra hno
      simp only [not_or] at hno
      let b : ℕ → Bool := fun w => if w = uV i ∨ w = vV i then false else tval T w
      have hb : TSat b T := by
        intro l hl
        by_cases hw : l.1 = uV i ∨ l.1 = vV i
        · simp only [b, hw, ↓reduceIte]
          cases hl2 : l.2
          · rfl
          · exfalso
            rcases hw with hw | hw
            · exact hno.1 (by rw [← hw, ← hl2]; exact hl)
            · exact hno.2 (by rw [← hw, ← hl2]; exact hl)
        · simp only [b, hw, ↓reduceIte]
          exact tsat_tval hcons l hl
      have := (hF b hb).1 i hi
      simp [b] at this
    -- the budget leaves exactly one signal per pair and nothing else
    let sel : ℕ → Lit := fun i => if (uV i, true) ∈ T then (uV i, true) else (vV i, true)
    have hsel_mem : ∀ i < Q.m, sel i ∈ T := fun i hi => by
      simp only [sel]
      split_ifs with h
      · exact h
      · exact (hpair i hi).resolve_left h
    have hsel_inj : ∀ i j, sel i = sel j → i = j := by
      intro i j h
      have h1 := congrArg Prod.fst h
      simp only [sel] at h1
      split_ifs at h1 <;> simp only [uV, vV] at h1 <;> omega
    have hSig : ((Finset.range Q.m).image sel) = T.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro l hl
        simp only [Finset.mem_image, Finset.mem_range] at hl
        obtain ⟨i, hi, rfl⟩ := hl
        exact List.mem_toFinset.2 (hsel_mem i hi)
      · rw [Finset.card_image_of_injective _ (fun i j h => hsel_inj i j h), Finset.card_range]
        exact (List.toFinset_card_le T).trans hlen
    have hT_sel : ∀ l ∈ T, ∃ i < Q.m, l = sel i := by
      intro l hl
      have : l ∈ (Finset.range Q.m).image sel := hSig ▸ List.mem_toFinset.2 hl
      simp only [Finset.mem_image, Finset.mem_range] at this
      obtain ⟨i, hi, rfl⟩ := this
      exact ⟨i, hi, rfl⟩
    -- the witnessing assignment
    let α : ℕ → Bool := fun i => decide ((uV i, true) ∈ T)
    refine ⟨α, fun β => ?_⟩
    let b : ℕ → Bool := fun w =>
      if w % 3 = 1 then α (w / 3) else if w % 3 = 2 then !α (w / 3) else β (w / 3 - 1)
    have bu : ∀ i, b (uV i) = α i := fun i => by
      simp only [b, uV, show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega,
        ↓reduceIte]
    have bv : ∀ i, b (vV i) = !α i := fun i => by
      simp only [b, vV, show (3 * i + 2) % 3 = 2 by omega, show (3 * i + 2) / 3 = i by omega,
        ↓reduceIte]; simp
    have by' : ∀ j, b (yV j) = β j := fun j => by
      simp only [b, yV, show (3 * j + 3) % 3 = 0 by omega, show (3 * j + 3) / 3 - 1 = j by omega]
      simp
    have hb : TSat b T := by
      intro l hl
      obtain ⟨i, -, rfl⟩ := hT_sel l hl
      simp only [sel]
      split_ifs with h
      · simp only [bu, α, h, decide_true]
      · simp only [bv, α, h, decide_false, Bool.not_false]
    obtain ⟨T', hT', hsat⟩ := (hF b hb).2
    simp only [eaD, List.mem_map] at hT'
    obtain ⟨T'', hT'', rfl⟩ := hT'
    refine ⟨T'', hT'', fun l hl => ?_⟩
    have := (tsat_sig b T'').1 hsat l hl
    rcases l with ⟨i | j, _ | _⟩
    · simp only [sig, bv] at this
      simpa using this
    · simp only [sig, bu] at this
      simpa using this
    · simpa [sig, by'] using this
    · simpa [sig, by'] using this
  · rintro ⟨α, hα⟩
    let T : List Lit := (List.range Q.m).map fun i => (if α i then uV i else vV i, true)
    refine ⟨T, ⟨fun l hl l' hl' _ => ?_, fun b hb => ?_⟩, by simp [T]⟩
    · simp only [T, List.mem_map] at hl hl'
      obtain ⟨_, -, rfl⟩ := hl
      obtain ⟨_, -, rfl⟩ := hl'
      rfl
    · have hmem : ∀ i < Q.m, (if α i then uV i else vV i, true) ∈ T := fun i hi =>
        List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
      have hsel : ∀ i < Q.m, b (if α i then uV i else vV i) = true := fun i hi =>
        hb _ (hmem i hi)
      simp only [eaF, eval_and, Bool.and_eq_true]
      refine ⟨(eval_eaH Q b).2 fun i hi => ?_, (eval_dnfFml b _).2 ?_⟩
      · have := hsel i hi
        split_ifs at this
        · exact Or.inl this
        · exact Or.inr this
      · obtain ⟨T', hT', htrue⟩ := hα fun j => b (yV j)
        refine ⟨T'.map sig, List.mem_map.2 ⟨T', hT', rfl⟩, (tsat_sig b T').2 fun l hl => ?_⟩
        have hl' := htrue l hl
        rcases l with ⟨i | j, _ | _⟩
        · have hi := hQ T' hT' _ hl i rfl
          have := hsel i hi
          simp only [Sum.elim_inl] at hl'
          simp only [hl', Bool.false_eq_true, ↓reduceIte] at this
          simpa [sig] using this
        · have hi := hQ T' hT' _ hl i rfl
          have := hsel i hi
          simp only [Sum.elim_inl] at hl'
          simp only [hl', ↓reduceIte] at this
          simpa [sig] using this
        · simpa [sig] using hl'
        · simpa [sig] using hl'

theorem not_mem_vars_eaF (Q : EA) : 0 ∉ (eaF Q).vars := by
  simp only [eaF, vars_and, Finset.mem_union, mem_vars_cnfFml, mem_vars_dnfFml, not_or]
  constructor
  · rintro ⟨c, hc, l, hl, he⟩
    simp only [eaH, List.mem_map, List.mem_range] at hc
    obtain ⟨i, -, rfl⟩ := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [uV, vV] at he
  · rintro ⟨T, hT, l, hl, he⟩
    simp only [eaD, List.mem_map] at hT
    obtain ⟨T', -, rfl⟩ := hT
    simp only [List.mem_map] at hl
    obtain ⟨l', -, rfl⟩ := hl
    rcases l' with ⟨i | j, _ | _⟩ <;> simp [sig, uV, vV, yV] at he

theorem eaRed_s (Q : EA) : Equiv (eaRed Q).1.s (var 0) := fun _ => rfl

theorem eaRed_A (Q : EA) : Entails (var 0) (eaRed Q).1.A := by
  intro a ha
  simp only [eval_var] at ha
  simp only [eaRed, Inst.A, eval_and, eval_neg, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rw [eval_cnfFml]
    intro c hc
    simp only [eaPhi, List.mem_map] at hc
    obtain ⟨T, -, rfl⟩ := hc
    exact ⟨(0, true), List.mem_cons_self .., ha⟩
  · rw [Bool.eq_false_iff]
    intro h
    rw [eval_cnfFml] at h
    obtain ⟨l, hl, hal⟩ := h [(0, false)] (List.mem_cons_self ..)
    rw [List.mem_singleton] at hl
    subst hl
    rw [ha] at hal
    exact Bool.noConfusion hal

theorem eaRed_B (Q : EA) : Equiv (eaRed Q).1.B (and (neg (var 0)) (eaF Q)) := by
  intro a
  rw [Bool.eq_iff_iff]
  have hphi : (cnfFml (eaPhi Q)).eval a = false ↔
      ¬ ∀ T ∈ eaD Q, a 0 = true ∨ ¬ TSat a T := by
    rw [Bool.eq_false_iff, Ne, eval_cnfFml]
    constructor
    · intro h h'
      apply h
      intro c hc
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hc
      exact (csat_phi_clause a T).2 (h' T hT)
    · intro h h'
      apply h
      intro T hT
      exact (csat_phi_clause a T).1 (h' _ (List.mem_map.2 ⟨T, hT, rfl⟩))
  have hpsi : (cnfFml (eaPsi Q)).eval a = true ↔
      a 0 = false ∧ (cnfFml (eaH Q)).eval a = true := by
    rw [eval_cnfFml, eval_cnfFml]
    simp [eaPsi, CSat]
  simp only [eaRed, Inst.B, eaF, eval_and, eval_neg, eval_var, Bool.and_eq_true,
    Bool.not_eq_true', eval_dnfFml]
  rw [hphi, hpsi]
  constructor
  · rintro ⟨hn, h0, hH⟩
    refine ⟨h0, hH, ?_⟩
    by_contra hD
    apply hn
    intro T hT
    right; intro hT'; exact hD ⟨T, hT, hT'⟩
  · rintro ⟨h0, hH, T, hT, hT'⟩
    refine ⟨fun h => ?_, h0, hH⟩
    rcases h T hT with h1 | h1
    · rw [h0] at h1; exact Bool.noConfusion h1
    · exact h1 hT'

/-- **Theorem `exp:thm:main`, row 2, lower bound: correctness of the reduction.** For a
well-formed quantified formula, both problems, and every output class containing the CNF formulas,
the reduced instance has a positive answer exactly when `∃x̄ ∀ȳ ξ` is true. -/
theorem eaRed_correct {O : Fml → Prop} (hO : ∀ C, O (cnfFml C)) (π : Problem) {Q : EA}
    (hQ : Q.WF) : Yes O π (eaRed Q).1 (eaRed Q).2 ↔ Q.Holds := by
  rw [marker_yes hO π (not_mem_vars_eaF Q) (eaRed_s Q) (eaRed_A Q) (eaRed_B Q)]
  simp only [eaRed, Nat.add_sub_cancel]
  rw [← SI_eaF hQ]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

/-- **Row 2: the reduced instance is a CNF instance with `S = {p}`.** -/
theorem eaRed_cnf (Q : EA) : (eaRed Q).1.S = [var 0] ∧ (∀ f ∈ (eaRed Q).1.S, IsCNF f) ∧
    IsCNF (eaRed Q).1.φ ∧ IsCNF (eaRed Q).1.ψ :=
  ⟨rfl, fun f hf => by
    simp only [eaRed, List.mem_singleton] at hf
    exact ⟨[[(0, true)]], hf ▸ rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **Row 2: the input widths.** If the terms of `ξ` have at most three literals, then `φ` is in
4-CNF and `ψ` in 2-CNF. -/
theorem eaRed_width {Q : EA} (h3 : ∀ T ∈ Q.ξ, T.length ≤ 3) :
    (∀ c ∈ eaPhi Q, c.length ≤ 4) ∧ ∀ c ∈ eaPsi Q, c.length ≤ 2 := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · simp only [eaPhi, eaD, List.mem_map] at hc
    obtain ⟨_, ⟨T, hT, rfl⟩, rfl⟩ := hc
    simp only [List.length_cons, List.length_map]
    have := h3 T hT
    omega
  · simp only [eaPsi, eaH, List.mem_cons, List.mem_map, List.mem_range] at hc
    rcases hc with rfl | ⟨i, -, rfl⟩ <;> simp

theorem nodes_clauseFml_le' : ∀ c : List Lit, (clauseFml c).nodes ≤ 3 * c.length + 1
  | [] => by simp [clauseFml]
  | [l] => by have := Lit.nodes_fml_le l; simp [clauseFml]; omega
  | l :: l' :: ls => by
      have h1 := Lit.nodes_fml_le l
      have h2 := nodes_clauseFml_le' (l' :: ls)
      simp only [clauseFml, nodes_or, List.length_cons] at h2 ⊢
      omega

theorem nodes_cnfFml_le' : ∀ C : List (List Lit), (cnfFml C).nodes ≤ 3 * lits C + 2 * C.length + 2
  | [] => by simp [cnfFml]
  | [c] => by have := nodes_clauseFml_le' c; simp [cnfFml]; omega
  | c :: c' :: cs => by
      have h1 := nodes_clauseFml_le' c
      have h2 := nodes_cnfFml_le' (c' :: cs)
      simp only [cnfFml, nodes_and, lits_cons, List.length_cons] at h2 ⊢
      omega

/-- **Row 2, lower bound: size of the reduction.** The instance has at most `8 |Q| + 10` nodes and
the budget is `m + 2`. -/
theorem eaRed_size (Q : EA) : (eaRed Q).1.nodes ≤ 8 * Q.size + 10 ∧ (eaRed Q).2 = Q.m + 2 := by
  refine ⟨?_, rfl⟩
  have hphi := nodes_cnfFml_le' (eaPhi Q)
  have hpsi := nodes_cnfFml_le' (eaPsi Q)
  have hl1 : lits (eaPhi Q) = (Q.ξ.map fun T => T.length + 1).sum := by
    simp only [eaPhi, eaD, lits, List.map_map]
    congr 1
    apply List.map_congr_left
    intro T _
    simp
  have hn1 : (eaPhi Q).length = Q.ξ.length := by simp [eaPhi, eaD]
  have hl2 : lits (eaPsi Q) = 2 * Q.m + 1 := by
    rw [eaPsi, lits_cons, lits_eaH]
    simp only [List.length_singleton]
    omega
  have hn2 : (eaPsi Q).length = Q.m + 1 := by simp [eaPsi, eaH]
  have hξ : Q.ξ.length ≤ (Q.ξ.map fun T => T.length + 1).sum := by
    clear hphi hpsi hl1 hn1 hl2 hn2
    induction Q.ξ with
    | nil => simp
    | cons T ξ ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  simp only [eaRed, Inst.nodes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    nodes_var, EA.size]
  omega

end CF

end OpenProblems
