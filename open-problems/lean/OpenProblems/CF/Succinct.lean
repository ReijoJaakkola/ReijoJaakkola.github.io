import OpenProblems.CF.Gap

/-!
# 013: succinct 3-SAT and the vertex-cover hypergraph

013 (`Counterfactual-Explanations-December-14-2026`), Section "Binary bounds with CNF outputs",
paragraph "From succinct 3-SAT to a hypergraph".

A succinct 3-CNF (`Succ`) is a circuit of two-input gates. Its inputs are the bits of a clause
address (wires `0, …, a - 1`); gate `k` is wire `a + k`. On every address the output wires
`idx j` (`m` wires each) and `sgn j` give the variable index `ix c j ∈ {0,1}ᵐ` and the sign
`sg c j` of the `j`-th literal, `j < 3` (`wv` evaluates a wire). A gate input that is not an
earlier wire reads `false`. Every address in `{0,1}ᵃ` is a clause; addresses are given as functions
`ℕ → Bool`, of which only the first `a` values matter. The formula is satisfiable (`Succ.Sat`) when
an assignment `α` to the `2ᵐ` variables makes, at every address, some literal true:
`α (ix c j) = sg c j`.

The hypergraph has the vertices `(j, b, i)` (`v_{j,b,i}`: value `b` for variable `i` in position
`j`) and three families of edges (`Succ.IsEdge`): `{v_{j,0,i}, v_{j,1,i}}`;
`{v_{1,0,i}, v_{j,1,i}}` and `{v_{1,1,i}, v_{j,0,i}}` for the positions `j = 2, 3`; and for every
clause `{v_{1,b₁,i₁}, v_{2,b₂,i₂}, v_{3,b₃,i₃}}` (`clauseEdge`). Positions are numbered `0, 1, 2`
here. The `3 · 2ᵐ` edges of the first family are disjoint (`fam1_disjoint`), so every cover has
at least `3 · 2ᵐ` vertices (`card_ge_of_cover`). A cover of that size selects one endpoint of
each of them (`cover_one_each`), and the second family makes the three positions agree
(`cover_agree`). A cover of that size exists exactly when the formula is satisfiable
(`cover_of_sat`, `sat_of_cover`), hence `τ = 3 · 2ᵐ` on satisfiable instances and
`τ ≥ 3 · 2ᵐ + 1` on the others (`tau_eq_of_sat`, `tau_ge_of_not_sat`).

The `NExpTime`-hardness of succinct 3-SAT is not stated.
-/

namespace OpenProblems

namespace CF

/-- A gate: a two-input Boolean operation on the wires `i` and `j`. -/
structure Gate where
  op : Bool → Bool → Bool
  i : ℕ
  j : ℕ

/-- A succinct 3-CNF: `m` index bits, `a` address bits, the gates, and the output wires. -/
structure Succ where
  m : ℕ
  a : ℕ
  gates : List Gate
  idx : Fin 3 → Fin m → ℕ
  sgn : Fin 3 → ℕ

namespace Succ

/-- The value of wire `w` on the clause address `c`. -/
def wv (C : Succ) (c : ℕ → Bool) (w : ℕ) : Bool :=
  if w < C.a then c w else
    match C.gates[w - C.a]? with
    | none => false
    | some g =>
      g.op (if _ : g.i < w then C.wv c g.i else false) (if _ : g.j < w then C.wv c g.j else false)
termination_by w

theorem wv_lt (C : Succ) (c : ℕ → Bool) {w : ℕ} (hw : w < C.a) : C.wv c w = c w := by
  rw [wv]; simp [hw]

theorem wv_gate (C : Succ) (c : ℕ → Bool) {k : ℕ} (hk : k < C.gates.length) :
    C.wv c (C.a + k) = C.gates[k].op
      (if C.gates[k].i < C.a + k then C.wv c C.gates[k].i else false)
      (if C.gates[k].j < C.a + k then C.wv c C.gates[k].j else false) := by
  rw [wv]
  simp only [show ¬ C.a + k < C.a by omega, ↓reduceIte, show C.a + k - C.a = k by omega,
    List.getElem?_eq_getElem hk, dite_eq_ite]

theorem wv_ge (C : Succ) (c : ℕ → Bool) {w : ℕ} (hw : C.a + C.gates.length ≤ w) :
    C.wv c w = false := by
  rw [wv]
  simp only [show ¬ w < C.a by omega, ↓reduceIte,
    List.getElem?_eq_none (show C.gates.length ≤ w - C.a by omega)]

/-- The variable index of the `j`-th literal of the clause at address `c`. -/
def ix (C : Succ) (c : ℕ → Bool) (j : Fin 3) : Fin C.m → Bool := fun k => C.wv c (C.idx j k)

/-- The sign of the `j`-th literal of the clause at address `c` (`true`: positive). -/
def sg (C : Succ) (c : ℕ → Bool) (j : Fin 3) : Bool := C.wv c (C.sgn j)

/-- The succinct 3-CNF is satisfiable. -/
def Sat (C : Succ) : Prop :=
  ∃ α : (Fin C.m → Bool) → Bool, ∀ c : ℕ → Bool, ∃ j : Fin 3, α (C.ix c j) = C.sg c j

/-! ### The hypergraph -/

/-- The vertices `v_{j,b,i}`. -/
abbrev Vtx (m : ℕ) := Fin 3 × Bool × (Fin m → Bool)

/-- The edge of the clause at address `c`. -/
def clauseEdge (C : Succ) (c : ℕ → Bool) : Finset (Vtx C.m) :=
  Finset.univ.image fun j => (j, C.sg c j, C.ix c j)

/-- The three families of edges. -/
def IsEdge (C : Succ) (e : Finset (Vtx C.m)) : Prop :=
  (∃ (j : Fin 3) (i : Fin C.m → Bool), e = {(j, false, i), (j, true, i)}) ∨
    (∃ (j : Fin 3) (i : Fin C.m → Bool) (b : Bool), j ≠ 0 ∧ e = {(0, b, i), (j, !b, i)}) ∨
    ∃ c : ℕ → Bool, e = C.clauseEdge c

/-- The map forgetting the truth value. -/
def forget {m : ℕ} (v : Vtx m) : Fin 3 × (Fin m → Bool) := (v.1, v.2.2)

theorem image_forget_of_cover (C : Succ) {Cv : Finset (Vtx C.m)} (h : IsCover C.IsEdge Cv) :
    Cv.image forget = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨j, i⟩
  obtain ⟨v, hv, hvC⟩ := h _ (Or.inl ⟨j, i, rfl⟩)
  rw [Finset.mem_image]
  refine ⟨v, hvC, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> rfl

theorem card_univ_forget (m : ℕ) :
    (Finset.univ : Finset (Fin 3 × (Fin m → Bool))).card = 3 * 2 ^ m := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi_const,
    Fintype.card_bool]

/-- Every cover has at least `3 · 2ᵐ` vertices: the `3 · 2ᵐ` edges of the first family are
disjoint. -/
theorem card_ge_of_cover (C : Succ) {Cv : Finset (Vtx C.m)} (h : IsCover C.IsEdge Cv) :
    3 * 2 ^ C.m ≤ Cv.card := by
  have := Finset.card_image_le (s := Cv) (f := forget)
  rwa [image_forget_of_cover C h, card_univ_forget] at this

/-- A cover of size `3 · 2ᵐ` selects one value per variable and position; the second family makes
the three positions agree, and the third makes every clause true. -/
theorem sat_of_cover (C : Succ) {Cv : Finset (Vtx C.m)} (h : IsCover C.IsEdge Cv)
    (hc : Cv.card ≤ 3 * 2 ^ C.m) : C.Sat := by
  classical
  have hinj : Set.InjOn forget (Cv : Set (Vtx C.m)) := by
    rw [← Finset.card_image_iff]
    have h1 := card_ge_of_cover C h
    rw [image_forget_of_cover C h, card_univ_forget]
    omega
  have huniq : ∀ j i b b', (j, b, i) ∈ Cv → (j, b', i) ∈ Cv → b = b' := by
    intro j i b b' h1 h2
    have := hinj (Finset.mem_coe.2 h1) (Finset.mem_coe.2 h2) rfl
    simp only [Prod.mk.injEq, true_and] at this
    exact this.1
  have hex : ∀ j i, (j, false, i) ∈ Cv ∨ (j, true, i) ∈ Cv := by
    intro j i
    obtain ⟨v, hv, hvC⟩ := h _ (Or.inl ⟨j, i, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl hvC
    · exact Or.inr hvC
  let α : (Fin C.m → Bool) → Bool := fun i => decide ((0, true, i) ∈ Cv)
  have h0 : ∀ i b, (0, b, i) ∈ Cv ↔ α i = b := by
    intro i b
    cases b
    · constructor
      · intro hf
        simp only [α, decide_eq_false_iff_not]
        intro ht
        exact Bool.noConfusion (huniq _ _ _ _ hf ht)
      · intro hf
        simp only [α, decide_eq_false_iff_not] at hf
        exact (hex 0 i).resolve_right hf
    · simp [α]
  have hj : ∀ (j : Fin 3) i b, (j, b, i) ∈ Cv ↔ α i = b := by
    intro j i b
    by_cases hj0 : j = 0
    · subst hj0; exact h0 i b
    have e1 := h _ (Or.inr (Or.inl ⟨j, i, false, hj0, rfl⟩))
    have e2 := h _ (Or.inr (Or.inl ⟨j, i, true, hj0, rfl⟩))
    simp only [Finset.mem_insert, Finset.mem_singleton, Bool.not_false, Bool.not_true] at e1 e2
    cases hαi : α i
    · -- `(0, true, i) ∉ Cv`, so `(j, false, i) ∈ Cv`
      have hn : (0, true, i) ∉ Cv := fun h' => by rw [(h0 i true).1 h'] at hαi; exact Bool.noConfusion hαi
      obtain ⟨v, hv, hvC⟩ := e2
      have hjf : (j, false, i) ∈ Cv := by
        rcases hv with rfl | rfl
        · exact absurd hvC hn
        · exact hvC
      cases b
      · simp [hjf]
      · simp only [Bool.false_eq_true, iff_false]
        exact fun h' => Bool.noConfusion (huniq _ _ _ _ hjf h')
    · have hn : (0, false, i) ∉ Cv := fun h' => by rw [(h0 i false).1 h'] at hαi; exact Bool.noConfusion hαi
      obtain ⟨v, hv, hvC⟩ := e1
      have hjt : (j, true, i) ∈ Cv := by
        rcases hv with rfl | rfl
        · exact absurd hvC hn
        · exact hvC
      cases b
      · simp only [Bool.true_eq_false, iff_false]
        exact fun h' => Bool.noConfusion (huniq _ _ _ _ h' hjt)
      · simp [hjt]
  refine ⟨α, fun c => ?_⟩
  obtain ⟨v, hv, hvC⟩ := h _ (Or.inr (Or.inr ⟨c, rfl⟩))
  simp only [clauseEdge, Finset.mem_image, Finset.mem_univ, true_and] at hv
  obtain ⟨j, rfl⟩ := hv
  exact ⟨j, (hj _ _ _).1 hvC⟩

/-- A satisfying assignment gives a cover of size `3 · 2ᵐ`. -/
theorem cover_of_sat (C : Succ) (hs : C.Sat) :
    ∃ Cv : Finset (Vtx C.m), IsCover C.IsEdge Cv ∧ Cv.card = 3 * 2 ^ C.m := by
  classical
  obtain ⟨α, hα⟩ := hs
  let f : Fin 3 × (Fin C.m → Bool) → Vtx C.m := fun p => (p.1, α p.2, p.2)
  have hf : Function.Injective f := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ he
    simp only [f, Prod.mk.injEq] at he
    rw [he.1, he.2.2]
  refine ⟨Finset.univ.image f, ?_, by rw [Finset.card_image_of_injective _ hf, card_univ_forget]⟩
  have hmem : ∀ j i, (j, α i, i) ∈ Finset.univ.image f := fun j i =>
    Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩
  rintro e (⟨j, i, rfl⟩ | ⟨j, i, b, -, rfl⟩ | ⟨c, rfl⟩)
  · refine ⟨(j, α i, i), ?_, hmem j i⟩
    cases α i <;> simp
  · by_cases hb : α i = b
    · exact ⟨(0, α i, i), by simp [hb], hmem 0 i⟩
    · refine ⟨(j, α i, i), ?_, hmem j i⟩
      have : α i = !b := by cases h' : α i <;> cases b <;> simp_all
      simp [this]
  · obtain ⟨j, hj⟩ := hα c
    refine ⟨(j, C.sg c j, C.ix c j), ?_, ?_⟩
    · simp only [clauseEdge, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨j, rfl⟩
    · rw [← hj]; exact hmem j _

theorem exists_cover (C : Succ) : ∃ Cv : Finset (Vtx C.m), IsCover C.IsEdge Cv := by
  refine ⟨Finset.univ, ?_⟩
  rintro e (⟨j, i, rfl⟩ | ⟨j, i, b, -, rfl⟩ | ⟨c, rfl⟩)
  · exact ⟨(j, false, i), by simp, Finset.mem_univ _⟩
  · exact ⟨(0, b, i), by simp, Finset.mem_univ _⟩
  · exact ⟨(0, C.sg c 0, C.ix c 0), by simp [clauseEdge], Finset.mem_univ _⟩

/-- `τ ≥ 3 · 2ᵐ`. -/
theorem tau_ge (C : Succ) : 3 * 2 ^ C.m ≤ tau C.IsEdge := by
  obtain ⟨Cv, hC, hcard⟩ := tau_spec C.exists_cover
  rw [← hcard]; exact card_ge_of_cover C hC

/-- `τ = 3 · 2ᵐ` on satisfiable instances. -/
theorem tau_eq_of_sat (C : Succ) (hs : C.Sat) : tau C.IsEdge = 3 * 2 ^ C.m := by
  obtain ⟨Cv, hC, hcard⟩ := cover_of_sat C hs
  exact le_antisymm (hcard ▸ tau_le hC) (tau_ge C)

/-- `τ ≥ 3 · 2ᵐ + 1` on unsatisfiable instances. -/
theorem tau_ge_of_not_sat (C : Succ) (hs : ¬ C.Sat) : 3 * 2 ^ C.m + 1 ≤ tau C.IsEdge := by
  obtain ⟨Cv, hC, hcard⟩ := tau_spec C.exists_cover
  by_contra hlt
  exact hs (sat_of_cover C hC (by omega))

/-! ### The steps of the cover argument -/

/-- The edge `{v_{j,0,i}, v_{j,1,i}}` of the first family. -/
def fam1 {m : ℕ} (j : Fin 3) (i : Fin m → Bool) : Finset (Vtx m) := {(j, false, i), (j, true, i)}

/-- The edges of the first family are pairwise disjoint; there are `3 · 2ᵐ` of them
(`card_univ_forget`). -/
theorem fam1_disjoint {m : ℕ} {j j' : Fin 3} {i i' : Fin m → Bool} (h : (j, i) ≠ (j', i')) :
    Disjoint (fam1 j i) (fam1 j' i') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [fam1, Finset.mem_insert, Finset.mem_singleton] at hv hv'
  apply h
  rcases hv with rfl | rfl <;> rcases hv' with h' | h' <;> simp_all [Prod.ext_iff]

/-- A cover of size `3 · 2ᵐ` selects exactly one endpoint of each edge of the first family. -/
theorem cover_one_each (C : Succ) {Cv : Finset (Vtx C.m)} (h : IsCover C.IsEdge Cv)
    (hc : Cv.card ≤ 3 * 2 ^ C.m) (j : Fin 3) (i : Fin C.m → Bool) :
    (j, true, i) ∈ Cv ↔ (j, false, i) ∉ Cv := by
  classical
  have hinj : Set.InjOn forget (Cv : Set (Vtx C.m)) := by
    rw [← Finset.card_image_iff]
    have h1 := card_ge_of_cover C h
    rw [image_forget_of_cover C h, card_univ_forget]
    omega
  constructor
  · intro ht hf
    have := hinj (Finset.mem_coe.2 ht) (Finset.mem_coe.2 hf) rfl
    simp at this
  · intro hf
    obtain ⟨v, hv, hvC⟩ := h _ (Or.inl ⟨j, i, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact absurd hvC hf
    · exact hvC

/-- In a cover of size `3 · 2ᵐ`, the second family makes the choices in the three positions
agree. -/
theorem cover_agree (C : Succ) {Cv : Finset (Vtx C.m)} (h : IsCover C.IsEdge Cv)
    (hc : Cv.card ≤ 3 * 2 ^ C.m) (j : Fin 3) (i : Fin C.m → Bool) (b : Bool) :
    (j, b, i) ∈ Cv ↔ (0, b, i) ∈ Cv := by
  by_cases hj0 : j = 0
  · subst hj0; exact Iff.rfl
  have h0 := cover_one_each C h hc 0 i
  have hj := cover_one_each C h hc j i
  obtain ⟨v1, hv1, hv1C⟩ := h _ (Or.inr (Or.inl ⟨j, i, true, hj0, rfl⟩))
  obtain ⟨v2, hv2, hv2C⟩ := h _ (Or.inr (Or.inl ⟨j, i, false, hj0, rfl⟩))
  simp only [Finset.mem_insert, Finset.mem_singleton, Bool.not_true, Bool.not_false] at hv1 hv2
  have hxy : (j, true, i) ∈ Cv ↔ (0, true, i) ∈ Cv := by
    constructor
    · intro hy
      rcases hv1 with rfl | rfl
      · exact hv1C
      · exact absurd hv1C (hj.1 hy)
    · intro hx
      rcases hv2 with rfl | rfl
      · exact absurd hv2C (h0.1 hx)
      · exact hv2C
  cases b
  · have a1 : (j, false, i) ∈ Cv ↔ (j, true, i) ∉ Cv := by rw [hj, not_not]
    have a2 : (0, false, i) ∈ Cv ↔ (0, true, i) ∉ Cv := by rw [h0, not_not]
    rw [a1, a2, hxy]
  · exact hxy

end Succ

end CF

end OpenProblems
