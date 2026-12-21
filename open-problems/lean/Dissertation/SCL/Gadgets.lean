import Dissertation.SCL.Sanity
import Dissertation.Games.Race

/-!
# Gadgets for simulating a game inside one SCL sentence

Lemmas on the evaluation game of an arbitrary formula `θ`, mostly at positions of polarity `+`.
Each says, for both players at once, when a position at a given kind of node is in a player's
attractor. Manuscript 010 simulates a race of two evaluation games inside a single sentence; these
are its building blocks.

* `mem_attr_claimFree`: claim-free subformulas are determined, and Tarski truth decides who wins.
* Composite gadgets: lists of disjuncts (`disjList`), existential prefixes (`exList`), register
  updates (`setBits`), guarded continuations (`conj α K`) and literal tests
  `(α ∧ U) ∨ (¬α ∧ W)` (`litTest`).
* `ref_of_labelFree`: a claim below an `L`-labelled node whose body has no labels refers to that
  node.

**Not yet author-audited** (the gadget definitions).
-/

universe u

namespace Dissertation

namespace SCL

open Formula

variable {τ : Vocab} {V : Type} {A : Type u}

/-! ### Gadget formulas -/

section Defs

/-- The disjunction (at polarity `+` a node of the Verifier) or the conjunction (a node of the
Falsifier). -/
def binop : Player → Formula τ V → Formula τ V → Formula τ V
  | .ver, a, b => disj a b
  | .fal, a, b => conj a b

/-- The existential (Verifier) or the universal (Falsifier) quantifier. -/
def quant : Player → V → Formula τ V → Formula τ V
  | .ver, x, χ => ex x χ
  | .fal, x, χ => all x χ

/-- The literal test `(α ∧ U) ∨ (¬α ∧ W)` (manuscript 010). -/
def litTest (α U W : Formula τ V) : Formula τ V := disj (conj α U) (conj (neg α) W)

/-- `d₀ ∨ (d₁ ∨ ⋯ ∨ (dₙ₋₁ ∨ ff))`. -/
def disjList (ff : Formula τ V) : List (Formula τ V) → Formula τ V
  | [] => ff
  | d :: ds => disj d (disjList ff ds)

/-- `d₀ ∧ (d₁ ∧ ⋯ ∧ (dₙ₋₁ ∧ tt))`. -/
def conjList (tt : Formula τ V) : List (Formula τ V) → Formula τ V
  | [] => tt
  | d :: ds => conj d (conjList tt ds)

/-- `∃x₀ ∃x₁ ⋯ χ`. -/
def exList : List V → Formula τ V → Formula τ V
  | [], χ => χ
  | x :: xs, χ => ex x (exList xs χ)

/-- Set the registers `bit j`, for `j` in the list, to the value of `o` if `j = k` and to the value
of `z` otherwise: `∃bit j (bit j = v ∧ ⋯ χ)`. -/
def setBits (bit : ℕ → V) (z o : V) (k : ℕ) : List ℕ → Formula τ V → Formula τ V
  | [], χ => χ
  | j :: js, χ => ex (bit j) (conj (eq (bit j) (if j = k then o else z)) (setBits bit z o k js χ))

/-- The path through `setBits` over `n` registers. -/
def sbPath : ℕ → List Bool
  | 0 => []
  | n + 1 => false :: true :: sbPath n

/-- The assignment after `setBits`. -/
def setAsg [DecidableEq V] (bit : ℕ → V) (z o : V) (k : ℕ) : List ℕ → (V → A) → (V → A)
  | [], S => S
  | j :: js, S => setAsg bit z o k js (Function.update S (bit j) (if j = k then S o else S z))

/-- Formulas without labels. -/
def Formula.LabelFree : Formula τ V → Prop
  | rel _ _ => True
  | eq _ _ => True
  | claim _ => True
  | neg φ => φ.LabelFree
  | conj φ ψ => φ.LabelFree ∧ ψ.LabelFree
  | disj φ ψ => φ.LabelFree ∧ ψ.LabelFree
  | ex _ φ => φ.LabelFree
  | all _ φ => φ.LabelFree
  | label _ _ => False

end Defs

/-! ### Syntax -/

theorem subAt_child {θ ψ χ : Formula τ V} {p : List Bool} {b : Bool} (h : θ.subAt p = some ψ)
    (hc : ψ.child b = some χ) : θ.subAt (p ++ [b]) = some χ := by
  rw [subAt_snoc_of_eq h]; exact hc

theorem Formula.LabelFree.child {ψ χ : Formula τ V} (h : ψ.LabelFree) {b : Bool}
    (hc : ψ.child b = some χ) : χ.LabelFree := by
  cases ψ <;> cases b <;> simp only [Formula.child, Option.some.injEq, reduceCtorEq] at hc <;>
    subst hc <;> simp_all [Formula.LabelFree]

theorem Formula.LabelFree.subAt {ψ χ : Formula τ V} (h : ψ.LabelFree) {w : List Bool}
    (hs : ψ.subAt w = some χ) : χ.LabelFree := by
  induction w generalizing ψ with
  | nil => simp only [subAt_nil, Option.some.injEq] at hs; exact hs ▸ h
  | cons b w ih =>
    simp only [Formula.subAt] at hs
    cases hc : ψ.child b with
    | none => simp [hc] at hs
    | some θ =>
      simp only [hc, Option.bind_some] at hs
      exact ih (h.child hc) hs

theorem Formula.LabelFree.isLabelOf {χ : Formula τ V} (h : χ.LabelFree) (L : ℕ) :
    χ.isLabelOf L = false := by
  cases χ <;> simp_all [Formula.LabelFree, Formula.isLabelOf]

theorem find?_take_of {p : List Bool} {f : List Bool → Bool} {m : ℕ} (hfm : f (p.take m) = true)
    (hgt : ∀ k, m < k → k < p.length → f (p.take k) = false) :
    ∀ n, m < n → n ≤ p.length → ((List.range n).reverse.map p.take).find? f = some (p.take m) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hmn hn
    rw [List.range_succ, List.reverse_append, List.map_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append]
    by_cases hnm : n = m
    · subst hnm
      exact List.find?_cons_of_pos hfm
    · have hn : ¬ f (p.take n) = true := by rw [hgt n (by omega) (by omega)]; decide
      rw [List.find?_cons_of_neg hn]
      exact ih (by omega) (by omega)

/-- A claim below an `L`-labelled node with a label-free body refers to that node. -/
theorem ref_of_labelFree {θ body : Formula τ V} {pL : List Bool} {L : ℕ}
    (hL : θ.subAt pL = some (label L body)) (hb : body.LabelFree) (w : List Bool) :
    ref θ L (pL ++ false :: w) = some pL := by
  have htake : (pL ++ false :: w).take pL.length = pL := by simp
  have h1 : (fun q => ((θ.subAt q).map (isLabelOf L)).getD false)
      ((pL ++ false :: w).take pL.length) = true := by
    simp [htake, hL, isLabelOf]
  have h2 : ∀ k, pL.length < k → k < (pL ++ false :: w).length →
      (fun q => ((θ.subAt q).map (isLabelOf L)).getD false) ((pL ++ false :: w).take k) = false := by
    intro k hk hkl
    obtain ⟨j, rfl⟩ : ∃ j, k = pL.length + j + 1 := ⟨k - pL.length - 1, by omega⟩
    have hk' : (pL ++ false :: w).take (pL.length + j + 1) = pL ++ false :: w.take j := by
      rw [List.take_append, List.take_of_length_le (by omega),
        show pL.length + j + 1 - pL.length = j + 1 by omega, List.take_succ_cons]
    simp only
    rw [hk', subAt_append, hL]
    simp only [Option.bind_some, Formula.subAt, Formula.child]
    cases hs : body.subAt (w.take j) with
    | none => rfl
    | some ν => simp [(hb.subAt hs).isLabelOf L]
  have key := find?_take_of (p := pL ++ false :: w)
    (f := fun q => ((θ.subAt q).map (isLabelOf L)).getD false) (m := pL.length) h1 h2 _
    (by simp) le_rfl
  unfold ref
  rw [key, htake]

theorem subAt_disjList_cons {ff d : Formula τ V} {ds : List (Formula τ V)} {θ : Formula τ V}
    {p : List Bool} (h : θ.subAt p = some (disjList ff (d :: ds))) :
    θ.subAt (p ++ [false]) = some d ∧ θ.subAt (p ++ [true]) = some (disjList ff ds) :=
  ⟨subAt_child h rfl, subAt_child h rfl⟩

theorem subAt_disjList {ff : Formula τ V} {θ : Formula τ V} :
    ∀ (ds : List (Formula τ V)) (p : List Bool), θ.subAt p = some (disjList ff ds) →
      ∀ j (hj : j < ds.length), θ.subAt (p ++ List.replicate j true ++ [false]) = some ds[j]
  | [], _, _, j, hj => absurd hj (by simp)
  | d :: ds, p, h, 0, _ => by simpa using (subAt_disjList_cons h).1
  | d :: ds, p, h, j + 1, hj => by
    have := subAt_disjList ds (p ++ [true]) (subAt_disjList_cons h).2 j (by simpa using hj)
    simpa [List.replicate_succ, List.append_assoc] using this

theorem subAt_exList {θ χ : Formula τ V} :
    ∀ (xs : List V) (p : List Bool), θ.subAt p = some (exList xs χ) →
      θ.subAt (p ++ List.replicate xs.length false) = some χ
  | [], p, h => by simpa [exList] using h
  | x :: xs, p, h => by
    have := subAt_exList xs (p ++ [false]) (subAt_child h rfl)
    simpa [List.replicate_succ, List.append_assoc] using this

theorem subAt_setBits {θ χ : Formula τ V} {bit : ℕ → V} {z o : V} {k : ℕ} :
    ∀ (js : List ℕ) (p : List Bool), θ.subAt p = some (setBits bit z o k js χ) →
      θ.subAt (p ++ sbPath js.length) = some χ
  | [], p, h => by simpa [sbPath, setBits] using h
  | j :: js, p, h => by
    have := subAt_setBits js (p ++ [false] ++ [true]) (subAt_child (subAt_child h rfl) rfl)
    simpa [sbPath, List.append_assoc] using this

/-! ### Assignments after `setBits` -/

section SetAsg

variable [DecidableEq V] {bit : ℕ → V} {z o : V} {k : ℕ}

theorem setAsg_of_forall_ne : ∀ (js : List ℕ) (S : V → A) (y : V), (∀ j ∈ js, bit j ≠ y) →
    setAsg bit z o k js S y = S y
  | [], S, y, _ => rfl
  | j :: js, S, y, h => by
    simp only [setAsg]
    rw [setAsg_of_forall_ne js _ y fun j' hj' => h j' (List.mem_cons_of_mem _ hj')]
    exact Function.update_of_ne (h j List.mem_cons_self).symm _ _

theorem setAsg_bit (hinj : Function.Injective bit) (hz : ∀ j, bit j ≠ z) (ho : ∀ j, bit j ≠ o) :
    ∀ (js : List ℕ) (S : V → A) (i : ℕ), i ∈ js →
      setAsg bit z o k js S (bit i) = if i = k then S o else S z
  | [], S, i, h => absurd h List.not_mem_nil
  | j :: js, S, i, h => by
    simp only [setAsg]
    have hz' : Function.update S (bit j) (if j = k then S o else S z) z = S z :=
      Function.update_of_ne (hz j).symm _ _
    have ho' : Function.update S (bit j) (if j = k then S o else S z) o = S o :=
      Function.update_of_ne (ho j).symm _ _
    by_cases hi : i ∈ js
    · rw [setAsg_bit hinj hz ho js _ i hi, hz', ho']
    · rw [setAsg_of_forall_ne js _ (bit i) fun j' hj' h' => hi ((hinj h') ▸ hj')]
      have hij : i = j := by
        rcases List.mem_cons.1 h with h | h
        · exact h
        · exact absurd h hi
      subst hij
      simp

end SetAsg

/-! ### Moves and owners at the nodes of `θ` -/

section Nodes

variable [DecidableEq V] (I : τ.Interp A) {θ : Formula τ V} {p : List Bool}

/-- `Arena.mem_attr_iff_of_moves` for evaluation games, stated on `Pos V A`. -/
theorem scl_mem_attr_iff_of_moves {c : Pos V A} {β : Sort*} (f : β → Pos V A)
    (h : ∀ d : Pos V A, Move θ c d ↔ ∃ b, d = f b) (i : Player) :
    c ∈ (arena I θ).attr i ↔ (owner I θ c = i ∧ ∃ b, f b ∈ (arena I θ).attr i) ∨
      (owner I θ c ≠ i ∧ ∀ b, f b ∈ (arena I θ).attr i) :=
  (arena I θ).mem_attr_iff_of_moves f h

/-- `Arena.mem_attr_of_unique` for evaluation games, stated on `Pos V A`. -/
theorem scl_mem_attr_of_unique {c c' : Pos V A} (h : ∀ d : Pos V A, Move θ c d ↔ d = c')
    (i : Player) : c ∈ (arena I θ).attr i ↔ c' ∈ (arena I θ).attr i :=
  (arena I θ).mem_attr_of_unique h

theorem mem_attr_label {L : ℕ} {χ : Formula τ V} (h : θ.subAt p = some (label L χ)) (S : V → A)
    (pol : Bool) (i : Player) :
    (⟨p, S, pol⟩ : Pos V A) ∈ (arena I θ).attr i ↔
      (⟨p ++ [false], S, pol⟩ : Pos V A) ∈ (arena I θ).attr i :=
  scl_mem_attr_of_unique I (fun d => by simp [Move, h]) i

theorem mem_attr_claim {L : ℕ} {q : List Bool} (h : θ.subAt p = some (claim L))
    (hr : ref θ L p = some q) (S : V → A) (pol : Bool) (i : Player) :
    (⟨p, S, pol⟩ : Pos V A) ∈ (arena I θ).attr i ↔ (⟨q, S, pol⟩ : Pos V A) ∈ (arena I θ).attr i :=
  scl_mem_attr_of_unique I (fun d => by simp only [Move, h, hr]) i

theorem mem_attr_binop {o : Player} {a b : Formula τ V} (h : θ.subAt p = some (binop o a b))
    (S : V → A) (i : Player) :
    (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔
      (o = i ∧ ∃ c, (⟨p ++ [c], S, true⟩ : Pos V A) ∈ (arena I θ).attr i) ∨
      (o ≠ i ∧ ∀ c, (⟨p ++ [c], S, true⟩ : Pos V A) ∈ (arena I θ).attr i) := by
  have hmv : ∀ d : Pos V A, Move θ ⟨p, S, true⟩ d ↔ ∃ c, d = (⟨p ++ [c], S, true⟩ : Pos V A) := by
    intro d
    cases o <;> simp only [binop] at h <;> simp only [Move, h]
  have ho : owner I θ ⟨p, S, true⟩ = o := by
    cases o <;> simp only [binop] at h <;> simp [owner, h]
  rw [scl_mem_attr_iff_of_moves I _ hmv i, ho]

theorem mem_attr_quant {o : Player} {x : V} {χ : Formula τ V} (h : θ.subAt p = some (quant o x χ))
    (S : V → A) (i : Player) :
    (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔
      (o = i ∧ ∃ a, (⟨p ++ [false], Function.update S x a, true⟩ : Pos V A) ∈ (arena I θ).attr i) ∨
      (o ≠ i ∧ ∀ a, (⟨p ++ [false], Function.update S x a, true⟩ : Pos V A) ∈ (arena I θ).attr i) := by
  have hmv : ∀ d : Pos V A, Move θ ⟨p, S, true⟩ d ↔
      ∃ a, d = (⟨p ++ [false], Function.update S x a, true⟩ : Pos V A) := by
    intro d
    cases o <;> simp only [quant] at h <;> simp only [Move, h]
  have ho : owner I θ ⟨p, S, true⟩ = o := by
    cases o <;> simp only [quant] at h <;> simp [owner, h]
  rw [scl_mem_attr_iff_of_moves I _ hmv i, ho]

theorem mem_attr_disj {a b : Formula τ V} (h : θ.subAt p = some (disj a b)) (S : V → A)
    (i : Player) :
    (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔
      (Player.ver = i ∧ ∃ c, (⟨p ++ [c], S, true⟩ : Pos V A) ∈ (arena I θ).attr i) ∨
      (Player.ver ≠ i ∧ ∀ c, (⟨p ++ [c], S, true⟩ : Pos V A) ∈ (arena I θ).attr i) :=
  mem_attr_binop (o := .ver) I h S i

theorem mem_attr_conj {a b : Formula τ V} (h : θ.subAt p = some (conj a b)) (S : V → A)
    (i : Player) :
    (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔
      (Player.fal = i ∧ ∃ c, (⟨p ++ [c], S, true⟩ : Pos V A) ∈ (arena I θ).attr i) ∨
      (Player.fal ≠ i ∧ ∀ c, (⟨p ++ [c], S, true⟩ : Pos V A) ∈ (arena I θ).attr i) :=
  mem_attr_binop (o := .fal) I h S i

theorem mem_attr_ex {x : V} {χ : Formula τ V} (h : θ.subAt p = some (ex x χ)) (S : V → A)
    (i : Player) :
    (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔
      (Player.ver = i ∧ ∃ a, (⟨p ++ [false], Function.update S x a, true⟩ : Pos V A) ∈ (arena I θ).attr i) ∨
      (Player.ver ≠ i ∧ ∀ a, (⟨p ++ [false], Function.update S x a, true⟩ : Pos V A) ∈ (arena I θ).attr i) :=
  mem_attr_quant (o := .ver) I h S i

/-! ### Claim-free subformulas -/

/-- Positions at claim-free subformulas are determined. -/
theorem claimFree_determined :
    ∀ (α : Formula τ V) (p : List Bool), θ.subAt p = some α → α.ClaimFree →
      ∀ (S : V → A) (pol : Bool), (⟨p, S, pol⟩ : Pos V A) ∈ (arena I θ).attr .ver ∨
        (⟨p, S, pol⟩ : Pos V A) ∈ (arena I θ).attr .fal := by
  intro α
  induction α with
  | rel R xs =>
    intro p hs _ S pol
    exact (arena I θ).determined_of_moves .ver fun w hw => absurd hw (by simp [arena, Move, hs])
  | eq x y =>
    intro p hs _ S pol
    exact (arena I θ).determined_of_moves .ver fun w hw => absurd hw (by simp [arena, Move, hs])
  | neg χ ih =>
    intro p hs hcf S pol
    refine (arena I θ).determined_of_moves .ver fun w hw => ?_
    have hw' : w = ⟨p ++ [false], S, !pol⟩ := by simpa [arena, Move, hs] using hw
    subst hw'
    exact ih _ (subAt_child hs rfl) hcf S _
  | conj χ₁ χ₂ ih₁ ih₂ =>
    intro p hs hcf S pol
    refine (arena I θ).determined_of_moves .ver fun w hw => ?_
    obtain ⟨b, rfl⟩ : ∃ b, w = ⟨p ++ [b], S, pol⟩ := by simpa [arena, Move, hs] using hw
    cases b
    · exact ih₁ _ (subAt_child hs rfl) hcf.1 S pol
    · exact ih₂ _ (subAt_child hs rfl) hcf.2 S pol
  | disj χ₁ χ₂ ih₁ ih₂ =>
    intro p hs hcf S pol
    refine (arena I θ).determined_of_moves .ver fun w hw => ?_
    obtain ⟨b, rfl⟩ : ∃ b, w = ⟨p ++ [b], S, pol⟩ := by simpa [arena, Move, hs] using hw
    cases b
    · exact ih₁ _ (subAt_child hs rfl) hcf.1 S pol
    · exact ih₂ _ (subAt_child hs rfl) hcf.2 S pol
  | ex x χ ih =>
    intro p hs hcf S pol
    refine (arena I θ).determined_of_moves .ver fun w hw => ?_
    obtain ⟨a, rfl⟩ : ∃ a, w = ⟨p ++ [false], Function.update S x a, pol⟩ := by
      simpa [arena, Move, hs] using hw
    exact ih _ (subAt_child hs rfl) hcf _ pol
  | all x χ ih =>
    intro p hs hcf S pol
    refine (arena I θ).determined_of_moves .ver fun w hw => ?_
    obtain ⟨a, rfl⟩ : ∃ a, w = ⟨p ++ [false], Function.update S x a, pol⟩ := by
      simpa [arena, Move, hs] using hw
    exact ih _ (subAt_child hs rfl) hcf _ pol
  | claim L =>
    intro p _ hcf
    exact hcf.elim
  | label L χ ih =>
    intro p hs hcf S pol
    refine (arena I θ).determined_of_moves .ver fun w hw => ?_
    have hw' : w = ⟨p ++ [false], S, pol⟩ := by simpa [arena, Move, hs] using hw
    subst hw'
    exact ih _ (subAt_child hs rfl) hcf S _

/-- **Claim-free subformulas.** A position at a claim-free occurrence `α` is won by the Verifier
iff `α` is true and the polarity is `+` or `α` is false and the polarity is `−`, and by the
Falsifier otherwise. -/
theorem mem_attr_claimFree {α : Formula τ V} (hs : θ.subAt p = some α) (hcf : α.ClaimFree)
    (S : V → A) (pol : Bool) (i : Player) :
    (⟨p, S, pol⟩ : Pos V A) ∈ (arena I θ).attr i ↔ ((α.Sat I S ↔ pol = true) ↔ i = .ver) := by
  have hV := mem_attr_iff_sat I θ α p hs hcf S pol
  cases i
  · simpa using hV
  · constructor
    · intro h
      have hn : (⟨p, S, pol⟩ : Pos V A) ∉ (arena I θ).attr .ver :=
        fun h' => (arena I θ).not_mem_attr_opp h' h
      rw [hV] at hn
      simpa using hn
    · intro h
      rcases claimFree_determined I _ p hs hcf S pol with h' | h'
      · exact absurd (hV.1 h') (by simpa using h)
      · exact h'

/-- A claim-free subformula at polarity `+`. -/
theorem mem_attr_claimFree_pos {α : Formula τ V} (hs : θ.subAt p = some α) (hcf : α.ClaimFree)
    (S : V → A) (i : Player) :
    (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔ (α.Sat I S ↔ i = .ver) := by
  rw [mem_attr_claimFree I hs hcf S true i]
  simp

/-! ### Composite gadgets -/

/-- A guarded continuation `α ∧ K` with a true guard. -/
theorem mem_attr_conjTest_of_sat {α K : Formula τ V} (h : θ.subAt p = some (conj α K))
    (hα : α.ClaimFree) {S : V → A} (hs : α.Sat I S) (i : Player) :
    (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔
      (⟨p ++ [true], S, true⟩ : Pos V A) ∈ (arena I θ).attr i := by
  have h0 := mem_attr_claimFree_pos I (subAt_child (b := false) h rfl) hα S i
  rw [mem_attr_conj I h S i]
  constructor
  · rintro (⟨rfl, c, hc⟩ | ⟨hi, hall⟩)
    · cases c
      · exact absurd (h0.1 hc |>.1 hs) (by decide)
      · exact hc
    · exact hall true
  · intro hK
    cases i
    · refine Or.inr ⟨by decide, fun c => ?_⟩
      cases c
      · exact h0.2 (iff_of_true hs rfl)
      · exact hK
    · exact Or.inl ⟨rfl, true, hK⟩

/-- A guarded continuation `α ∧ K` with a false guard: the Falsifier wins. -/
theorem mem_attr_conjTest_of_not_sat {α K : Formula τ V} (h : θ.subAt p = some (conj α K))
    (hα : α.ClaimFree) {S : V → A} (hs : ¬ α.Sat I S) (i : Player) :
    (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔ i = .fal := by
  have h0 := mem_attr_claimFree_pos I (subAt_child (b := false) h rfl) hα S i
  rw [mem_attr_conj I h S i]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨hi, hall⟩)
    · rfl
    · exact absurd (h0.1 (hall false) |>.2 (by cases i <;> simp_all)) hs
  · rintro rfl
    exact Or.inl ⟨rfl, false, h0.2 (iff_of_false hs (by decide))⟩

/-- The literal test with a true literal continues with `U`. -/
theorem mem_attr_litTest_of_sat {α U W : Formula τ V} (h : θ.subAt p = some (litTest α U W))
    (hα : α.ClaimFree) {S : V → A} (hs : α.Sat I S) (i : Player) :
    (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔
      (⟨p ++ [false, true], S, true⟩ : Pos V A) ∈ (arena I θ).attr i := by
  have hl : θ.subAt (p ++ [false]) = some (conj α U) := subAt_child h rfl
  have hr : θ.subAt (p ++ [true]) = some (conj (neg α) W) := subAt_child h rfl
  have e1 := mem_attr_conjTest_of_sat I hl hα hs i
  have e2 := mem_attr_conjTest_of_not_sat I hr (α := neg α) (S := S) hα (by simp [Formula.Sat, hs]) i
  rw [List.append_assoc] at e1
  simp only [List.singleton_append] at e1
  rw [mem_attr_disj I h S i]
  constructor
  · rintro (⟨rfl, c, hc⟩ | ⟨hi, hall⟩)
    · cases c
      · exact e1.1 hc
      · exact absurd (e2.1 hc) (by decide)
    · exact e1.1 (hall false)
  · intro hU
    cases i
    · exact Or.inl ⟨rfl, false, e1.2 hU⟩
    · refine Or.inr ⟨by decide, fun c => ?_⟩
      cases c
      · exact e1.2 hU
      · exact e2.2 rfl

/-- The literal test with a false literal continues with `W`. -/
theorem mem_attr_litTest_of_not_sat {α U W : Formula τ V} (h : θ.subAt p = some (litTest α U W))
    (hα : α.ClaimFree) {S : V → A} (hs : ¬ α.Sat I S) (i : Player) :
    (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔
      (⟨p ++ [true, true], S, true⟩ : Pos V A) ∈ (arena I θ).attr i := by
  have hl : θ.subAt (p ++ [false]) = some (conj α U) := subAt_child h rfl
  have hr : θ.subAt (p ++ [true]) = some (conj (neg α) W) := subAt_child h rfl
  have e1 := mem_attr_conjTest_of_not_sat I hl hα hs i
  have e2 := mem_attr_conjTest_of_sat I hr (α := neg α) (S := S) hα (by simp [Formula.Sat, hs]) i
  rw [List.append_assoc] at e2
  simp only [List.singleton_append] at e2
  rw [mem_attr_disj I h S i]
  constructor
  · rintro (⟨rfl, c, hc⟩ | ⟨hi, hall⟩)
    · cases c
      · exact absurd (e1.1 hc) (by decide)
      · exact e2.1 hc
    · exact e2.1 (hall true)
  · intro hW
    cases i
    · exact Or.inl ⟨rfl, true, e2.2 hW⟩
    · refine Or.inr ⟨by decide, fun c => ?_⟩
      cases c
      · exact e1.2 rfl
      · exact e2.2 hW

/-- **Register updates.** `setBits` is passed through as if the registers were assigned. -/
theorem mem_attr_setBits {bit : ℕ → V} {z o : V} {k : ℕ} (hz : ∀ j, bit j ≠ z)
    (ho : ∀ j, bit j ≠ o) {χ : Formula τ V} :
    ∀ (js : List ℕ) (p : List Bool), θ.subAt p = some (setBits bit z o k js χ) →
      ∀ (S : V → A) (i : Player),
        ((⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔
          (⟨p ++ sbPath js.length, setAsg bit z o k js S, true⟩ : Pos V A) ∈ (arena I θ).attr i)
  | [], p, h, S, i => by simp [sbPath, setAsg]
  | j :: js, p, h, S, i => by
    set v := if j = k then o else z with hv
    have hc : θ.subAt (p ++ [false]) =
        some (conj (eq (bit j) v) (setBits bit z o k js χ)) := subAt_child h rfl
    have hrest : θ.subAt (p ++ [false] ++ [true]) = some (setBits bit z o k js χ) :=
      subAt_child hc rfl
    have hval : (if j = k then S o else S z) = S v := by rw [hv]; split_ifs <;> rfl
    have hbv : bit j ≠ v := by rw [hv]; split_ifs; exacts [ho j, hz j]
    -- after choosing the value `a`, the guard is `a = S v`
    have hguard : ∀ a, (eq (bit j) v : Formula τ V).Sat I (Function.update S (bit j) a) ↔ a = S v := by
      intro a
      simp only [Formula.Sat, Function.update_self, Function.update_of_ne hbv.symm]
    have IH := mem_attr_setBits hz ho js (p ++ [false] ++ [true]) hrest
    have htarget : p ++ sbPath (j :: js).length = p ++ [false] ++ [true] ++ sbPath js.length := by
      simp [sbPath, List.append_assoc]
    rw [mem_attr_ex I h S i, htarget]
    simp only [setAsg, hval]
    constructor
    · rintro (⟨rfl, a, ha⟩ | ⟨hi, hall⟩)
      · by_cases haS : a = S v
        · subst haS
          exact (IH _ _).1 ((mem_attr_conjTest_of_sat I hc (by trivial) ((hguard _).2 rfl) _).1 ha)
        · exact absurd ((mem_attr_conjTest_of_not_sat I hc (by trivial)
            (fun h' => haS ((hguard a).1 h')) _).1 ha) (by decide)
      · exact (IH _ _).1 ((mem_attr_conjTest_of_sat I hc (by trivial) ((hguard _).2 rfl) _).1
          (hall (S v)))
    · intro hK
      have hK' := (mem_attr_conjTest_of_sat I hc (by trivial) ((hguard (S v)).2 rfl) i).2
        ((IH _ _).2 hK)
      cases i
      · exact Or.inl ⟨rfl, S v, hK'⟩
      · refine Or.inr ⟨by decide, fun a => ?_⟩
        by_cases haS : a = S v
        · subst haS; exact hK'
        · exact (mem_attr_conjTest_of_not_sat I hc (by trivial)
            (fun h' => haS ((hguard a).1 h')) _).2 rfl

/-- **Lists of disjuncts** ending in a false claim-free formula. -/
theorem mem_attr_disjList {ff : Formula τ V} (hcf : ff.ClaimFree) (hff : ∀ S : V → A, ¬ ff.Sat I S) :
    ∀ (ds : List (Formula τ V)) (p : List Bool), θ.subAt p = some (disjList ff ds) →
      ∀ (S : V → A) (i : Player),
        ((⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr i ↔
          (i = .ver ∧ ∃ j < ds.length,
              (⟨p ++ List.replicate j true ++ [false], S, true⟩ : Pos V A) ∈ (arena I θ).attr i) ∨
            (i = .fal ∧ ∀ j < ds.length,
              (⟨p ++ List.replicate j true ++ [false], S, true⟩ : Pos V A) ∈ (arena I θ).attr i))
  | [], p, h, S, i => by
    rw [mem_attr_claimFree_pos I h hcf S i]
    cases i <;> simp [hff S, disjList]
  | d :: ds, p, h, S, i => by
    have IH := mem_attr_disjList hcf hff ds (p ++ [true]) (subAt_disjList_cons h).2 S i
    have hshift : ∀ j, p ++ [true] ++ List.replicate j true ++ [false] =
        p ++ List.replicate (j + 1) true ++ [false] := by
      intro j; simp [List.replicate_succ, List.append_assoc]
    simp only [hshift] at IH
    rw [mem_attr_disj I h S i]
    have h0 : p ++ [false] = p ++ List.replicate 0 true ++ [false] := by simp
    cases i
    · simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, reduceCtorEq,
        and_false] at IH ⊢
      constructor
      · rintro ⟨c, hc⟩
        cases c
        · exact ⟨0, by simp, h0 ▸ hc⟩
        · obtain ⟨j, hj, hj'⟩ := IH.1 hc
          exact ⟨j + 1, by simp; omega, hj'⟩
      · rintro ⟨j, hj, hj'⟩
        cases j with
        | zero => exact ⟨false, by simpa using hj'⟩
        | succ j => exact ⟨true, IH.2 ⟨j, by simp at hj; omega, hj'⟩⟩
    · simp only [reduceCtorEq, false_and, ne_eq, not_false_eq_true, true_and, false_or] at IH ⊢
      constructor
      · intro hall j hj
        cases j with
        | zero => simpa using hall false
        | succ j => exact IH.1 (hall true) j (by simp at hj; omega)
      · intro hall c
        cases c
        · simpa using hall 0 (by simp)
        · exact IH.2 fun j hj => hall (j + 1) (by simp; omega)

/-- **Existential prefixes**, for the Verifier: she may choose any values. -/
theorem mem_attr_exList_ver {χ : Formula τ V} :
    ∀ (xs : List V) (p : List Bool), θ.subAt p = some (exList xs χ) → ∀ (S S' : V → A),
      (∀ y, y ∉ xs → S' y = S y) →
      (⟨p ++ List.replicate xs.length false, S', true⟩ : Pos V A) ∈ (arena I θ).attr .ver →
      (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr .ver
  | [], p, h, S, S', hS, hw => by
    have : S' = S := funext fun y => hS y List.not_mem_nil
    subst this; simpa using hw
  | x :: xs, p, h, S, S', hS, hw => by
    refine (mem_attr_ex I h S .ver).2 (Or.inl ⟨rfl, S' x, ?_⟩)
    refine mem_attr_exList_ver xs (p ++ [false]) (subAt_child h rfl) _ S' (fun y hy => ?_) ?_
    · by_cases hyx : y = x
      · subst hyx; simp
      · rw [Function.update_of_ne hyx]
        exact hS y (by simp [hyx, hy])
    · simpa [List.replicate_succ, List.append_assoc] using hw

/-- **Existential prefixes**, for the Falsifier: he wins if he wins after every choice. -/
theorem mem_attr_exList_fal {χ : Formula τ V} :
    ∀ (xs : List V) (p : List Bool), θ.subAt p = some (exList xs χ) → ∀ (S : V → A),
      (∀ S' : V → A, (∀ y, y ∉ xs → S' y = S y) →
        (⟨p ++ List.replicate xs.length false, S', true⟩ : Pos V A) ∈ (arena I θ).attr .fal) →
      (⟨p, S, true⟩ : Pos V A) ∈ (arena I θ).attr .fal
  | [], p, h, S, hall => by simpa using hall S fun _ _ => rfl
  | x :: xs, p, h, S, hall => by
    refine (mem_attr_ex I h S .fal).2 (Or.inr ⟨by decide, fun a => ?_⟩)
    refine mem_attr_exList_fal xs (p ++ [false]) (subAt_child h rfl) _ fun S' hS' => ?_
    have := hall S' fun y hy => by
      rw [hS' y (fun h' => hy (List.mem_cons_of_mem _ h'))]
      exact Function.update_of_ne (by rintro rfl; exact hy List.mem_cons_self) _ _
    simpa [List.replicate_succ, List.append_assoc] using this

end Nodes

end SCL

end Dissertation
