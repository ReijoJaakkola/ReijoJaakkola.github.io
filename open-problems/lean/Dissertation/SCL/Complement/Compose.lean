import Dissertation.SCL.Determined.Lift
import Dissertation.Games.Stages

/-!
# Composing evaluation games

Tools for computing the truth of a sentence assembled from first-order connectives and
self-contained parts.

* `ref_append`: a claim keeps its reference formula when its formula is placed in a context.
* `Formula.LabelClosed`: every claim lies below a label of its name (the label may be anywhere
  above it, inside the formula). Claim-free formulas are label-closed.
* `attr_shift`, `attr_at`: the evaluation game of a label-closed subformula, played inside a
  larger formula, is the evaluation game of the subformula alone.
* `holds_conj`, `holds_disj`, `holds_ex`, `holds_all` and their list versions: on label-closed
  parts, game truth commutes with the positive connectives and quantifiers.

**Not yet author-audited** (`LabelClosed`).
-/

universe u

namespace Dissertation

namespace SCL

open Formula

variable {τ : Vocab} {V : Type} {A : Type u}

/-! ### Reference formulas in a context -/

theorem find?_take_spec {p : List Bool} {f : List Bool → Bool} :
    ∀ (n : ℕ) (r : List Bool), ((List.range n).reverse.map p.take).find? f = some r →
      ∃ m < n, r = p.take m ∧ f (p.take m) = true ∧
        ∀ k, m < k → k < n → f (p.take k) = false := by
  intro n
  induction n with
  | zero => intro r h; simp at h
  | succ n ih =>
    intro r h
    rw [List.range_succ, List.reverse_append, List.map_append] at h
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append] at h
    by_cases hn : f (p.take n) = true
    · rw [List.find?_cons_of_pos hn] at h
      cases h
      exact ⟨n, Nat.lt_succ_self n, rfl, hn, fun k hk hk' => absurd hk' (by omega)⟩
    · rw [List.find?_cons_of_neg hn] at h
      obtain ⟨m, hm, rfl, hf, hgt⟩ := ih r h
      refine ⟨m, by omega, rfl, hf, fun k hk hk' => ?_⟩
      by_cases hkn : k = n
      · subst hkn
        simpa using hn
      · exact hgt k hk (by omega)

/-- The reference formula is the longest labelled strict prefix. -/
theorem ref_spec_max {φ : Formula τ V} {L : ℕ} {p q : List Bool} (h : ref φ L p = some q) :
    ∃ m < p.length, q = p.take m ∧
      ∀ k, m < k → k < p.length → ((φ.subAt (p.take k)).map (isLabelOf L)).getD false = false := by
  unfold ref at h
  obtain ⟨m, hm, rfl, -, hgt⟩ := find?_take_spec p.length q h
  exact ⟨m, hm, rfl, hgt⟩

theorem subAt_shift {θ χ : Formula τ V} {p : List Bool} (hp : θ.subAt p = some χ)
    (q : List Bool) : θ.subAt (p ++ q) = χ.subAt q := by
  rw [subAt_append, hp]
  rfl

/-- **A claim keeps its reference formula in a context.** -/
theorem ref_append {θ χ : Formula τ V} {p q q' : List Bool} {L : ℕ} (hp : θ.subAt p = some χ)
    (h : ref χ L q = some q') : ref θ L (p ++ q) = some (p ++ q') := by
  obtain ⟨m, hm, rfl, hgt⟩ := ref_spec_max h
  obtain ⟨-, -, ν, hν⟩ := ref_spec h
  have htake : ∀ k, (p ++ q).take (p.length + k) = p ++ q.take k := by
    intro k
    rw [List.take_append]
    simp
  have key := find?_take_of (p := p ++ q)
    (f := fun r => ((θ.subAt r).map (isLabelOf L)).getD false) (m := p.length + m)
    (by simp only [htake, subAt_shift hp, hν]; simp [isLabelOf]) ?_
    (p ++ q).length (by simp; omega) le_rfl
  · unfold ref
    rw [key, htake]
  · intro k hk hkl
    obtain ⟨j, rfl⟩ : ∃ j, k = p.length + j := ⟨k - p.length, by omega⟩
    simp only [htake, subAt_shift hp]
    exact hgt j (by omega) (by simp at hkl; omega)

/-! ### Label-closed formulas -/

/-- Every claim has an enclosing label of its name, inside the formula or among `Ls`. -/
def Formula.ClaimsBound : Formula τ V → List ℕ → Prop
  | rel _ _, _ => True
  | eq _ _, _ => True
  | claim L, Ls => L ∈ Ls
  | neg φ, Ls => φ.ClaimsBound Ls
  | conj φ ψ, Ls => φ.ClaimsBound Ls ∧ ψ.ClaimsBound Ls
  | disj φ ψ, Ls => φ.ClaimsBound Ls ∧ ψ.ClaimsBound Ls
  | ex _ φ, Ls => φ.ClaimsBound Ls
  | all _ φ, Ls => φ.ClaimsBound Ls
  | label L φ, Ls => φ.ClaimsBound (L :: Ls)

/-- **Label-closed**: every claim lies below a label of its name. -/
def Formula.LabelClosed (φ : Formula τ V) : Prop := φ.ClaimsBound []

theorem claimsBound_of_claimFree {φ : Formula τ V} (h : φ.ClaimFree) (Ls : List ℕ) :
    φ.ClaimsBound Ls := by
  induction φ generalizing Ls with
  | rel R xs => trivial
  | eq x y => trivial
  | claim L => exact h.elim
  | neg φ ih => exact ih h Ls
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1 Ls, ih₂ h.2 Ls⟩
  | disj φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1 Ls, ih₂ h.2 Ls⟩
  | ex x φ ih => exact ih h Ls
  | all x φ ih => exact ih h Ls
  | label L φ ih => exact ih h _

theorem labelClosed_of_claimFree {φ : Formula τ V} (h : φ.ClaimFree) : φ.LabelClosed :=
  claimsBound_of_claimFree h []

theorem claimsBound_child {φ χ : Formula τ V} {Ls : List ℕ} (h : φ.ClaimsBound Ls) {b : Bool}
    (hc : φ.child b = some χ) :
    ∃ Ls', χ.ClaimsBound Ls' ∧ ∀ L ∈ Ls', L ∈ Ls ∨ φ.isLabelOf L = true := by
  cases φ with
  | rel R xs => cases b <;> simp [child] at hc
  | eq x y => cases b <;> simp [child] at hc
  | claim L => cases b <;> simp [child] at hc
  | neg ψ =>
    cases b
    · simp only [child, Option.some.injEq] at hc
      subst hc
      exact ⟨Ls, h, fun L hL => Or.inl hL⟩
    · simp [child] at hc
  | ex x ψ =>
    cases b
    · simp only [child, Option.some.injEq] at hc
      subst hc
      exact ⟨Ls, h, fun L hL => Or.inl hL⟩
    · simp [child] at hc
  | all x ψ =>
    cases b
    · simp only [child, Option.some.injEq] at hc
      subst hc
      exact ⟨Ls, h, fun L hL => Or.inl hL⟩
    · simp [child] at hc
  | conj ψ₁ ψ₂ =>
    cases b
    · simp only [child, Option.some.injEq] at hc
      subst hc
      exact ⟨Ls, h.1, fun L hL => Or.inl hL⟩
    · simp only [child, Option.some.injEq] at hc
      subst hc
      exact ⟨Ls, h.2, fun L hL => Or.inl hL⟩
  | disj ψ₁ ψ₂ =>
    cases b
    · simp only [child, Option.some.injEq] at hc
      subst hc
      exact ⟨Ls, h.1, fun L hL => Or.inl hL⟩
    · simp only [child, Option.some.injEq] at hc
      subst hc
      exact ⟨Ls, h.2, fun L hL => Or.inl hL⟩
  | label L' ψ =>
    cases b
    · simp only [child, Option.some.injEq] at hc
      subst hc
      refine ⟨L' :: Ls, h, fun L hL => ?_⟩
      rcases List.mem_cons.1 hL with rfl | hL
      · right; simp [isLabelOf]
      · left; exact hL
    · simp [child] at hc

/-- A claim occurrence of a formula with `ClaimsBound Ls` refers to `Ls` or to a strict prefix. -/
theorem claimsBound_claim :
    ∀ (q : List Bool) {φ : Formula τ V} {Ls : List ℕ}, φ.ClaimsBound Ls → ∀ {L : ℕ},
      φ.subAt q = some (claim L) →
        L ∈ Ls ∨ ∃ r, r <+: q ∧ r.length < q.length ∧ ∃ ν, φ.subAt r = some (label L ν)
  | [], φ, Ls, h, L, hq => by
    simp only [subAt_nil, Option.some.injEq] at hq
    subst hq
    exact Or.inl h
  | b :: q, φ, Ls, h, L, hq => by
    cases hc : φ.child b with
    | none => simp [subAt, hc] at hq
    | some χ =>
      have hq' : χ.subAt q = some (claim L) := by simpa [subAt, hc] using hq
      obtain ⟨Ls', h', hLs'⟩ := claimsBound_child h hc
      rcases claimsBound_claim q h' hq' with hL | ⟨r, hr, hlen, ν, hν⟩
      · rcases hLs' L hL with hL | hL
        · exact Or.inl hL
        · obtain ⟨ν, hν⟩ := isLabelOf_eq_true.1 hL
          exact Or.inr ⟨[], List.nil_prefix, by simp, ν, by simp [hν]⟩
      · refine Or.inr ⟨b :: r, (List.prefix_cons_inj b).2 hr, by simp; omega, ν, ?_⟩
        simp [subAt, hc, hν]

/-- In a label-closed formula every claim has a reference formula. -/
theorem Formula.LabelClosed.ref_isSome {χ : Formula τ V} (h : χ.LabelClosed) {q : List Bool}
    {L : ℕ} (hq : χ.subAt q = some (claim L)) : ∃ q', ref χ L q = some q' := by
  rcases claimsBound_claim q h hq with hL | ⟨r, hr, hlen, ν, hν⟩
  · exact absurd hL List.not_mem_nil
  · have hmem : r ∈ (List.range q.length).reverse.map q.take := by
      simp only [List.mem_map, List.mem_reverse, List.mem_range]
      exact ⟨r.length, hlen, (List.prefix_iff_eq_take.1 hr).symm⟩
    have hf : ((χ.subAt r).map (isLabelOf L)).getD false = true := by simp [hν, isLabelOf]
    unfold ref
    exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨r, hmem, hf⟩)

/-! ### Subgames of label-closed subformulas -/

/-- Shift a position of the game of a subformula into the game of the whole formula. -/
def shiftPos (p : List Bool) (c : Pos V A) : Pos V A := ⟨p ++ c.path, c.asg, c.pol⟩

theorem owner_congr (I : τ.Interp A) {θ χ : Formula τ V} {c c' : Pos V A}
    (h : θ.subAt c'.path = χ.subAt c.path) (ha : c'.asg = c.asg) (hpol : c'.pol = c.pol) :
    owner I θ c' = owner I χ c := by
  unfold owner
  rw [h, ha, hpol]

theorem owner_shift (I : τ.Interp A) {θ χ : Formula τ V} {p : List Bool}
    (hp : θ.subAt p = some χ) (c : Pos V A) : owner I θ (shiftPos p c) = owner I χ c :=
  owner_congr I (subAt_shift hp c.path) rfl rfl

/-- `∀x₀ ∀x₁ ⋯ χ`. -/
def allList : List V → Formula τ V → Formula τ V
  | [], χ => χ
  | x :: xs, χ => all x (allList xs χ)

theorem labelClosed_conj {a b : Formula τ V} (ha : a.LabelClosed) (hb : b.LabelClosed) :
    (conj a b).LabelClosed := ⟨ha, hb⟩

theorem labelClosed_disj {a b : Formula τ V} (ha : a.LabelClosed) (hb : b.LabelClosed) :
    (disj a b).LabelClosed := ⟨ha, hb⟩

theorem labelClosed_ex {a : Formula τ V} (ha : a.LabelClosed) (x : V) : (ex x a).LabelClosed := ha

theorem labelClosed_all {a : Formula τ V} (ha : a.LabelClosed) (x : V) : (all x a).LabelClosed := ha

theorem labelClosed_label {a : Formula τ V} {L : ℕ} (ha : a.ClaimsBound [L]) :
    (label L a).LabelClosed := ha

theorem labelClosed_conjList {tt : Formula τ V} (htt : tt.LabelClosed) :
    ∀ ds : List (Formula τ V), (∀ d ∈ ds, d.LabelClosed) → (conjList tt ds).LabelClosed
  | [], _ => htt
  | d :: ds, h => labelClosed_conj (h d List.mem_cons_self)
      (labelClosed_conjList htt ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))

theorem labelClosed_disjList {ff : Formula τ V} (hff : ff.LabelClosed) :
    ∀ ds : List (Formula τ V), (∀ d ∈ ds, d.LabelClosed) → (disjList ff ds).LabelClosed
  | [], _ => hff
  | d :: ds, h => labelClosed_disj (h d List.mem_cons_self)
      (labelClosed_disjList hff ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))

theorem labelClosed_exList {χ : Formula τ V} (hχ : χ.LabelClosed) :
    ∀ xs : List V, (exList xs χ).LabelClosed
  | [] => hχ
  | x :: xs => labelClosed_ex (labelClosed_exList hχ xs) x

theorem labelClosed_allList {χ : Formula τ V} (hχ : χ.LabelClosed) :
    ∀ xs : List V, (allList xs χ).LabelClosed
  | [] => hχ
  | x :: xs => labelClosed_all (labelClosed_allList hχ xs) x

variable [DecidableEq V]

theorem move_shift {θ χ : Formula τ V} {p : List Bool} (hp : θ.subAt p = some χ)
    (hχ : χ.LabelClosed) (c d : Pos V A) :
    Move θ (shiftPos p c) d ↔ ∃ c', Move χ c c' ∧ d = shiftPos p c' := by
  obtain ⟨cp, ca, cpol⟩ := c
  have hs' : θ.subAt (p ++ cp) = χ.subAt cp := subAt_shift hp cp
  cases hs : χ.subAt cp with
  | none => simp [shiftPos, Move, hs', hs]
  | some ν =>
    cases ν with
    | rel R xs => simp [shiftPos, Move, hs', hs]
    | eq x y => simp [shiftPos, Move, hs', hs]
    | neg φ => simp [shiftPos, Move, hs', hs]
    | conj a b =>
      simp only [shiftPos, Move, hs', hs]
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨⟨cp ++ [b], ca, cpol⟩, ⟨b, rfl⟩, by simp⟩
      · rintro ⟨c', ⟨b, rfl⟩, rfl⟩
        exact ⟨b, by simp⟩
    | disj a b =>
      simp only [shiftPos, Move, hs', hs]
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨⟨cp ++ [b], ca, cpol⟩, ⟨b, rfl⟩, by simp⟩
      · rintro ⟨c', ⟨b, rfl⟩, rfl⟩
        exact ⟨b, by simp⟩
    | ex x φ =>
      simp only [shiftPos, Move, hs', hs]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨⟨cp ++ [false], Function.update ca x a, cpol⟩, ⟨a, rfl⟩, by simp⟩
      · rintro ⟨c', ⟨a, rfl⟩, rfl⟩
        exact ⟨a, by simp⟩
    | all x φ =>
      simp only [shiftPos, Move, hs', hs]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨⟨cp ++ [false], Function.update ca x a, cpol⟩, ⟨a, rfl⟩, by simp⟩
      · rintro ⟨c', ⟨a, rfl⟩, rfl⟩
        exact ⟨a, by simp⟩
    | claim L =>
      obtain ⟨q', hq'⟩ := hχ.ref_isSome hs
      simp [shiftPos, Move, hs', hs, hq', ref_append hp hq']
    | label L φ => simp [shiftPos, Move, hs', hs]

/-- **The subgame of a label-closed subformula** is its own evaluation game. -/
theorem attr_shift (I : τ.Interp A) {θ χ : Formula τ V} {p : List Bool}
    (hp : θ.subAt p = some χ) (hχ : χ.LabelClosed) (c : Pos V A) (i : Player) :
    shiftPos p c ∈ (arena I θ).attr i ↔ c ∈ (arena I χ).attr i := by
  constructor
  · intro h
    refine Arena.attr_transfer (G := arena I θ) (H := arena I χ)
      (Z := fun d c => d = shiftPos p c) ?_ ?_ ?_ _ c rfl h
    · rintro d c rfl
      exact owner_shift I hp c
    · rintro d c rfl d' hmv
      obtain ⟨c', hmv', rfl⟩ := (move_shift hp hχ c d').1 hmv
      exact ⟨c', hmv', rfl⟩
    · rintro d c rfl c' hmv
      exact ⟨shiftPos p c', (move_shift hp hχ c _).2 ⟨c', hmv, rfl⟩, rfl⟩
  · intro h
    refine Arena.attr_transfer (G := arena I χ) (H := arena I θ)
      (Z := fun c d => d = shiftPos p c) ?_ ?_ ?_ c _ rfl h
    · rintro c d rfl
      exact (owner_shift I hp c).symm
    · rintro c d rfl c' hmv
      exact ⟨shiftPos p c', (move_shift hp hχ c _).2 ⟨c', hmv, rfl⟩, rfl⟩
    · rintro c d rfl d' hmv
      obtain ⟨c', hmv', rfl⟩ := (move_shift hp hχ c d').1 hmv
      exact ⟨c', hmv', rfl⟩

theorem attr_at (I : τ.Interp A) {θ χ : Formula τ V} {p : List Bool} (hp : θ.subAt p = some χ)
    (hχ : χ.LabelClosed) (S : V → A) (pol : Bool) (i : Player) :
    (⟨p, S, pol⟩ : Pos V A) ∈ (arena I θ).attr i ↔ (⟨[], S, pol⟩ : Pos V A) ∈ (arena I χ).attr i := by
  have h := attr_shift I hp hχ (⟨[], S, pol⟩ : Pos V A) i
  simp only [shiftPos, List.append_nil] at h
  exact h

/-! ### Truth of composite formulas -/

theorem holds_child (I : τ.Interp A) {θ χ : Formula τ V} {b : Bool} (hc : θ.child b = some χ)
    (hχ : χ.LabelClosed) (S : V → A) :
    (⟨[] ++ [b], S, true⟩ : Pos V A) ∈ (arena I θ).attr .ver ↔ Holds I χ S := by
  rw [holds_iff_mem_attr, List.nil_append]
  exact attr_at I (θ := θ) (p := [b]) (by simp [subAt, hc]) hχ S true .ver

theorem holds_conj (I : τ.Interp A) {a b : Formula τ V} (ha : a.LabelClosed) (hb : b.LabelClosed)
    (S : V → A) : Holds I (conj a b) S ↔ Holds I a S ∧ Holds I b S := by
  rw [holds_iff_mem_attr, mem_attr_conj I (θ := conj a b) (p := []) rfl S .ver]
  have h0 := holds_child I (θ := conj a b) (b := false) rfl ha S
  have h1 := holds_child I (θ := conj a b) (b := true) rfl hb S
  constructor
  · rintro (⟨h, -⟩ | ⟨-, hall⟩)
    · cases h
    · exact ⟨h0.1 (hall false), h1.1 (hall true)⟩
  · rintro ⟨ha', hb'⟩
    refine Or.inr ⟨by decide, fun c => ?_⟩
    cases c
    · exact h0.2 ha'
    · exact h1.2 hb'

theorem holds_disj (I : τ.Interp A) {a b : Formula τ V} (ha : a.LabelClosed) (hb : b.LabelClosed)
    (S : V → A) : Holds I (disj a b) S ↔ Holds I a S ∨ Holds I b S := by
  rw [holds_iff_mem_attr, mem_attr_disj I (θ := disj a b) (p := []) rfl S .ver]
  have h0 := holds_child I (θ := disj a b) (b := false) rfl ha S
  have h1 := holds_child I (θ := disj a b) (b := true) rfl hb S
  constructor
  · rintro (⟨-, c, hc⟩ | ⟨h, -⟩)
    · cases c
      · exact Or.inl (h0.1 hc)
      · exact Or.inr (h1.1 hc)
    · exact absurd rfl h
  · rintro (h | h)
    · exact Or.inl ⟨rfl, false, h0.2 h⟩
    · exact Or.inl ⟨rfl, true, h1.2 h⟩

theorem holds_ex (I : τ.Interp A) {a : Formula τ V} (ha : a.LabelClosed) (x : V) (S : V → A) :
    Holds I (ex x a) S ↔ ∃ v, Holds I a (Function.update S x v) := by
  rw [holds_iff_mem_attr, mem_attr_ex I (θ := ex x a) (p := []) rfl S .ver]
  have h0 : ∀ v, (⟨[] ++ [false], Function.update S x v, true⟩ : Pos V A) ∈
      (arena I (ex x a)).attr .ver ↔ Holds I a (Function.update S x v) :=
    fun v => holds_child I (θ := ex x a) (b := false) rfl ha _
  constructor
  · rintro (⟨-, v, hv⟩ | ⟨h, -⟩)
    · exact ⟨v, (h0 v).1 hv⟩
    · exact absurd rfl h
  · rintro ⟨v, hv⟩
    exact Or.inl ⟨rfl, v, (h0 v).2 hv⟩

theorem holds_all (I : τ.Interp A) {a : Formula τ V} (ha : a.LabelClosed) (x : V) (S : V → A) :
    Holds I (all x a) S ↔ ∀ v, Holds I a (Function.update S x v) := by
  rw [holds_iff_mem_attr, mem_attr_quant I (o := .fal) (θ := all x a) (p := []) rfl S .ver]
  have h0 : ∀ v, (⟨[] ++ [false], Function.update S x v, true⟩ : Pos V A) ∈
      (arena I (all x a)).attr .ver ↔ Holds I a (Function.update S x v) :=
    fun v => holds_child I (θ := all x a) (b := false) rfl ha _
  constructor
  · rintro (⟨h, -⟩ | ⟨-, hall⟩)
    · cases h
    · exact fun v => (h0 v).1 (hall v)
  · intro h
    exact Or.inr ⟨by decide, fun v => (h0 v).2 (h v)⟩

theorem holds_conjList (I : τ.Interp A) {tt : Formula τ V} (htt : tt.LabelClosed) (S : V → A) :
    ∀ ds : List (Formula τ V), (∀ d ∈ ds, d.LabelClosed) →
      (Holds I (conjList tt ds) S ↔ Holds I tt S ∧ ∀ d ∈ ds, Holds I d S)
  | [], _ => by simp [conjList]
  | d :: ds, h => by
    have hd := h d List.mem_cons_self
    have hds : ∀ d' ∈ ds, d'.LabelClosed := fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
    rw [conjList, holds_conj I hd (labelClosed_conjList htt ds hds),
      holds_conjList I htt S ds hds, List.forall_mem_cons]
    tauto

theorem holds_disjList (I : τ.Interp A) {ff : Formula τ V} (hff : ff.LabelClosed) (S : V → A) :
    ∀ ds : List (Formula τ V), (∀ d ∈ ds, d.LabelClosed) →
      (Holds I (disjList ff ds) S ↔ Holds I ff S ∨ ∃ d ∈ ds, Holds I d S)
  | [], _ => by simp [disjList]
  | d :: ds, h => by
    have hd := h d List.mem_cons_self
    have hds : ∀ d' ∈ ds, d'.LabelClosed := fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
    rw [disjList, holds_disj I hd (labelClosed_disjList hff ds hds),
      holds_disjList I hff S ds hds]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem holds_exList (I : τ.Interp A) {χ : Formula τ V} (hχ : χ.LabelClosed) :
    ∀ (xs : List V) (S : V → A),
      Holds I (exList xs χ) S ↔ ∃ S' : V → A, (∀ y, y ∉ xs → S' y = S y) ∧ Holds I χ S'
  | [], S => by
    simp only [exList, List.not_mem_nil, not_false_eq_true, forall_const]
    constructor
    · intro h; exact ⟨S, fun _ => rfl, h⟩
    · rintro ⟨S', hS', h⟩
      have : S' = S := funext hS'
      subst this; exact h
  | x :: xs, S => by
    rw [exList, holds_ex I (labelClosed_exList hχ xs)]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨S', hS', h⟩ := (holds_exList I hχ xs _).1 hv
      refine ⟨S', fun y hy => ?_, h⟩
      have hyx : y ≠ x := fun h' => hy (by simp [h'])
      rw [hS' y (fun h' => hy (List.mem_cons_of_mem _ h'))]
      exact Function.update_of_ne hyx _ _
    · rintro ⟨S', hS', h⟩
      refine ⟨S' x, (holds_exList I hχ xs _).2 ⟨S', fun y hy => ?_, h⟩⟩
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [Function.update_of_ne hyx]
        exact hS' y (by simp [hyx, hy])

theorem holds_allList (I : τ.Interp A) {χ : Formula τ V} (hχ : χ.LabelClosed) :
    ∀ (xs : List V) (S : V → A),
      Holds I (allList xs χ) S ↔ ∀ S' : V → A, (∀ y, y ∉ xs → S' y = S y) → Holds I χ S'
  | [], S => by
    simp only [allList, List.not_mem_nil, not_false_eq_true, forall_const]
    constructor
    · intro h S' hS'
      have : S' = S := funext hS'
      subst this; exact h
    · intro h; exact h S fun _ => rfl
  | x :: xs, S => by
    rw [allList, holds_all I (labelClosed_allList hχ xs)]
    constructor
    · intro h S' hS'
      refine (holds_allList I hχ xs _).1 (h (S' x)) S' fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [Function.update_of_ne hyx]
        exact hS' y (by simp [hyx, hy])
    · intro h v
      refine (holds_allList I hχ xs _).2 fun S' hS' => h S' fun y hy => ?_
      have hyx : y ≠ x := fun h' => hy (by simp [h'])
      rw [hS' y (fun h' => hy (List.mem_cons_of_mem _ h'))]
      exact Function.update_of_ne hyx _ _

end SCL

end Dissertation
