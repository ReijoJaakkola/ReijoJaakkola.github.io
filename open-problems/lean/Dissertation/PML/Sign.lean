import Dissertation.PML.Elim
import Mathlib.Tactic.Ring

/-!
# Manuscript 003, Theorem `mod:th:sign`: eliminating relation complement

Layer 1 of the manuscript's Theorem `mod:th:sign`: a polynomial-size equisatisfiability reduction
`red` from `PML(p, s, ¬)` to `PML(p, s) + ⟨E⟩`. The construction is the manuscript's:

* Permutations commute with complement, so each diamond uses `π R` or `π ¬R` (`wordSign`). The
  translation `tr` replaces the two signs of `R` by independent symbols `R₊ = (R, true)` and
  `R₋ = (R, false)` and keeps the permutation.
* Each diamond `δ` has unary tests `L_{δ,i}` in native `R`-order (`Dia.test`): `¬t(δ)` at its
  source and the translated argument elsewhere. `B_δ` is the product of their extensions (`InB`).
* For every opposite-sign pair `δ, ε` over the same `R`, the formula
  `⋁ᵢ [U]¬(L_{δ,i} ∧ L_{ε,i})` (the manuscript's (1)) is conjoined (`pairCond`, `pairs`).

The converse direction is the manuscript's two-copy construction on `W × {0,1}` (`dbl`). Its
steps are isolated as lemmas:

* (a) `permitted_of_mem`: membership in `R_b` permits `b`;
* (b) `permitted_some`: by (1), at least one sign is permitted on every tuple;
* (c) `sgn_permitted`: the assigned sign (the unique permitted one, or the parity of the copy bits
  if both are permitted) is permitted;
* (d) `exists_lift`: for any copy of the source in any coordinate, every permitted sign has a lift
  with that source. Repeated worlds in the projected tuple cause no problem, since the copy bits
  of distinct coordinates are independent.

`red_spec`: `red φ` is complement-free, has length at most `6 (|φ| + 1)^4`, and is satisfiable iff
`φ` is. The manuscript's bound is "polynomial"; it counts at most `n²` pairs.

Not formalized (layer 2): that `red` runs in polynomial time, and the ExpTime lower bound, which
the manuscript takes from `PML(¬)` [arXiv Theorem 4].

**Not yet author-audited** (`tr`, `Dia.test`, `pairCond`, `red`).
-/

universe u

namespace Dissertation

namespace PML

variable {σ : Sig}

/-- The signed signature: `R₊ = (R, true)` and `R₋ = (R, false)` have the arity of `R`. -/
abbrev Sig.pm (σ : Sig) : Sig := ⟨σ.Sym × Bool, fun Rb => σ.nargs Rb.1⟩

namespace Fml

/-! ### Abbreviations -/

/-- `⊥ := P₀ ∧ ¬P₀`. -/
def bot : Fml σ := conj (prop 0) (neg (prop 0))

/-- `⊤ := ¬⊥`. -/
def top : Fml σ := neg bot

/-- `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)` (p. 65). -/
def disj (φ ψ : Fml σ) : Fml σ := neg (conj (neg φ) (neg ψ))

/-- The universal modality `[U]φ := ¬⟨E⟩¬φ` (written `A` in the manuscript). -/
def A (φ : Fml σ) : Fml σ := neg (E (neg φ))

/-- A finite conjunction. -/
def conjList : List (Fml σ) → Fml σ
  | [] => top
  | φ :: l => conj φ (conjList l)

/-- A finite disjunction. -/
def disjList : List (Fml σ) → Fml σ
  | [] => bot
  | φ :: l => disj φ (disjList l)

section Sem

variable {W : Type u} (M : Model σ W)

theorem sat_top (w : W) : top.Sat M w := by
  simp [top, bot, Sat]

theorem sat_bot (w : W) : ¬ bot.Sat M w := by
  simp [bot, Sat]

theorem sat_disj (φ ψ : Fml σ) (w : W) : (disj φ ψ).Sat M w ↔ φ.Sat M w ∨ ψ.Sat M w := by
  simp only [disj, Sat]; tauto

theorem sat_A (φ : Fml σ) (w : W) : (A φ).Sat M w ↔ ∀ v, φ.Sat M v := by
  simp [A, Sat]

theorem sat_conjList (w : W) : ∀ l : List (Fml σ), (conjList l).Sat M w ↔ ∀ φ ∈ l, φ.Sat M w
  | [] => by simp [conjList, sat_top]
  | φ :: l => by simp [conjList, Sat, sat_conjList w l]

theorem sat_disjList (w : W) : ∀ l : List (Fml σ), (disjList l).Sat M w ↔ ∃ φ ∈ l, φ.Sat M w
  | [] => by simp [disjList, sat_bot]
  | φ :: l => by simp [disjList, sat_disj, sat_disjList w l]

end Sem

theorem compFree_top : (top : Fml σ).CompFree := by simp [top, bot, CompFree]

theorem compFree_disj {φ ψ : Fml σ} (hφ : φ.CompFree) (hψ : ψ.CompFree) : (disj φ ψ).CompFree :=
  ⟨hφ, hψ⟩

theorem compFree_A {φ : Fml σ} (hφ : φ.CompFree) : (A φ).CompFree := hφ

theorem compFree_conjList : ∀ l : List (Fml σ), (∀ φ ∈ l, φ.CompFree) → (conjList l).CompFree
  | [], _ => compFree_top
  | φ :: l, h => ⟨h φ List.mem_cons_self,
      compFree_conjList l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem compFree_disjList : ∀ l : List (Fml σ), (∀ φ ∈ l, φ.CompFree) → (disjList l).CompFree
  | [], _ => by simp [disjList, bot, CompFree]
  | φ :: l, h => compFree_disj (h φ List.mem_cons_self)
      (compFree_disjList l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

theorem size_conjList_le (K : ℕ) :
    ∀ l : List (Fml σ), (∀ φ ∈ l, φ.size ≤ K) → (conjList l).size ≤ l.length * (K + 1) + 5
  | [], _ => by simp [conjList, top, bot, size]
  | φ :: l, h => by
    have h1 := h φ List.mem_cons_self
    have h2 := size_conjList_le K l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
    simp only [conjList, size, List.length_cons]
    rw [Nat.add_mul]
    omega

theorem size_disjList_le (K : ℕ) :
    ∀ l : List (Fml σ), (∀ φ ∈ l, φ.size ≤ K) → (disjList l).size ≤ l.length * (K + 4) + 4
  | [], _ => by simp [disjList, bot, size]
  | φ :: l, h => by
    have h1 := h φ List.mem_cons_self
    have h2 := size_disjList_le K l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
    simp only [disjList, disj, size, List.length_cons]
    rw [Nat.add_mul]
    omega

theorem EFree.child {ψ χ : Fml σ} (h : ψ.EFree) {j : ℕ} (hc : ψ.child j = some χ) :
    χ.EFree := by
  cases ψ with
  | prop P => simp [Fml.child] at hc
  | neg φ => rcases j with _ | j <;> simp [Fml.child] at hc; subst hc; exact h
  | conj φ₁ φ₂ =>
    rcases j with _ | _ | j <;> simp [Fml.child] at hc <;> subst hc
    · exact h.1
    · exact h.2
  | E φ => exact h.elim
  | dia R ws args =>
    simp only [Fml.child] at hc
    split_ifs at hc with hj
    simp only [Option.some.injEq] at hc
    subst hc
    exact h _

theorem EFree.subAt {φ χ : Fml σ} (h : φ.EFree) {q : List ℕ} (hs : φ.subAt q = some χ) :
    χ.EFree := by
  induction q generalizing φ with
  | nil => simp only [subAt_nil, Option.some.injEq] at hs; exact hs ▸ h
  | cons j q ih =>
    simp only [Fml.subAt] at hs
    cases hc : φ.child j with
    | none => simp [hc] at hs
    | some ψ =>
      simp only [hc, Option.bind_some] at hs
      exact ih (h.child hc) hs

end Fml

open Fml

/-! ### The translation `t` -/

/-- `t`: replace `π R` by `π R₊` and `π ¬R` by `π R₋`, dropping the complements. -/
def tr : Fml σ → Fml σ.pm
  | .prop P => .prop P
  | .neg φ => .neg (tr φ)
  | .conj φ ψ => .conj (tr φ) (tr ψ)
  | .dia R ws args => .dia (R, wordSign ws) (ws.filter (· != Op.neg)) fun j => tr (args j)
  | .E φ => .E (tr φ)

theorem wordPerm_filter (m : ℕ) :
    ∀ ws : List Op, wordPerm m (ws.filter (· != Op.neg)) = wordPerm m ws
  | [] => rfl
  | .p :: ws => by simp [wordPerm, wordPerm_filter m ws]
  | .s :: ws => by simp [wordPerm, wordPerm_filter m ws]
  | .neg :: ws => by simp [wordPerm, Op.perm, wordPerm_filter m ws]

theorem not_mem_filter (ws : List Op) : Op.neg ∉ ws.filter (· != Op.neg) := by
  simp [List.mem_filter]

theorem compFree_tr : ∀ φ : Fml σ, (tr φ).CompFree
  | .prop _ => trivial
  | .neg φ => compFree_tr φ
  | .conj φ ψ => ⟨compFree_tr φ, compFree_tr ψ⟩
  | .dia _ ws args => ⟨not_mem_filter ws, fun j => compFree_tr (args j)⟩
  | .E φ => compFree_tr φ

theorem size_tr_le : ∀ φ : Fml σ, (tr φ).size ≤ φ.size
  | .prop _ => le_rfl
  | .neg φ => by simp only [tr, size]; have := size_tr_le φ; omega
  | .conj φ ψ => by simp only [tr, size]; have := size_tr_le φ; have := size_tr_le ψ; omega
  | .E φ => by simp only [tr, size]; have := size_tr_le φ; omega
  | .dia R ws args => by
    simp only [tr, size]
    have h1 : (ws.filter (· != Op.neg)).length ≤ ws.length := List.length_filter_le _ _
    have h2 : ∑ j, (tr (args j)).size ≤ ∑ j, (args j).size :=
      Finset.sum_le_sum fun j _ => size_tr_le (args j)
    exact Nat.add_le_add (Nat.add_le_add_right h1 1) h2

section TrSem

variable {W : Type u}

/-- Truth of a translated diamond: a tuple of `R_{sign}` with the source and arguments at their
native positions. -/
theorem sat_tr_dia (M : Model σ.pm W) (R : σ.Sym) (ws : List Op)
    (args : Fin (σ.nargs R + 1) → Fml σ) (v : W) :
    (tr (.dia R ws args)).Sat M v ↔ ∃ a : Fin (σ.nargs R + 2) → W,
      a ∈ M.rel (R, wordSign ws) ∧ a ((wordPerm _ ws).symm 0) = v ∧
      ∀ j, (tr (args j)).Sat M (a ((wordPerm _ ws).symm j.succ)) := by
  simp only [tr]
  rw [Fml.sat_dia, wordPerm_filter, wordSign_of_not_mem (not_mem_filter ws)]
  simp only [iff_true]

/-- Interpret `R₊` by `R` and `R₋` by its complement. -/
def Model.pm (M : Model σ W) : Model σ.pm W where
  rel Rb := {a | a ∈ M.rel Rb.1 ↔ Rb.2 = true}
  val := M.val

theorem sat_tr_pm (M : Model σ W) : ∀ (φ : Fml σ) (w : W), (tr φ).Sat M.pm w ↔ φ.Sat M w := by
  intro φ
  induction φ with
  | prop P => intro w; rfl
  | neg φ ih => intro w; simp only [tr, Sat, ih]
  | conj φ ψ ihφ ihψ => intro w; simp only [tr, Sat, ihφ, ihψ]
  | E φ ih => intro w; simp only [tr, Sat, ih]
  | dia R ws args ih =>
    intro w
    rw [sat_tr_dia, Fml.sat_dia]
    simp only [ih]
    rfl

end TrSem

/-! ### Diamonds, tests and the pair conditions -/

/-- A diamond of the input: its symbol, its word and its arguments. -/
abbrev Dia (σ : Sig) := Σ R : σ.Sym, List Op × (Fin (σ.nargs R + 1) → Fml σ)

/-- The diamond at an occurrence, if any. -/
def diaAt : Option (Fml σ) → Option (Dia σ)
  | some (.dia R ws args) => some ⟨R, ws, args⟩
  | _ => none

/-- The diamond occurrences of `φ`. -/
def dias (φ : Fml σ) : List (Dia σ) := φ.paths.filterMap fun q => diaAt (φ.subAt q)

theorem mem_dias {φ : Fml σ} {q : List ℕ} {R : σ.Sym} {ws : List Op}
    {args : Fin (σ.nargs R + 1) → Fml σ} (h : φ.subAt q = some (.dia R ws args)) :
    (⟨R, ws, args⟩ : Dia σ) ∈ dias φ :=
  List.mem_filterMap.2 ⟨q, mem_paths_iff.2 (by simp [h]), by simp [h, diaAt]⟩

theorem exists_of_mem_dias {φ : Fml σ} {δ : Dia σ} (h : δ ∈ dias φ) :
    ∃ q, φ.subAt q = some (.dia δ.1 δ.2.1 δ.2.2) := by
  obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 h
  refine ⟨q, ?_⟩
  cases hs : φ.subAt q with
  | none => simp [hs, diaAt] at hq
  | some χ =>
    cases χ <;> simp [hs, diaAt] at hq
    subst hq
    rfl

theorem length_dias_le (φ : Fml σ) : (dias φ).length ≤ φ.size :=
  (List.length_filterMap_le _ _).trans (length_paths_le φ)

/-- The test `L_{δ,i}` at native position `i`: `¬t(δ)` at the source, the translated argument at
an argument position (and `⊤` beyond the arity). -/
def Dia.test (δ : Dia σ) (i : ℕ) : Fml σ.pm :=
  if h : i < σ.nargs δ.1 + 2 then
    Fin.cases (motive := fun _ => Fml σ.pm) (.neg (tr (.dia δ.1 δ.2.1 δ.2.2)))
      (fun j => tr (δ.2.2 j)) (wordPerm _ δ.2.1 ⟨i, h⟩)
  else top

theorem test_src (R : σ.Sym) (ws : List Op) (args : Fin (σ.nargs R + 1) → Fml σ) :
    Dia.test (⟨R, ws, args⟩ : Dia σ) ((wordPerm (σ.nargs R) ws).symm 0).val =
      .neg (tr (.dia R ws args)) := by
  simp [Dia.test]

theorem test_arg (R : σ.Sym) (ws : List Op) (args : Fin (σ.nargs R + 1) → Fml σ)
    (j : Fin (σ.nargs R + 1)) :
    Dia.test (⟨R, ws, args⟩ : Dia σ) ((wordPerm (σ.nargs R) ws).symm j.succ).val = tr (args j) := by
  simp [Dia.test]

/-- Every native position is the source or the position of an argument. -/
theorem pos_cases {m : ℕ} (π : Equiv.Perm (Fin (m + 2))) (k : Fin (m + 2)) :
    k = π.symm 0 ∨ ∃ j : Fin (m + 1), k = π.symm j.succ := by
  rcases Fin.eq_zero_or_eq_succ (π k) with h | ⟨j, h⟩
  · left; rw [← h, Equiv.symm_apply_apply]
  · right; exact ⟨j, by rw [← h, Equiv.symm_apply_apply]⟩

theorem fin_cases_prop {n : ℕ} {α : Type*} (P : α → Prop) {z : α} {s : Fin n → α} (hz : P z)
    (hs : ∀ j, P (s j)) : ∀ k : Fin (n + 1), P (Fin.cases (motive := fun _ => α) z s k) := by
  intro k
  cases k using Fin.cases with
  | zero => simpa using hz
  | succ j => simpa using hs j

theorem compFree_test (δ : Dia σ) (i : ℕ) : (δ.test i).CompFree := by
  unfold Dia.test
  split_ifs
  · exact fin_cases_prop Fml.CompFree (z := .neg (tr (.dia δ.1 δ.2.1 δ.2.2)))
      (show (Fml.neg (tr (.dia δ.1 δ.2.1 δ.2.2))).CompFree from compFree_tr _)
      (fun j => compFree_tr _) _
  · exact compFree_top

theorem size_test_le (δ : Dia σ) (i : ℕ) : (δ.test i).size ≤ (Fml.dia δ.1 δ.2.1 δ.2.2).size + 5 := by
  unfold Dia.test
  split_ifs
  · refine fin_cases_prop (fun χ : Fml σ.pm => χ.size ≤ (Fml.dia δ.1 δ.2.1 δ.2.2).size + 5)
      ?_ (fun j => ?_) _
    · show (tr _).size + 1 ≤ _
      have := size_tr_le (Fml.dia δ.1 δ.2.1 δ.2.2)
      omega
    · have h1 := size_tr_le (δ.2.2 j)
      have h2 := size_child_lt (child_dia δ.1 δ.2.1 δ.2.2 j)
      show (tr _).size ≤ _
      omega
  · simp [top, bot, size]

/-- The pair condition (1) for diamonds `δ, ε` over the same symbol. -/
def pairCond (δ ε : Dia σ) : Fml σ.pm :=
  disjList ((List.range (σ.nargs δ.1 + 2)).map fun i => A (.neg (.conj (δ.test i) (ε.test i))))

/-- The opposite-sign pairs over a common symbol (`δ` positive, `ε` negative). -/
def pairs [DecidableEq σ.Sym] (φ : Fml σ) : List (Dia σ × Dia σ) :=
  (dias φ ×ˢ dias φ).filter fun de =>
    decide (de.1.1 = de.2.1 ∧ wordSign de.1.2.1 = true ∧ wordSign de.2.2.1 = false)

/-- **The reduction** of `PML(p, s, ¬)` to `PML(p, s) + ⟨E⟩`. -/
def red [DecidableEq σ.Sym] (φ : Fml σ) : Fml σ.pm :=
  .conj (tr φ) (conjList ((pairs φ).map fun de => pairCond de.1 de.2))

theorem sat_pairCond {W : Type u} (M : Model σ.pm W) (δ ε : Dia σ) (w : W) :
    (pairCond δ ε).Sat M w ↔
      ∃ i < σ.nargs δ.1 + 2, ∀ v, ¬ ((δ.test i).Sat M v ∧ (ε.test i).Sat M v) := by
  simp only [pairCond, sat_disjList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
    refine ⟨i, hi, fun v => ?_⟩
    have := (sat_A M _ w).1 h v
    simpa [Sat] using this
  · rintro ⟨i, hi, h⟩
    refine ⟨_, ⟨i, hi, rfl⟩, (sat_A M _ w).2 fun v => ?_⟩
    simpa [Sat] using h v

/-! ### The converse: two copies of the target model -/

section Converse

variable {W : Type u} (M : Model σ.pm W) (φ : Fml σ)

/-- `a ∈ B_δ`: the tuple would wrongly witness `δ` if it had the sign of `δ`. -/
def InB (R : σ.Sym) (ws : List Op) (args : Fin (σ.nargs R + 1) → Fml σ)
    (a : Fin (σ.nargs R + 2) → W) : Prop :=
  ¬ (tr (.dia R ws args)).Sat M (a ((wordPerm _ ws).symm 0)) ∧
    ∀ j, (tr (args j)).Sat M (a ((wordPerm _ ws).symm j.succ))

/-- The sign `b` is permitted on a native tuple: it lies in no `B_δ` of sign `b`. -/
def Permitted (R : σ.Sym) (b : Bool) (a : Fin (σ.nargs R + 2) → W) : Prop :=
  ∀ ws args, (⟨R, ws, args⟩ : Dia σ) ∈ dias φ → wordSign ws = b → ¬ InB M R ws args a

theorem inB_iff_tests (R : σ.Sym) (ws : List Op) (args : Fin (σ.nargs R + 1) → Fml σ)
    (a : Fin (σ.nargs R + 2) → W) :
    InB M R ws args a ↔ ∀ k, (Dia.test (⟨R, ws, args⟩ : Dia σ) k.val).Sat M (a k) := by
  constructor
  · rintro ⟨h0, hj⟩ k
    rcases pos_cases (wordPerm _ ws) k with rfl | ⟨j, rfl⟩
    · rw [test_src]; exact h0
    · rw [test_arg]; exact hj j
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · have := h ((wordPerm _ ws).symm 0)
      rwa [test_src] at this
    · have := h ((wordPerm _ ws).symm j.succ)
      rwa [test_arg] at this

/-- **(a)** Membership in `R_b` permits `b`. -/
theorem permitted_of_mem {R : σ.Sym} {b : Bool} {a : Fin (σ.nargs R + 2) → W}
    (ha : a ∈ M.rel (R, b)) : Permitted M φ R b a := by
  intro ws args _ hb hB
  apply hB.1
  rw [sat_tr_dia]
  exact ⟨a, hb ▸ ha, rfl, hB.2⟩

variable [DecidableEq σ.Sym]

/-- **(b)** If the pair conditions hold, at least one sign is permitted on every tuple. -/
theorem permitted_some {w : W} (hpair : ∀ de ∈ pairs φ, (pairCond de.1 de.2).Sat M w)
    (R : σ.Sym) (a : Fin (σ.nargs R + 2) → W) :
    Permitted M φ R true a ∨ Permitted M φ R false a := by
  by_contra h
  simp only [not_or, Permitted, not_forall, not_not] at h
  obtain ⟨⟨ws, args, hδ, hs, hB⟩, ⟨ws', args', hε, hs', hB'⟩⟩ := h
  have hp : ((⟨R, ws, args⟩ : Dia σ), (⟨R, ws', args'⟩ : Dia σ)) ∈ pairs φ := by
    simp only [pairs, List.mem_filter, List.mem_product, decide_eq_true_eq]
    exact ⟨⟨hδ, hε⟩, by simp [hs, hs']⟩
  obtain ⟨i, hi, hall⟩ := (sat_pairCond M _ _ w).1 (hpair _ hp)
  exact hall (a ⟨i, hi⟩)
    ⟨(inB_iff_tests M R ws args a).1 hB ⟨i, hi⟩, (inB_iff_tests M R ws' args' a).1 hB' ⟨i, hi⟩⟩

open Classical in
/-- The sign of a lifted tuple: its unique permitted sign, or, if both signs are permitted, `+`
iff the sum of its copy bits is even. -/
noncomputable def sgn (R : σ.Sym) (x : Fin (σ.nargs R + 2) → W × Bool) : Bool :=
  if Permitted M φ R true (Prod.fst ∘ x) ∧ Permitted M φ R false (Prod.fst ∘ x) then
    decide (Even (∑ i, (x i).2.toNat))
  else decide (Permitted M φ R true (Prod.fst ∘ x))

open Classical in
/-- **(c)** The assigned sign is permitted. -/
theorem sgn_permitted
    (hsome : ∀ (R : σ.Sym) (a : Fin (σ.nargs R + 2) → W),
      Permitted M φ R true a ∨ Permitted M φ R false a)
    (R : σ.Sym) (x : Fin (σ.nargs R + 2) → W × Bool) :
    Permitted M φ R (sgn M φ R x) (Prod.fst ∘ x) := by
  unfold sgn
  split_ifs with hboth
  · cases decide (Even (∑ i, (x i).2.toNat))
    · exact hboth.2
    · exact hboth.1
  · by_cases ht : Permitted M φ R true (Prod.fst ∘ x)
    · rw [decide_eq_true ht]; exact ht
    · rw [decide_eq_false ht]; exact (hsome R _).resolve_left ht

/-- Changing one copy bit changes the parity. -/
theorem even_sum_update {n : ℕ} (f : Fin n → Bool) (i₁ : Fin n) :
    Even (∑ i, (Function.update f i₁ (!f i₁) i).toNat) ↔ ¬ Even (∑ i, (f i).toNat) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ (fun i => (f i).toNat) (Finset.mem_univ i₁)]
  have hrest : ∑ i ∈ Finset.univ.erase i₁, (Function.update f i₁ (!f i₁) i).toNat =
      ∑ i ∈ Finset.univ.erase i₁, (f i).toNat :=
    Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]
  cases f i₁ <;>
    simp only [Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.even_iff] <;>
    omega

open Classical in
/-- **(d)** Every permitted sign has a lift, with any copy at any given coordinate. -/
theorem exists_lift (R : σ.Sym) {b : Bool} {a : Fin (σ.nargs R + 2) → W}
    (hb : Permitted M φ R b a) (i₀ : Fin (σ.nargs R + 2)) (c : Bool) :
    ∃ x : Fin (σ.nargs R + 2) → W × Bool, Prod.fst ∘ x = a ∧ (x i₀).2 = c ∧ sgn M φ R x = b := by
  -- a second coordinate, to fix the parity
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin (σ.nargs R + 2), i₁ ≠ i₀ := by
    by_cases h : i₀ = 0
    · exact ⟨Fin.last _, by rw [h]; exact Fin.ext_iff.not.2 (by simp)⟩
    · exact ⟨0, Ne.symm h⟩
  let f₀ : Fin (σ.nargs R + 2) → Bool := fun _ => c
  let x : Bool → Fin (σ.nargs R + 2) → W × Bool := fun flip i =>
    (a i, if flip then Function.update f₀ i₁ (!f₀ i₁) i else f₀ i)
  have hfst : ∀ flip, Prod.fst ∘ x flip = a := fun _ => rfl
  have hsrc : ∀ flip, (x flip i₀).2 = c := by
    intro flip
    cases flip
    · rfl
    · simp [x, Function.update_of_ne hi₁.symm, f₀]
  by_cases hboth : Permitted M φ R true a ∧ Permitted M φ R false a
  · have hpar : ∀ flip, sgn M φ R (x flip) =
        decide (Even (∑ i, (if flip then Function.update f₀ i₁ (!f₀ i₁) i else f₀ i).toNat)) := by
      intro flip
      unfold sgn
      rw [hfst, if_pos hboth]
    by_cases he : decide (Even (∑ i, (f₀ i).toNat)) = b
    · refine ⟨x false, hfst _, hsrc _, ?_⟩
      rw [hpar]
      exact he
    · refine ⟨x true, hfst _, hsrc _, ?_⟩
      rw [hpar]
      show decide (Even (∑ i, (Function.update f₀ i₁ (!f₀ i₁) i).toNat)) = b
      rw [decide_eq_decide.2 (even_sum_update f₀ i₁), decide_not]
      revert he
      cases decide (Even (∑ i, (f₀ i).toNat)) <;> cases b <;> simp
  · refine ⟨x false, hfst _, hsrc _, ?_⟩
    unfold sgn
    rw [hfst, if_neg hboth]
    cases b
    · have : ¬ Permitted M φ R true a := fun ht => hboth ⟨ht, hb⟩
      simp [this]
    · simp [hb]

/-- The model on two copies of every world. -/
noncomputable def dbl : Model σ (W × Bool) where
  rel R := {x | sgn M φ R x = true}
  val P := {x | x.1 ∈ M.val P}

/-- **Truth lemma** for the two-copy model. -/
theorem dbl_truth (hφ : φ.EFree)
    (hsome : ∀ (R : σ.Sym) (a : Fin (σ.nargs R + 2) → W),
      Permitted M φ R true a ∨ Permitted M φ R false a) :
    ∀ (χ : Fml σ) (q : List ℕ), φ.subAt q = some χ →
      ∀ (v : W) (c : Bool), (χ.Sat (dbl M φ) (v, c) ↔ (tr χ).Sat M v) := by
  intro χ
  induction χ with
  | prop P => intro q _ v c; rfl
  | neg χ ih =>
    intro q hq v c
    simp only [Sat, tr, ih _ (subAt_neg_child hq)]
  | conj χ ψ ihχ ihψ =>
    intro q hq v c
    simp only [Sat, tr, ihχ _ (subAt_conj_left hq), ihψ _ (subAt_conj_right hq)]
  | E χ _ =>
    intro q hq
    exact (hφ.subAt hq).elim
  | dia R ws args ih =>
    intro q hq v c
    have hmem := mem_dias hq
    rw [Fml.sat_dia]
    constructor
    · rintro ⟨x, hx, h0, hargs⟩
      have hsgn : sgn M φ R x = wordSign ws := Bool.eq_iff_iff.2 hx
      have hperm := sgn_permitted M φ hsome R x
      rw [hsgn] at hperm
      by_contra hneg
      apply hperm ws args hmem rfl
      refine ⟨?_, fun j => ?_⟩
      · simp only [Function.comp_apply, h0]
        exact hneg
      · have key : ∀ y : W × Bool, (args j).Sat (dbl M φ) y ↔ (tr (args j)).Sat M y.1 :=
          fun y => ih j _ (subAt_dia_child hq j) y.1 y.2
        exact (key _).1 (hargs j)
    · intro h
      obtain ⟨a, ha, h0, hargs⟩ := (sat_tr_dia M R ws args v).1 h
      obtain ⟨x, hxa, hxc, hxs⟩ :=
        exists_lift M φ R (permitted_of_mem M φ ha) ((wordPerm _ ws).symm 0) c
      refine ⟨x, ?_, ?_, fun j => ?_⟩
      · show sgn M φ R x = true ↔ _
        rw [hxs]
      · exact Prod.ext (by rw [← h0, ← hxa]; rfl) hxc
      · have key : ∀ y : W × Bool, (args j).Sat (dbl M φ) y ↔ (tr (args j)).Sat M y.1 :=
          fun y => ih j _ (subAt_dia_child hq j) y.1 y.2
        refine (key _).2 ?_
        have : (x ((wordPerm _ ws).symm j.succ)).1 = a ((wordPerm _ ws).symm j.succ) :=
          congrFun hxa _
        rw [this]
        exact hargs j

end Converse

/-! ### The reduction -/

variable [DecidableEq σ.Sym]

theorem sat_red_of_sat {φ : Fml σ} (h : Satisfiable.{u} φ) : Satisfiable.{u} (red φ) := by
  obtain ⟨W, hW, M, w, hw⟩ := h
  refine ⟨W, hW, M.pm, w, (sat_tr_pm M φ w).2 hw, ?_⟩
  rw [sat_conjList]
  intro χ hχ
  obtain ⟨⟨⟨R, ws, args⟩, ⟨R', ws', args'⟩⟩, hde, rfl⟩ := List.mem_map.1 hχ
  simp only [pairs, List.mem_filter, List.mem_product, decide_eq_true_eq] at hde
  obtain ⟨⟨hδ, hε⟩, hR, hs, hs'⟩ := hde
  subst hR
  rw [sat_pairCond]
  by_contra hno
  push Not at hno
  -- every native position has a world passing both tests
  choose a ha using fun k : Fin (σ.nargs R + 2) => hno k.val k.isLt
  have hBδ := (inB_iff_tests M.pm R ws args a).2 fun k => (ha k).1
  have hBε := (inB_iff_tests M.pm R ws' args' a).2 fun k => (ha k).2
  by_cases hR : a ∈ M.rel R
  · exact permitted_of_mem M.pm φ (b := true) (by simpa [Model.pm] using hR) ws args hδ hs hBδ
  · exact permitted_of_mem M.pm φ (b := false) (by simpa [Model.pm] using hR) ws' args' hε hs' hBε

theorem sat_of_sat_red {φ : Fml σ} (hφ : φ.EFree) (h : Satisfiable.{u} (red φ)) :
    Satisfiable.{u} φ := by
  obtain ⟨W, ⟨w₀⟩, M, w, hw⟩ := h
  have hpair : ∀ de ∈ pairs φ, (pairCond de.1 de.2).Sat M w := fun de hde =>
    (sat_conjList M w _).1 hw.2 _ (List.mem_map.2 ⟨de, hde, rfl⟩)
  exact ⟨W × Bool, ⟨(w₀, false)⟩, dbl M φ, (w, false),
    (dbl_truth M φ hφ (permitted_some M φ hpair) φ [] rfl w false).2 hw.1⟩

theorem compFree_red (φ : Fml σ) : (red φ).CompFree := by
  refine ⟨compFree_tr φ, compFree_conjList _ fun χ hχ => ?_⟩
  obtain ⟨⟨δ, ε⟩, -, rfl⟩ := List.mem_map.1 hχ
  refine compFree_disjList _ fun ψ hψ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hψ
  exact compFree_A ⟨compFree_test δ i, compFree_test ε i⟩

theorem poly_bound (n : ℕ) : n + n * n * (n * (2 * n + 19) + 5) + 6 ≤ 6 * (n + 1) ^ 4 := by
  ring_nf
  omega

theorem size_red_le (φ : Fml σ) : (red φ).size ≤ 6 * (φ.size + 1) ^ 4 := by
  set n := φ.size with hn
  have hdia : ∀ δ ∈ dias φ, (Fml.dia δ.1 δ.2.1 δ.2.2).size ≤ n := fun δ hδ => by
    obtain ⟨q, hq⟩ := exists_of_mem_dias hδ
    exact size_subAt_le hq
  have htest : ∀ δ ∈ dias φ, ∀ i, (δ.test i).size ≤ n + 5 := fun δ hδ i =>
    (size_test_le δ i).trans (Nat.add_le_add_right (hdia δ hδ) 5)
  have hpair : ∀ de ∈ pairs φ, (pairCond de.1 de.2).size ≤ n * (2 * n + 19) + 4 := by
    rintro ⟨δ, ε⟩ hde
    simp only [pairs, List.mem_filter, List.mem_product] at hde
    obtain ⟨⟨hδ, hε⟩, -⟩ := hde
    have hlen : σ.nargs δ.1 + 2 ≤ n :=
      (nargs_add_two_le_size _ _ _).trans (hdia _ hδ)
    have := size_disjList_le (2 * n + 15)
      ((List.range (σ.nargs δ.1 + 2)).map fun i =>
        A (.neg (.conj (δ.test i) (ε.test i)))) (by
        intro χ hχ
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hχ
        have h1 := htest _ hδ i
        have h2 := htest _ hε i
        simp only [A, size]
        omega)
    simp only [List.length_map, List.length_range] at this
    have h19 : 2 * n + 15 + 4 = 2 * n + 19 := by omega
    rw [h19] at this
    calc (pairCond δ ε).size ≤ (σ.nargs δ.1 + 2) * (2 * n + 19) + 4 := this
      _ ≤ n * (2 * n + 19) + 4 := by
        have := Nat.mul_le_mul_right (2 * n + 19) hlen
        omega
  have hlen : (pairs φ).length ≤ n * n := by
    calc (pairs φ).length ≤ (dias φ ×ˢ dias φ).length := List.length_filter_le _ _
      _ = (dias φ).length * (dias φ).length := List.length_product _ _
      _ ≤ n * n := Nat.mul_le_mul (length_dias_le φ) (length_dias_le φ)
  have hconj := size_conjList_le (n * (2 * n + 19) + 4)
    ((pairs φ).map fun de => pairCond de.1 de.2) (by
      intro χ hχ
      obtain ⟨de, hde, rfl⟩ := List.mem_map.1 hχ
      exact hpair de hde)
  simp only [List.length_map] at hconj
  have htr := size_tr_le φ
  have hmul := Nat.mul_le_mul_right (n * (2 * n + 19) + 4 + 1) hlen
  calc (red φ).size = (tr φ).size + (conjList ((pairs φ).map fun de => pairCond de.1 de.2)).size + 1 := rfl
    _ ≤ n + ((pairs φ).length * (n * (2 * n + 19) + 4 + 1) + 5) + 1 := by omega
    _ ≤ n + (n * n * (n * (2 * n + 19) + 4 + 1) + 5) + 1 := by omega
    _ = n + n * n * (n * (2 * n + 19) + 5) + 6 := by ring
    _ ≤ 6 * (n + 1) ^ 4 := poly_bound n

/-- **Theorem `mod:th:sign`, layer 1.** `red` maps every formula of `PML(p, s, ¬)` to a formula of
`PML(p, s) + ⟨E⟩` (over the signed signature) of length at most `6 (|φ| + 1)^4` that is
satisfiable iff `φ` is. -/
theorem red_spec (φ : Fml σ) (hφ : φ.EFree) :
    (red φ).CompFree ∧ (red φ).size ≤ 6 * (φ.size + 1) ^ 4 ∧
      (Satisfiable.{u} φ ↔ Satisfiable.{u} (red φ)) :=
  ⟨compFree_red φ, size_red_le φ, sat_red_of_sat, sat_of_sat_red hφ⟩

end PML

end Dissertation
