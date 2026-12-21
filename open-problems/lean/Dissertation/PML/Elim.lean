import Dissertation.PML.Normal

/-!
# Manuscript 003, Theorem `mod:th:pos`: type elimination for `PML(p, s) + ⟨E⟩`

Layer 1 (combinatorial core) of the manuscript's Theorem `mod:th:pos`. The procedure is the
manuscript's:

* A *type* assigns truth values to the subformulas of the input and respects the truth tables.
  Here a type is the set of occurrences (paths) it makes true (`IsType`). All occurrences of one
  proposition symbol get one value. Distinct occurrences of other subformulas may get distinct
  values; the truth lemma holds occurrence by occurrence anyway.
* A common truth assignment `g` to the global subformulas `⟨E⟩ψ` is fixed first. Types agree with
  it, and when `⟨E⟩ψ` is false no type contains `ψ` (`IsType.glob`, `IsType.excl`).
* An `r`-tuple of types is *allowed for `R`* if for every diamond over `R`, satisfaction of its
  argument tests at their native positions forces the type at the native source position to
  contain the diamond (`Allowed`).
* A type is *supported* by a family if each of its true diamonds has an allowed tuple of types of
  the family with the type at the native source and the arguments at their native positions
  (`Supported`). Deletion removes unsupported types (`delStep`).
* At the fixed point some type contains the input, and every true `⟨E⟩ψ` has a type containing
  `ψ` (`Final`).

Results:

* `sat_iff_passes`: a complement-free formula is satisfiable iff for some `g` there is a
  self-supporting family of types passing the final checks. Its proof is the manuscript's: types
  of a model survive with the model's tuples as witnesses; conversely one world per type and all
  allowed tuples (`canon`) realize the types (`canon_truth`).
* `passes_iff`: deletion from all candidate types reaches the largest self-supporting family
  within `|cand|` rounds (`iterate_fixed`), so the check can be made deterministically.
* `sat_iff_elim`: satisfiable iff for some `g ⊆ occ φ` the survivors pass the final checks.
* Counting (the manuscript's running-time analysis): at most `2^n` global choices
  (`card_globals_le`), at most `2^n` candidate types (`card_cand_le`), hence at most `2^n` rounds,
  and each witness search ranges over at most `2^(n·n)` tuples (`card_tuples_le`), where `n` is
  the length of the input. The manuscript states `2^(n(n+1))` from `r ≤ n + 1`; here `r ≤ n`
  (`Fml.nargs_add_two_le_size`).
* `small_model`: a satisfiable complement-free formula has a model with at most `2^n` worlds.

Not formalized (layer 2): that the procedure runs in deterministic exponential time on a machine,
and the ExpTime lower bound, which the manuscript takes from `ML + ⟨E⟩` [arXiv Proposition 2].

**Not yet author-audited** (the definitions `IsType`, `Allowed`, `Supported`, `Final`).
-/

universe u

namespace Dissertation

namespace PML

open Classical

variable {σ : Sig}

namespace Fml

theorem subAt_neg_child {φ χ : Fml σ} {q : List ℕ} (h : φ.subAt q = some (neg χ)) :
    φ.subAt (q ++ [0]) = some χ := by
  rw [subAt_snoc_of_eq h]; rfl

theorem subAt_conj_left {φ χ ψ : Fml σ} {q : List ℕ} (h : φ.subAt q = some (conj χ ψ)) :
    φ.subAt (q ++ [0]) = some χ := by
  rw [subAt_snoc_of_eq h]; rfl

theorem subAt_conj_right {φ χ ψ : Fml σ} {q : List ℕ} (h : φ.subAt q = some (conj χ ψ)) :
    φ.subAt (q ++ [1]) = some ψ := by
  rw [subAt_snoc_of_eq h]; rfl

theorem subAt_E_child {φ χ : Fml σ} {q : List ℕ} (h : φ.subAt q = some (E χ)) :
    φ.subAt (q ++ [0]) = some χ := by
  rw [subAt_snoc_of_eq h]; rfl

theorem subAt_dia_child {φ : Fml σ} {q : List ℕ} {R : σ.Sym} {ws : List Op}
    {args : Fin (σ.nargs R + 1) → Fml σ} (h : φ.subAt q = some (dia R ws args))
    (j : Fin (σ.nargs R + 1)) : φ.subAt (q ++ [j.val]) = some (args j) := by
  rw [subAt_snoc_of_eq h, child_dia]

theorem CompFree.child {ψ χ : Fml σ} (h : ψ.CompFree) {j : ℕ} (hc : ψ.child j = some χ) :
    χ.CompFree := by
  cases ψ with
  | prop P => simp [Fml.child] at hc
  | neg φ => rcases j with _ | j <;> simp [Fml.child] at hc; subst hc; exact h
  | conj φ₁ φ₂ =>
    rcases j with _ | _ | j <;> simp [Fml.child] at hc <;> subst hc
    · exact h.1
    · exact h.2
  | E φ => rcases j with _ | j <;> simp [Fml.child] at hc; subst hc; exact h
  | dia R ws args =>
    simp only [Fml.child] at hc
    split_ifs at hc with hj
    simp only [Option.some.injEq] at hc
    subst hc
    exact h.2 _

theorem CompFree.subAt {φ χ : Fml σ} (h : φ.CompFree) {q : List ℕ} (hs : φ.subAt q = some χ) :
    χ.CompFree := by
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

namespace Elim

open Fml

/-- The occurrences of `φ`. -/
def occ (φ : Fml σ) : Finset (List ℕ) := φ.paths.toFinset

theorem mem_occ {φ : Fml σ} {q : List ℕ} : q ∈ occ φ ↔ (φ.subAt q).isSome := by
  simp [occ, mem_paths_iff]

theorem mem_occ_of_subAt {φ χ : Fml σ} {q : List ℕ} (h : φ.subAt q = some χ) : q ∈ occ φ :=
  mem_occ.2 (by simp [h])

theorem card_occ_le (φ : Fml σ) : (occ φ).card ≤ φ.size :=
  (List.toFinset_card_le _).trans (length_paths_le φ)

/-- A *type* for the global choice `g` (the occurrences of `⟨E⟩` assigned true), given as the set
of occurrences it makes true. -/
structure IsType (φ : Fml σ) (g t : Finset (List ℕ)) : Prop where
  sub : t ⊆ occ φ
  prop : ∀ q q' P, φ.subAt q = some (.prop P) → φ.subAt q' = some (.prop P) → (q ∈ t ↔ q' ∈ t)
  neg : ∀ q χ, φ.subAt q = some (.neg χ) → (q ∈ t ↔ q ++ [0] ∉ t)
  conj : ∀ q χ ψ, φ.subAt q = some (.conj χ ψ) → (q ∈ t ↔ q ++ [0] ∈ t ∧ q ++ [1] ∈ t)
  glob : ∀ q χ, φ.subAt q = some (.E χ) → (q ∈ t ↔ q ∈ g)
  excl : ∀ q χ, φ.subAt q = some (.E χ) → q ∉ g → q ++ [0] ∉ t

/-- A tuple of types (in the native order of `R`) is *allowed for `R`*: for every diamond over
`R`, if its arguments hold at their native positions then its native source contains it. -/
def Allowed (φ : Fml σ) (R : σ.Sym) (u : Fin (σ.nargs R + 2) → Finset (List ℕ)) : Prop :=
  ∀ q ws args, φ.subAt q = some (.dia R ws args) →
    (∀ j : Fin (σ.nargs R + 1), q ++ [j.val] ∈ u ((wordPerm _ ws).symm j.succ)) →
      q ∈ u ((wordPerm _ ws).symm 0)

/-- Every true diamond of `t` has an allowed witness tuple of types from `S`. -/
def Supported (φ : Fml σ) (S : Finset (Finset (List ℕ))) (t : Finset (List ℕ)) : Prop :=
  ∀ q R ws args, φ.subAt q = some (.dia R ws args) → q ∈ t →
    ∃ u : Fin (σ.nargs R + 2) → Finset (List ℕ), (∀ i, u i ∈ S) ∧ Allowed φ R u ∧
      u ((wordPerm _ ws).symm 0) = t ∧
      ∀ j : Fin (σ.nargs R + 1), q ++ [j.val] ∈ u ((wordPerm _ ws).symm j.succ)

/-- The final checks: a type contains the input, and every true `⟨E⟩ψ` has a type containing
`ψ`. -/
def Final (φ : Fml σ) (g : Finset (List ℕ)) (S : Finset (Finset (List ℕ))) : Prop :=
  (∃ t ∈ S, [] ∈ t) ∧ ∀ q χ, φ.subAt q = some (.E χ) → q ∈ g → ∃ t ∈ S, q ++ [0] ∈ t

/-- A certificate for `g`: a self-supporting family of types passing the final checks. -/
def Passes (φ : Fml σ) (g : Finset (List ℕ)) : Prop :=
  ∃ S : Finset (Finset (List ℕ)), (∀ t ∈ S, IsType φ g t ∧ Supported φ S t) ∧ Final φ g S

/-! ### Soundness: one world per type -/

/-- The model of a family of types: one world per type, each `R` holding of all allowed
tuples. -/
def canon (φ : Fml σ) (S : Finset (Finset (List ℕ))) : Model σ {t // t ∈ S} where
  rel R := {a | Allowed φ R fun i => (a i).1}
  val P := {t | ∃ q, φ.subAt q = some (.prop P) ∧ q ∈ t.1}

/-- **Truth lemma** for the model of a self-supporting family. -/
theorem canon_truth {φ : Fml σ} (hφ : φ.CompFree) {g : Finset (List ℕ)}
    {S : Finset (Finset (List ℕ))} (hS : ∀ t ∈ S, IsType φ g t ∧ Supported φ S t)
    (hF : Final φ g S) :
    ∀ (χ : Fml σ) (q : List ℕ), φ.subAt q = some χ →
      ∀ t : {t // t ∈ S}, (χ.Sat (canon φ S) t ↔ q ∈ t.1) := by
  intro χ
  induction χ with
  | prop P =>
    intro q hq t
    simp only [Fml.Sat, canon, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q', hq', hmem⟩
      exact ((hS t.1 t.2).1.prop q q' P hq hq').2 hmem
    · intro hmem
      exact ⟨q, hq, hmem⟩
  | neg χ ih =>
    intro q hq t
    simp only [Fml.Sat]
    rw [ih (q ++ [0]) (subAt_neg_child hq) t, (hS t.1 t.2).1.neg q χ hq]
  | conj χ ψ ihχ ihψ =>
    intro q hq t
    simp only [Fml.Sat]
    rw [ihχ _ (subAt_conj_left hq) t, ihψ _ (subAt_conj_right hq) t,
      (hS t.1 t.2).1.conj q χ ψ hq]
  | E χ ih =>
    intro q hq t
    simp only [Fml.Sat]
    rw [(hS t.1 t.2).1.glob q χ hq]
    constructor
    · rintro ⟨v, hv⟩
      rw [ih _ (subAt_E_child hq) v] at hv
      by_contra hg
      exact (hS v.1 v.2).1.excl q χ hq hg hv
    · intro hg
      obtain ⟨t', ht', hmem⟩ := hF.2 q χ hq hg
      exact ⟨⟨t', ht'⟩, (ih _ (subAt_E_child hq) _).2 hmem⟩
  | dia R ws args ih =>
    intro q hq t
    have hsign : wordSign ws = true := wordSign_of_not_mem (hφ.subAt hq).1
    rw [Fml.sat_dia]
    constructor
    · rintro ⟨a, ha, h0, hargs⟩
      have ha' : Allowed φ R fun i => (a i).1 := ha.2 hsign
      rw [← h0]
      exact ha' q ws args hq fun j => (ih j _ (subAt_dia_child hq j) _).1 (hargs j)
    · intro hmem
      obtain ⟨u, huS, hu, hu0, huargs⟩ := (hS t.1 t.2).2 q R ws args hq hmem
      refine ⟨fun i => ⟨u i, huS i⟩, iff_of_true hu hsign, Subtype.ext hu0, fun j => ?_⟩
      exact (ih j _ (subAt_dia_child hq j) _).2 (huargs j)

theorem satisfiable_of_passes {φ : Fml σ} (hφ : φ.CompFree) {g : Finset (List ℕ)}
    (h : Passes φ g) : Satisfiable.{0} φ := by
  obtain ⟨S, hS, hF⟩ := h
  obtain ⟨t₀, ht₀, h0⟩ := hF.1
  exact ⟨{t // t ∈ S}, ⟨⟨t₀, ht₀⟩⟩, canon φ S, ⟨t₀, ht₀⟩,
    (canon_truth hφ hS hF φ [] rfl _).2 h0⟩

/-! ### Completeness: the types of a model -/

section Complete

variable {W : Type u}

/-- The type of a world. -/
noncomputable def tp (M : Model σ W) (φ : Fml σ) (v : W) : Finset (List ℕ) :=
  (occ φ).filter fun q => ∃ χ, φ.subAt q = some χ ∧ χ.Sat M v

theorem mem_tp_of {M : Model σ W} {φ χ : Fml σ} {v : W} {q : List ℕ}
    (hq : φ.subAt q = some χ) : q ∈ tp M φ v ↔ χ.Sat M v := by
  simp only [tp, Finset.mem_filter]
  constructor
  · rintro ⟨-, χ', hχ', h⟩
    obtain rfl : χ = χ' := by simpa using hq.symm.trans hχ'
    exact h
  · intro h
    exact ⟨mem_occ_of_subAt hq, χ, hq, h⟩

/-- The global choice of a model. -/
noncomputable def gOf (M : Model σ W) (φ : Fml σ) : Finset (List ℕ) :=
  (occ φ).filter fun q => ∃ χ, φ.subAt q = some (.E χ) ∧ ∃ v, χ.Sat M v

/-- The types realized in a model. -/
noncomputable def famOf (M : Model σ W) (φ : Fml σ) : Finset (Finset (List ℕ)) :=
  (occ φ).powerset.filter fun t => ∃ v, tp M φ v = t

theorem tp_mem_famOf (M : Model σ W) (φ : Fml σ) (v : W) : tp M φ v ∈ famOf M φ :=
  Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), v, rfl⟩

theorem isType_tp (M : Model σ W) (φ : Fml σ) (v : W) : IsType φ (gOf M φ) (tp M φ v) where
  sub := Finset.filter_subset _ _
  prop q q' P hq hq' := by rw [mem_tp_of hq, mem_tp_of hq']
  neg q χ hq := by rw [mem_tp_of hq, mem_tp_of (subAt_neg_child hq)]; rfl
  conj q χ ψ hq := by
    rw [mem_tp_of hq, mem_tp_of (subAt_conj_left hq), mem_tp_of (subAt_conj_right hq)]; rfl
  glob q χ hq := by
    rw [mem_tp_of hq]
    simp only [gOf, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨mem_occ_of_subAt hq, χ, hq, h⟩
    · rintro ⟨-, χ', hχ', h⟩
      obtain rfl : χ = χ' := by simpa using hq.symm.trans hχ'
      exact h
  excl q χ hq hg := by
    rw [mem_tp_of (subAt_E_child hq)]
    intro h
    exact hg (Finset.mem_filter.2 ⟨mem_occ_of_subAt hq, χ, hq, v, h⟩)

theorem supported_tp {φ : Fml σ} (hφ : φ.CompFree) (M : Model σ W) (v : W) :
    Supported φ (famOf M φ) (tp M φ v) := by
  intro q R ws args hq hmem
  have hsign := wordSign_of_not_mem (hφ.subAt hq).1
  rw [mem_tp_of hq, Fml.sat_dia] at hmem
  obtain ⟨a, ha, h0, hargs⟩ := hmem
  have haR : a ∈ M.rel R := ha.2 hsign
  refine ⟨fun i => tp M φ (a i), fun i => tp_mem_famOf M φ (a i), ?_, ?_, fun j => ?_⟩
  · intro q' ws' args' hq' hall
    have hsign' := wordSign_of_not_mem (hφ.subAt hq').1
    rw [mem_tp_of hq', Fml.sat_dia]
    exact ⟨a, iff_of_true haR hsign', rfl,
      fun j => (mem_tp_of (subAt_dia_child hq' j)).1 (hall j)⟩
  · show tp M φ (a _) = tp M φ v
    rw [h0]
  · exact (mem_tp_of (subAt_dia_child hq j)).2 (hargs j)

theorem passes_of_sat {φ : Fml σ} (hφ : φ.CompFree) {M : Model σ W} {w : W} (hw : φ.Sat M w) :
    Passes φ (gOf M φ) := by
  refine ⟨famOf M φ, fun t ht => ?_,
    ⟨⟨tp M φ w, tp_mem_famOf M φ w, (mem_tp_of (subAt_nil φ)).2 hw⟩, ?_⟩⟩
  · obtain ⟨v, rfl⟩ := (Finset.mem_filter.1 ht).2
    exact ⟨isType_tp M φ v, supported_tp hφ M v⟩
  · intro q χ hq hg
    obtain ⟨-, χ', hχ', v, hv⟩ := Finset.mem_filter.1 hg
    obtain rfl : χ = χ' := by simpa using hq.symm.trans hχ'
    exact ⟨tp M φ v, tp_mem_famOf M φ v, (mem_tp_of (subAt_E_child hq)).2 hv⟩

end Complete

/-- **Type elimination is sound and complete** (Theorem `mod:th:pos`). -/
theorem sat_iff_passes {φ : Fml σ} (hφ : φ.CompFree) :
    Satisfiable.{u} φ ↔ ∃ g ⊆ occ φ, Passes φ g := by
  constructor
  · rintro ⟨W, _, M, w, hw⟩
    exact ⟨gOf M φ, Finset.filter_subset _ _, passes_of_sat hφ hw⟩
  · rintro ⟨g, -, h⟩
    exact satisfiable_ulift (satisfiable_of_passes hφ h)

/-- **Small models.** A satisfiable formula of `PML(p, s) + ⟨E⟩` has a model with at most
`2^|φ|` worlds. -/
theorem small_model {φ : Fml σ} (hφ : φ.CompFree) (h : Satisfiable.{u} φ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (M : Model σ W) (w : W),
      Fintype.card W ≤ 2 ^ φ.size ∧ φ.Sat M w := by
  obtain ⟨g, -, S, hS, hF⟩ := (sat_iff_passes hφ).1 h
  obtain ⟨t₀, ht₀, h0⟩ := hF.1
  refine ⟨{t // t ∈ S}, inferInstance, ⟨⟨t₀, ht₀⟩⟩, canon φ S, ⟨t₀, ht₀⟩, ?_,
    (canon_truth hφ hS hF φ [] rfl _).2 h0⟩
  have hsub : S ⊆ (occ φ).powerset := fun t ht => Finset.mem_powerset.2 (hS t ht).1.sub
  calc Fintype.card {t // t ∈ S} = S.card := Fintype.card_coe S
    _ ≤ (occ φ).powerset.card := Finset.card_le_card hsub
    _ = 2 ^ (occ φ).card := Finset.card_powerset _
    _ ≤ 2 ^ φ.size := Nat.pow_le_pow_right (by omega) (card_occ_le φ)

/-! ### Deletion reaches the largest self-supporting family -/

/-- The candidate types for the global choice `g`. -/
noncomputable def cand (φ : Fml σ) (g : Finset (List ℕ)) : Finset (Finset (List ℕ)) :=
  (occ φ).powerset.filter (IsType φ g)

/-- One deletion round: keep the types supported by the current family. -/
noncomputable def delStep (φ : Fml σ) (S : Finset (Finset (List ℕ))) :
    Finset (Finset (List ℕ)) :=
  S.filter (Supported φ S)

/-- The surviving types after `|cand φ g|` deletion rounds. -/
noncomputable def survivors (φ : Fml σ) (g : Finset (List ℕ)) : Finset (Finset (List ℕ)) :=
  (delStep φ)^[(cand φ g).card] (cand φ g)

/-- A deflationary map on finite sets is stationary after `|S₀|` rounds from `S₀`. -/
theorem iterate_fixed {α : Type*} [DecidableEq α] (f : Finset α → Finset α)
    (hf : ∀ S, f S ⊆ S) (S₀ : Finset α) : f (f^[S₀.card] S₀) = f^[S₀.card] S₀ := by
  have key : ∀ k, f (f^[k] S₀) = f^[k] S₀ ∨ (f^[k] S₀).card + k ≤ S₀.card := by
    intro k
    induction k with
    | zero => right; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases hk : f (f^[k] S₀) = f^[k] S₀
      · left
        rw [hk, hk]
      · right
        have hlt : (f (f^[k] S₀)).card < (f^[k] S₀).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hf _, hk⟩)
        rcases ih with h | h
        · exact absurd h hk
        · omega
  rcases key S₀.card with h | h
  · exact h
  · have h0 : f^[S₀.card] S₀ = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [h0]
    exact Finset.subset_empty.1 (hf ∅)

theorem Supported.mono {φ : Fml σ} {S S' : Finset (Finset (List ℕ))} (hSS' : S ⊆ S')
    {t : Finset (List ℕ)} (h : Supported φ S t) : Supported φ S' t := by
  intro q R ws args hq hmem
  obtain ⟨u, hu, rest⟩ := h q R ws args hq hmem
  exact ⟨u, fun i => hSS' (hu i), rest⟩

theorem Final.mono {φ : Fml σ} {g : Finset (List ℕ)} {S S' : Finset (Finset (List ℕ))}
    (hSS' : S ⊆ S') (h : Final φ g S) : Final φ g S' := by
  refine ⟨?_, fun q χ hq hg => ?_⟩
  · obtain ⟨t, ht, h0⟩ := h.1
    exact ⟨t, hSS' ht, h0⟩
  · obtain ⟨t, ht, h0⟩ := h.2 q χ hq hg
    exact ⟨t, hSS' ht, h0⟩

theorem delStep_subset (φ : Fml σ) (S : Finset (Finset (List ℕ))) : delStep φ S ⊆ S :=
  Finset.filter_subset _ _

theorem iterate_subset_cand (φ : Fml σ) (g : Finset (List ℕ)) :
    ∀ k, (delStep φ)^[k] (cand φ g) ⊆ cand φ g
  | 0 => subset_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (delStep_subset φ _).trans (iterate_subset_cand φ g k)

/-- Every self-supporting family of types survives every round. -/
theorem subset_iterate {φ : Fml σ} {g : Finset (List ℕ)} {S : Finset (Finset (List ℕ))}
    (hS : ∀ t ∈ S, IsType φ g t ∧ Supported φ S t) :
    ∀ k, S ⊆ (delStep φ)^[k] (cand φ g)
  | 0 => fun t ht => Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hS t ht).1.sub, (hS t ht).1⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    intro t ht
    exact Finset.mem_filter.2 ⟨subset_iterate hS k ht, (hS t ht).2.mono (subset_iterate hS k)⟩

/-- The survivors form a self-supporting family. -/
theorem survivors_spec (φ : Fml σ) (g : Finset (List ℕ)) :
    ∀ t ∈ survivors φ g, IsType φ g t ∧ Supported φ (survivors φ g) t := by
  intro t ht
  refine ⟨(Finset.mem_filter.1 (iterate_subset_cand φ g _ ht)).2, ?_⟩
  have hfix := iterate_fixed (delStep φ) (delStep_subset φ) (cand φ g)
  have ht' : t ∈ delStep φ (survivors φ g) := by
    rw [survivors, hfix]; exact ht
  exact (Finset.mem_filter.1 ht').2

/-- **Deletion decides the certificate**: a certificate for `g` exists iff the survivors pass the
final checks. -/
theorem passes_iff (φ : Fml σ) (g : Finset (List ℕ)) :
    Passes φ g ↔ Final φ g (survivors φ g) := by
  constructor
  · rintro ⟨S, hS, hF⟩
    exact hF.mono (subset_iterate hS _)
  · intro h
    exact ⟨_, survivors_spec φ g, h⟩

/-- **Theorem `mod:th:pos`, layer 1.** A formula of `PML(p, s) + ⟨E⟩` is satisfiable iff for some
global choice `g` among the occurrences of `φ`, the types surviving deletion pass the final
checks. -/
theorem sat_iff_elim {φ : Fml σ} (hφ : φ.CompFree) :
    Satisfiable.{u} φ ↔ ∃ g ∈ (occ φ).powerset, Final φ g (survivors φ g) := by
  rw [sat_iff_passes hφ]
  simp only [Finset.mem_powerset, passes_iff]

/-! ### Counting -/

/-- At most `2^n` global choices. -/
theorem card_globals_le (φ : Fml σ) : (occ φ).powerset.card ≤ 2 ^ φ.size := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by omega) (card_occ_le φ)

/-- At most `2^n` candidate types, hence at most `2^n` deletion rounds. -/
theorem card_cand_le (φ : Fml σ) (g : Finset (List ℕ)) : (cand φ g).card ≤ 2 ^ φ.size :=
  (Finset.card_filter_le _ _).trans (card_globals_le φ)

/-- Each witness search ranges over at most `2^(n·n)` tuples of types. -/
theorem card_tuples_le {φ : Fml σ} {g : Finset (List ℕ)} {S : Finset (Finset (List ℕ))}
    (hS : S ⊆ cand φ g) {q : List ℕ} {R : σ.Sym} {ws : List Op}
    {args : Fin (σ.nargs R + 1) → Fml σ} (hq : φ.subAt q = some (.dia R ws args)) :
    (Fintype.piFinset fun _ : Fin (σ.nargs R + 2) => S).card ≤ 2 ^ (φ.size * φ.size) := by
  rw [Fintype.card_piFinset_const]
  have hr : σ.nargs R + 2 ≤ φ.size :=
    (nargs_add_two_le_size R ws args).trans (size_subAt_le hq)
  calc S.card ^ (σ.nargs R + 2) ≤ (2 ^ φ.size) ^ (σ.nargs R + 2) :=
        Nat.pow_le_pow_left ((Finset.card_le_card hS).trans (card_cand_le φ g)) _
    _ ≤ (2 ^ φ.size) ^ φ.size := Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hr
    _ = 2 ^ (φ.size * φ.size) := (Nat.pow_mul 2 _ _).symm

end Elim

end PML

end Dissertation
