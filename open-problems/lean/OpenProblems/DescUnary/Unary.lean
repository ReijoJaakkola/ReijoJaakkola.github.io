import OpenProblems.DescUnary.Syntax
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# 015: unary structures, multiplicities and the description complexity `C(𝔐)`

The vocabulary of 015 is `τ = {P₀, …, P_{k−1}}` of unary predicates (`uvoc k`). A *complete
unary type* is a function `Fin k → Bool` (`UType k`), so there are `t = 2^k` of them. The type
realized at an element is `typeOf I a`, and `mult I π` is the multiplicity `|π|_𝔐` of the type
`π`.

* `nonempty_iso_iff_mult`: two finite unary structures are isomorphic exactly when all
  multiplicities agree. On a fixed domain size one multiplicity can be omitted
  (`nonempty_iso_iff_mult_ne`); this is the worked example at the start of the manuscript
  (`worked_example`: on seven elements with one predicate, `|P|` determines the structure).
* `second f`: the second-largest value of `f` over the types, counted with multiplicity: the
  largest `min (f π) (f σ)` over distinct `π, σ`. `m₂ I = second (mult I)` is the number `m` of
  Theorem `una:thm:det`; `exists_second` describes it through a most frequent type.
* `C I`: the minimum size of a sentence defining `I` up to isomorphism among the structures on
  `Fin n`, where `n` is the size of `I`. A defining sentence exists (`exists_defining`): for every
  realized type `π`, *at least `|π|_𝔐` elements have type `π`*. So the minimum is well defined.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

/-- The unary vocabulary `{P₀, …, P_{k−1}}`. -/
abbrev uvoc (k : ℕ) : Vocab := ⟨Fin k, fun _ => 1⟩

/-- Complete unary types: the truth value of each predicate. -/
abbrev UType (k : ℕ) := Fin k → Bool

variable {k : ℕ}

/-- The one-element tuple. -/
def tup {A : Type*} (a : A) : Fin 1 → A := fun _ => a

theorem eq_tup {A : Type*} (v : Fin 1 → A) : v = tup (v 0) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

section Types

variable {A : Type*}

open Classical in
/-- The complete unary type realized at `a`. -/
noncomputable def typeOf (I : (uvoc k).Interp A) (a : A) : UType k := fun i => decide (I i (tup a))

theorem typeOf_eq_true (I : (uvoc k).Interp A) (a : A) (i : Fin k) :
    typeOf I a i = true ↔ I i (tup a) := by
  simp [typeOf]

/-- A bijection preserves the relations exactly when it preserves the types. -/
theorem map_rel_iff_typeOf {B : Type*} (I : (uvoc k).Interp A) (J : (uvoc k).Interp B)
    (e : A → B) : (∀ R v, I R v ↔ J R (e ∘ v)) ↔ ∀ a, typeOf J (e a) = typeOf I a := by
  constructor
  · intro h a
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [typeOf_eq_true, typeOf_eq_true]
    exact (h i (tup a)).symm
  · intro h R v
    rw [eq_tup v]
    have := congrFun (h (v 0)) R
    rw [Bool.eq_iff_iff, typeOf_eq_true, typeOf_eq_true] at this
    exact this.symm

/-- The multiplicity `|π|_𝔐` of the type `π`. -/
noncomputable def mult [Fintype A] (I : (uvoc k).Interp A) (π : UType k) : ℕ :=
  (Finset.univ.filter fun a => typeOf I a = π).card

/-- The multiplicities add up to the size of the domain. -/
theorem sum_mult [Fintype A] (I : (uvoc k).Interp A) :
    ∑ π, mult I π = Fintype.card A := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := typeOf I) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  rfl

theorem card_fiber [Fintype A] (I : (uvoc k).Interp A) (π : UType k) :
    Fintype.card {a // typeOf I a = π} = mult I π :=
  Fintype.card_of_subtype _ (by simp)

/-- **Isomorphism of unary structures.** Two finite unary structures are isomorphic exactly when
every complete unary type has the same multiplicity in both. -/
theorem nonempty_iso_iff_mult {B : Type*} [Fintype A] [Fintype B] (I : (uvoc k).Interp A)
    (J : (uvoc k).Interp B) : Nonempty (Iso I J) ↔ ∀ π, mult I π = mult J π := by
  constructor
  · rintro ⟨e⟩ π
    have h := (map_rel_iff_typeOf I J e.toEquiv).mp e.map_rel
    rw [← card_fiber, ← card_fiber]
    refine Fintype.card_congr (e.toEquiv.subtypeEquiv fun a => ?_)
    rw [h a]
  · intro h
    have hf : ∀ π, {a // typeOf I a = π} ≃ {b // typeOf J b = π} := fun π =>
      Fintype.equivOfCardEq (by rw [card_fiber, card_fiber, h π])
    let e : A ≃ B := Equiv.ofFiberEquiv hf
    exact ⟨⟨e, (map_rel_iff_typeOf I J e).mpr fun a => Equiv.ofFiberEquiv_map hf a⟩⟩

/-- On domains of the same size, the multiplicity of any one type `π₀` is determined by the
others. -/
theorem nonempty_iso_iff_mult_ne {B : Type*} [Fintype A] [Fintype B] (I : (uvoc k).Interp A)
    (J : (uvoc k).Interp B) (hcard : Fintype.card A = Fintype.card B) (π₀ : UType k) :
    Nonempty (Iso I J) ↔ ∀ π, π ≠ π₀ → mult I π = mult J π := by
  rw [nonempty_iso_iff_mult]
  refine ⟨fun h π _ => h π, fun h π => ?_⟩
  by_cases hπ : π = π₀
  · subst hπ
    have hI := sum_mult I
    have hJ := sum_mult J
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)] at hI hJ
    have : ∑ σ ∈ Finset.univ.erase π, mult I σ = ∑ σ ∈ Finset.univ.erase π, mult J σ :=
      Finset.sum_congr rfl fun σ hσ => h σ (Finset.ne_of_mem_erase hσ)
    omega
  · exact h π hπ

end Types

/-! ## The worked example -/

/-- The type of the elements of `P` in the vocabulary with one predicate. -/
def inP : UType 1 := fun _ => true

/-- **Worked example** (start of the manuscript). With one predicate `P` on seven elements, the
isomorphism class is determined by `|P|` alone: `|¬P| = 7 − |P|`. -/
theorem worked_example (I J : (uvoc 1).Interp (Fin 7)) :
    Nonempty (Iso I J) ↔ mult I inP = mult J inP := by
  rw [nonempty_iso_iff_mult_ne I J rfl (fun _ => false)]
  constructor
  · intro h; exact h inP (fun h' => by simpa [inP] using congrFun h' 0)
  · intro h π hπ
    have : π = inP := by
      funext i
      rw [Subsingleton.elim i 0]
      cases hπ0 : π 0
      · exact absurd (funext fun j => by rw [Subsingleton.elim j 0]; exact hπ0) hπ
      · rfl
    rw [this]; exact h

/-! ## Type formulas -/

/-- The literal `P_i(x)` (for `b = true`) or `¬P_i(x)` (for `b = false`). -/
def lit (i : Fin k) (b : Bool) (x : ℕ) : Fml (uvoc k) :=
  if b then .rel i (fun _ => x) else .nrel i (fun _ => x)

/-- The formula `π(x)`: the conjunction of the literals of the type `π`. -/
def tyF (π : UType k) (x : ℕ) : Fml (uvoc k) :=
  bigAnd ((List.finRange k).map fun i => lit i (π i) x)

/-- The formula `¬π(x)` in negation normal form. -/
def ntyF (π : UType k) (x : ℕ) : Fml (uvoc k) :=
  bigOr ((List.finRange k).map fun i => lit i (!π i) x)

section TypeFormulas

variable {A : Type*} (I : (uvoc k).Interp A)

theorem holds_lit (i : Fin k) (b : Bool) (x : ℕ) (s : ℕ → A) :
    (lit i b x).Holds I s ↔ typeOf I (s x) i = b := by
  have h := typeOf_eq_true I (s x) i
  cases b
  · simp only [lit, Bool.false_eq_true, ite_false, Fml.Holds]
    change ¬ I i (tup (s x)) ↔ _
    rw [← h]
    simp
  · simp only [lit, ite_true, Fml.Holds]
    change I i (tup (s x)) ↔ _
    rw [← h]

theorem holds_tyF (π : UType k) (x : ℕ) (s : ℕ → A) :
    (tyF π x).Holds I s ↔ typeOf I (s x) = π := by
  rw [tyF, holds_bigAnd]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, holds_lit]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem holds_ntyF (π : UType k) (x : ℕ) (s : ℕ → A) :
    (ntyF π x).Holds I s ↔ typeOf I (s x) ≠ π := by
  rw [ntyF, holds_bigOr]
  simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and, holds_lit]
  constructor
  · rintro ⟨i, hi⟩ h
    rw [h] at hi
    cases hπ : π i <;> simp [hπ] at hi
  · intro h
    by_contra h'
    push Not at h'
    apply h
    funext i
    have := h' i
    cases hπ : π i <;> cases ht : typeOf I (s x) i <;> simp_all

end TypeFormulas

theorem free_lit {i : Fin k} {b : Bool} {x z : ℕ} (h : (lit i b x).Free z) : z = x := by
  cases b
  · simp only [lit, Bool.false_eq_true, ite_false, Fml.Free] at h
    obtain ⟨_, h⟩ := h; exact h.symm
  · simp only [lit, ite_true, Fml.Free] at h
    obtain ⟨_, h⟩ := h; exact h.symm

theorem free_tyF {π : UType k} {x z : ℕ} (h : (tyF π x).Free z) : z = x := by
  obtain ⟨ψ, hψ, hz⟩ := free_bigAnd h
  simp only [List.mem_map] at hψ
  obtain ⟨i, _, rfl⟩ := hψ
  exact free_lit hz

theorem free_ntyF {π : UType k} {x z : ℕ} (h : (ntyF π x).Free z) : z = x := by
  obtain ⟨ψ, hψ, hz⟩ := free_bigOr h
  simp only [List.mem_map] at hψ
  obtain ⟨i, _, rfl⟩ := hψ
  exact free_lit hz

theorem size_lit (i : Fin k) (b : Bool) (x : ℕ) : (lit i b x).size = 1 := by
  cases b <;> rfl

theorem size_tyF_le (π : UType k) (x : ℕ) : (tyF π x).size ≤ 2 * k + 2 := by
  refine (size_bigAnd_le _).trans ?_
  simp only [List.map_map, List.length_map, List.length_finRange]
  have : (List.map (Fml.size ∘ fun i => lit i (π i) x) (List.finRange k)).sum = k := by
    have : (Fml.size ∘ fun i => lit i (π i) x) = fun _ => 1 := funext fun i => size_lit _ _ _
    rw [this]; simp
  omega

theorem size_ntyF_le (π : UType k) (x : ℕ) : (ntyF π x).size ≤ 2 * k + 2 := by
  refine (size_bigOr_le _).trans ?_
  simp only [List.map_map, List.length_map, List.length_finRange]
  have : (List.map (Fml.size ∘ fun i => lit i (!π i) x) (List.finRange k)).sum = k := by
    have : (Fml.size ∘ fun i => lit i (!π i) x) = fun _ => 1 := funext fun i => size_lit _ _ _
    rw [this]; simp
  omega

/-! ## The second-largest multiplicity -/

section Second

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second-largest value of `f`, counted with multiplicity (ties and zeros included): the
largest `min (f π) (f σ)` over pairs of distinct arguments. -/
def second (f : ι → ℕ) : ℕ :=
  (Finset.univ.offDiag).sup fun p => min (f p.1) (f p.2)

theorem min_le_second (f : ι → ℕ) {a b : ι} (hab : a ≠ b) : min (f a) (f b) ≤ second f := by
  have hmem : (a, b) ∈ (Finset.univ : Finset ι).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩
  unfold second
  exact Finset.le_sup (f := fun p : ι × ι => min (f p.1) (f p.2)) hmem

/-- **The second-largest value through a most frequent argument.** If there are at least two
arguments, there are `π ≠ σ` with `π` a largest value, `f σ = second f`, and every argument other
than `π` has value at most `second f`. -/
theorem exists_second (f : ι → ℕ) (h : 2 ≤ Fintype.card ι) :
    ∃ π σ, π ≠ σ ∧ (∀ ρ, f ρ ≤ f π) ∧ f σ = second f ∧ ∀ ρ, ρ ≠ π → f ρ ≤ second f := by
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨π, -, hπ⟩ := Finset.exists_max_image Finset.univ f hne
  have hne' : (Finset.univ.erase π).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ π), Finset.card_univ]
    omega
  obtain ⟨σ, hσmem, hσ⟩ := Finset.exists_max_image (Finset.univ.erase π) f hne'
  have hπσ : π ≠ σ := fun h => (Finset.ne_of_mem_erase hσmem) h.symm
  have hle : second f ≤ f σ := by
    refine Finset.sup_le fun p hp => ?_
    obtain ⟨-, -, hp⟩ := Finset.mem_offDiag.mp hp
    by_cases h1 : p.1 = π
    · have h2 : p.2 ≠ π := fun h2 => hp (h1.trans h2.symm)
      exact (min_le_right _ _).trans (hσ _ (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩))
    · exact (min_le_left _ _).trans (hσ _ (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩))
  have hge : f σ ≤ second f := by
    have := min_le_second f hπσ
    rwa [min_eq_right (hπ σ (Finset.mem_univ σ))] at this
  refine ⟨π, σ, hπσ, fun ρ => hπ ρ (Finset.mem_univ ρ), le_antisymm hge hle, fun ρ hρ => ?_⟩
  exact (hσ ρ (Finset.mem_erase.mpr ⟨hρ, Finset.mem_univ ρ⟩)).trans hge

end Second

/-- `m₂(𝔐)`: the second-largest multiplicity of a complete unary type, counting zeros and ties. -/
noncomputable def m₂ {A : Type*} [Fintype A] (I : (uvoc k).Interp A) : ℕ := second (mult I)

theorem card_utype (k : ℕ) : Fintype.card (UType k) = 2 ^ k := by
  show Fintype.card (Fin k → Bool) = 2 ^ k
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem two_le_card_utype (hk : 1 ≤ k) : 2 ≤ Fintype.card (UType k) := by
  rw [card_utype]
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk

/-! ## Description complexity -/

/-- The counting sentence: for each realized type `π`, at least `|π|_𝔐` elements have type
`π`. -/
noncomputable def countSentence {n : ℕ} (I : (uvoc k).Interp (Fin n)) : Fml (uvoc k) :=
  bigAnd (((Finset.univ.filter fun π => 1 ≤ mult I π).toList).map fun π =>
    atLeast 0 (List.range' 1 (mult I π - 1)) (tyF π 0))

theorem isSentence_countSentence {n : ℕ} (I : (uvoc k).Interp (Fin n)) :
    (countSentence I).IsSentence := by
  intro z hz
  obtain ⟨ψ, hψ, hz⟩ := free_bigAnd hz
  simp only [List.mem_map] at hψ
  obtain ⟨π, -, rfl⟩ := hψ
  obtain ⟨h1, h2, -⟩ := free_atLeast hz
  exact h2 (free_tyF h1)

open Classical in
theorem holds_countSentence {n : ℕ} (I J : (uvoc k).Interp (Fin n)) (s : ℕ → Fin n) :
    (countSentence I).Holds J s ↔ ∀ π, mult I π = mult J π := by
  have hcount : ∀ π, (Finset.univ.filter fun a =>
      (tyF π 0).Holds J (Function.update s 0 a)).card = mult J π := by
    intro π
    unfold mult
    congr 1
    apply Finset.filter_congr
    intro a _
    rw [holds_tyF, Function.update_self]
  have hle : (∀ π, 1 ≤ mult I π → mult I π ≤ mult J π) ↔ ∀ π, mult I π = mult J π := by
    constructor
    · intro h
      have hle' : ∀ π ∈ (Finset.univ : Finset (UType k)), mult I π ≤ mult J π := by
        intro π _
        by_cases h0 : 1 ≤ mult I π
        · exact h π h0
        · omega
      have hsum : ∑ π, mult I π = ∑ π, mult J π := by rw [sum_mult, sum_mult]
      intro π
      exact (Finset.sum_eq_sum_iff_of_le hle').mp hsum π (Finset.mem_univ π)
    · intro h π _
      rw [h π]
  rw [← hle, countSentence, holds_bigAnd]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun π => imp_congr_right fun hπ => ?_
  have hnd : (List.range' 1 (mult I π - 1)).Nodup := List.nodup_range'
  have hy : 0 ∉ List.range' 1 (mult I π - 1) := by
    intro h
    rw [List.mem_range'] at h
    obtain ⟨i, _, hi⟩ := h
    omega
  have hψ : ∀ u ∈ List.range' 1 (mult I π - 1), ¬ (tyF π 0).Free u := by
    intro u hu h
    rw [free_tyF h] at hu
    exact hy hu
  rw [holds_atLeast J hnd hy hψ, hcount, List.length_range']
  omega

/-- **A defining sentence exists.** Every structure on `Fin n` is defined, up to isomorphism among
the structures on `Fin n`, by its counting sentence. -/
theorem defines_countSentence {n : ℕ} (I : (uvoc k).Interp (Fin n)) :
    DefinesAmongCard (countSentence I) n I := by
  refine ⟨isSentence_countSentence I, fun J => ?_⟩
  rw [nonempty_iso_iff_mult]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    constructor
    · intro _ π
      have h1 : mult J π = 0 := by
        unfold mult; rw [Finset.card_eq_zero]; ext a; exact a.elim0
      have h2 : mult I π = 0 := by
        unfold mult; rw [Finset.card_eq_zero]; ext a; exact a.elim0
      rw [h1, h2]
    · intro _ s; exact (s 0).elim0
  · rw [models_iff_holds J (isSentence_countSentence I) (fun _ => ⟨0, hn⟩),
      holds_countSentence I J]
    exact ⟨fun h π => (h π).symm, fun h π => (h π).symm⟩

theorem exists_defining {n : ℕ} (I : (uvoc k).Interp (Fin n)) :
    ∃ s : ℕ, ∃ φ : Fml (uvoc k), DefinesAmongCard φ n I ∧ φ.size = s :=
  ⟨_, _, defines_countSentence I, rfl⟩

open Classical in
/-- **Description complexity** `C(𝔐)`: the minimum size of a first-order sentence defining `𝔐`
up to isomorphism among the structures with the same number of elements (on `Fin n`). -/
noncomputable def C {n : ℕ} (I : (uvoc k).Interp (Fin n)) : ℕ := Nat.find (exists_defining I)

theorem C_le {n : ℕ} {I : (uvoc k).Interp (Fin n)} {φ : Fml (uvoc k)}
    (h : DefinesAmongCard φ n I) : C I ≤ φ.size := by
  classical
  exact Nat.find_min' (exists_defining I) ⟨φ, h, rfl⟩

theorem exists_C {n : ℕ} (I : (uvoc k).Interp (Fin n)) :
    ∃ φ : Fml (uvoc k), DefinesAmongCard φ n I ∧ φ.size = C I := by
  classical
  exact Nat.find_spec (exists_defining I)

theorem le_C {n : ℕ} {I : (uvoc k).Interp (Fin n)} {b : ℕ}
    (h : ∀ φ : Fml (uvoc k), DefinesAmongCard φ n I → b ≤ φ.size) : b ≤ C I := by
  obtain ⟨φ, hφ, hs⟩ := exists_C I
  exact hs ▸ h φ hφ

end DescUnary

end OpenProblems
