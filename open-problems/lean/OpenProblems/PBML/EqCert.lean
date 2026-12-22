import OpenProblems.PBML.Hall

/-!
# The certificates of Theorem `mod:th:eq` and the elimination procedure

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:eq`. Fix a formula
`φ` of `PML(I, p, s, ¬, ∩)` with coordinate equality tests over a finite signature, and a bound
`a` on the arities of its diamonds. The procedure of the proof is represented as follows.

1. `Names φ a` (step 1): a number `c` of named elements, their Boolean types `nt`, the facts
   `NR` among them (equivalently, a diagram on every set of at most `a` names), and a set
   `J d sel ⊆ [d]` for every list `sel` of the Hall family (`Fam φ d`, Lemma `mod:lem:hall`).
   `Valid1` checks the types, the admissibility of all diagrams among names, and that `J` is
   non-empty and fewer than `|J|` names satisfy `⋁_{j ∈ J} β_j`.
2. `Desc φ c` (step 2): a description of an unnamed element, namely its Boolean type and the
   facts about tuples made of the element (`none`) and named elements (a diagram on the element
   together with each set of names). `DescOK` checks the exclusions `¬ ⋁_{j ∈ J} β_j` and the
   admissibility of these diagrams; `Cand` collects the candidate descriptions.
3. Witness tests (step 3): for a true diamond `k` at a named source `n` (`WitNP`) or at an
   unnamed source with description `D` (`WitDP`), a tuple `t` of *entries* (`Entry`): the source
   (`none`), named elements, and fresh copies of available descriptions (with a tag, so that
   different entries may use different copies of the same description). Distinct entries using
   names use different names. If the support contains at most one unnamed element, the term is
   evaluated with the prescribed facts (`pfN0`, `pfN1`, `pfD`); otherwise with chosen facts `F`
   on the support, which must be admissible.
4. Deletion (step 4): `delStep` keeps the descriptions with witnesses for all their true
   diamonds; `survivors` iterates it `|Cand|` times. `FinalN` requires witnesses for the true
   diamonds of every name and the input at a name or at a surviving description.

`passes_iff`: a set of descriptions closed under witnesses and passing the final checks exists
iff the survivors pass the final checks.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model swapLast)

namespace EqUp

open _root_.OpenProblems.PBML.Small (subs self_mem_subs)

variable {σ : Sig} [Fintype σ.Sym]

section Cert

open Classical

variable (φ : Fml σ) (a : ℕ)

/-- Step 1: named elements with their Boolean types and the facts among them, and one set `J`
for every list of the Hall family. -/
structure Names where
  /-- The number of named elements. -/
  c : ℕ
  /-- The Boolean types of the named elements. -/
  nt : Fin c → BType φ
  /-- The facts among the named elements. -/
  NR : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Fin c) → Bool
  /-- The chosen sets `J`. -/
  J : ∀ d : Fin (a + 1), (Dg σ d → Test φ d) → Finset (Fin d)

variable {φ a}

/-- The facts among the named elements. -/
def nfact (N : Names φ a) : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Fin N.c) → Prop :=
  fun R h => N.NR R h = true

variable (φ a)

/-- The checks of step 1. -/
structure Valid1 (N : Names φ a) : Prop where
  cons : ∀ n, Consistent φ (N.nt n)
  adm : ∀ S : Set (Fin N.c), AdmOn φ S N.nt (nfact N)
  hallJ : ∀ (d : Fin (a + 1)) (sel : Dg σ d → Test φ d), sel ∈ Fam φ d →
    (N.J d sel).Nonempty ∧
      (Finset.univ.filter fun n : Fin N.c => ∃ j ∈ N.J d sel, β φ sel j (N.nt n)).card <
        (N.J d sel).card

/-- Descriptions of unnamed elements: a Boolean type and the facts about tuples made of the
element (`none`) and named elements. -/
abbrev Desc (c : ℕ) :=
  BType φ × (∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Option (Fin c)) → Bool)

variable {φ a}

/-- The facts of a description. -/
def xfact {c : ℕ} (D : Desc φ c) :
    ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Option (Fin c)) → Prop :=
  fun R h => D.2 R h = true

/-- The types of the element of a description (`none`) and of the named elements. -/
def tyX (N : Names φ a) (D : Desc φ N.c) : Option (Fin N.c) → BType φ
  | none => D.1
  | some n => N.nt n

/-- Step 2: a description respecting the exclusions and passing its admissibility tests. -/
structure DescOK (N : Names φ a) (D : Desc φ N.c) : Prop where
  cons : Consistent φ D.1
  excl : ∀ (d : Fin (a + 1)) (sel : Dg σ d → Test φ d), sel ∈ Fam φ d →
    ¬ ∃ j ∈ N.J d sel, β φ sel j D.1
  adm : ∀ S : Set (Option (Fin N.c)), none ∈ S → AdmOn φ S (tyX N D) (xfact D)

/-- The candidate descriptions. -/
noncomputable def Cand (N : Names φ a) : Finset (Desc φ N.c) := Finset.univ.filter (DescOK N)

/-- Entries of a witness tuple: the source (`none`), a named element, or a tagged fresh copy of
a description. -/
abbrev Entry (N : Names φ a) := Option (Fin N.c ⊕ (Desc φ N.c × Fin a))

/-- The types of the entries, for a source of type `src`. -/
def tyE (N : Names φ a) (src : BType φ) : Entry N → BType φ
  | none => src
  | some (.inl n) => N.nt n
  | some (.inr p) => p.1.1

/-- The fresh entries of a tuple. -/
def freshSet {n : ℕ} {N : Names φ a} (t : Fin n → Entry N) : Set (Entry N) :=
  {e | e ∈ Set.range t ∧ ∃ p, e = some (.inr p)}

/-- The facts of a chosen diagram. -/
def ffact {N : Names φ a} (F : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Entry N) → Bool) :
    ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Entry N) → Prop :=
  fun R h => F R h = true

/-- For a named source `n`: the named element of an entry without fresh copies. -/
def nameOf (N : Names φ a) (n : Fin N.c) : Entry N → Fin N.c
  | some (.inl n') => n'
  | _ => n

/-- For a named source `n`: entries as named elements or the unique unnamed element. -/
def liftN (N : Names φ a) (n : Fin N.c) : Entry N → Option (Fin N.c)
  | none => some n
  | some (.inl n') => some n'
  | some (.inr _) => none

/-- For an unnamed source: entries as named elements or the source. -/
def liftD (N : Names φ a) : Entry N → Option (Fin N.c)
  | some (.inl n') => some n'
  | _ => none

/-- Prescribed facts, named source, no unnamed element. -/
def pfN0 (N : Names φ a) (n : Fin N.c) : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Entry N) → Prop :=
  fun R h => N.NR R (nameOf N n ∘ h) = true

/-- Prescribed facts, named source, one fresh unnamed element with description `D`. -/
def pfN1 (N : Names φ a) (n : Fin N.c) (D : Desc φ N.c) :
    ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Entry N) → Prop :=
  fun R h => D.2 R (liftN N n ∘ h) = true

/-- Prescribed facts, unnamed source with description `D`, no other unnamed element. -/
def pfD (N : Names φ a) (D : Desc φ N.c) : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Entry N) → Prop :=
  fun R h => D.2 R (liftD N ∘ h) = true

/-- Chosen facts on the entries of a witness. -/
abbrev Facts (N : Names φ a) := ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Entry N) → Bool

/-- Step 3, named source `n`, diamond `k`, available descriptions `A`: the witness `(t, F)`. -/
def WitNP (N : Names φ a) (A : Set (Desc φ N.c)) (n : Fin N.c) (k : Fin (nD φ))
    (t : Fin (((dias φ).get k).1 + 2) → Entry N) (F : Facts N) : Prop :=
  t 0 = none ∧ (∀ j n', t j = some (.inl n') → n' ≠ n) ∧
    (∀ j p, t j = some (.inr p) → p.1 ∈ A) ∧
    (∀ l, holds φ (tyE N (N.nt n) (t l.succ)) (((dias φ).get k).2.2 l)) ∧
    ((freshSet t = ∅ ∧ fsem (pfN0 N n) ((dias φ).get k).2.1 t) ∨
      (∃ p, freshSet t = {some (.inr p)} ∧ fsem (pfN1 N n p.1) ((dias φ).get k).2.1 t) ∨
      (1 < (freshSet t).encard ∧ fsem (ffact F) ((dias φ).get k).2.1 t ∧
        AdmOn φ (Set.range t) (tyE N (N.nt n)) (ffact F)))

/-- Step 3, unnamed source with description `D`, diamond `k`: the witness `(t, F)`. -/
def WitDP (N : Names φ a) (A : Set (Desc φ N.c)) (D : Desc φ N.c) (k : Fin (nD φ))
    (t : Fin (((dias φ).get k).1 + 2) → Entry N) (F : Facts N) : Prop :=
  t 0 = none ∧ (∀ j p, t j = some (.inr p) → p.1 ∈ A) ∧
    (∀ l, holds φ (tyE N D.1 (t l.succ)) (((dias φ).get k).2.2 l)) ∧
    ((freshSet t = ∅ ∧ fsem (pfD N D) ((dias φ).get k).2.1 t) ∨
      ((freshSet t).Nonempty ∧ fsem (ffact F) ((dias φ).get k).2.1 t ∧
        AdmOn φ (Set.range t) (tyE N D.1) (ffact F)))

/-- A named source has a witness for the diamond `k`. -/
def WitN (N : Names φ a) (A : Set (Desc φ N.c)) (n : Fin N.c) (k : Fin (nD φ)) : Prop :=
  ∃ t F, WitNP N A n k t F

/-- An unnamed source with description `D` has a witness for the diamond `k`. -/
def WitD (N : Names φ a) (A : Set (Desc φ N.c)) (D : Desc φ N.c) (k : Fin (nD φ)) : Prop :=
  ∃ t F, WitDP N A D k t F

/-- Every true diamond of the description has a witness. -/
def Supported (N : Names φ a) (A : Set (Desc φ N.c)) (D : Desc φ N.c) : Prop :=
  ∀ k, holds φ D.1 (diaOf φ k) → WitD N A D k

/-- The final checks: witnesses for the true diamonds of the names, and the input at a name or
at an available description. -/
def FinalN (N : Names φ a) (A : Set (Desc φ N.c)) : Prop :=
  (∀ n k, holds φ (N.nt n) (diaOf φ k) → WitN N A n k) ∧
    ((∃ n, holds φ (N.nt n) φ) ∨ ∃ D ∈ A, holds φ D.1 φ)

/-- A set of candidate descriptions closed under witnesses that passes the final checks. -/
def Passes (N : Names φ a) : Prop :=
  ∃ S : Finset (Desc φ N.c), S ⊆ Cand N ∧ (∀ D ∈ S, Supported N (↑S) D) ∧ FinalN N (↑S)

/-! ### Monotonicity and deletion -/

omit [Fintype σ.Sym] in
theorem WitNP.mono {N : Names φ a} {A A' : Set (Desc φ N.c)} (hA : A ⊆ A') {n : Fin N.c}
    {k : Fin (nD φ)} {t : Fin (((dias φ).get k).1 + 2) → Entry N} {F : Facts N}
    (h : WitNP N A n k t F) : WitNP N A' n k t F :=
  ⟨h.1, h.2.1, fun j p hj => hA (h.2.2.1 j p hj), h.2.2.2⟩

omit [Fintype σ.Sym] in
theorem WitDP.mono {N : Names φ a} {A A' : Set (Desc φ N.c)} (hA : A ⊆ A') {D : Desc φ N.c}
    {k : Fin (nD φ)} {t : Fin (((dias φ).get k).1 + 2) → Entry N} {F : Facts N}
    (h : WitDP N A D k t F) : WitDP N A' D k t F :=
  ⟨h.1, fun j p hj => hA (h.2.1 j p hj), h.2.2⟩

omit [Fintype σ.Sym] in
theorem Supported.mono {N : Names φ a} {A A' : Set (Desc φ N.c)} (hA : A ⊆ A')
    {D : Desc φ N.c} (h : Supported N A D) : Supported N A' D := by
  intro k hk
  obtain ⟨t, F, h'⟩ := h k hk
  exact ⟨t, F, h'.mono hA⟩

omit [Fintype σ.Sym] in
theorem FinalN.mono {N : Names φ a} {A A' : Set (Desc φ N.c)} (hA : A ⊆ A')
    (h : FinalN N A) : FinalN N A' := by
  refine ⟨fun n k hk => ?_, ?_⟩
  · obtain ⟨t, F, h'⟩ := h.1 n k hk
    exact ⟨t, F, h'.mono hA⟩
  · rcases h.2 with h' | ⟨D, hD, h'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨D, hA hD, h'⟩

/-- One deletion round. -/
noncomputable def delStep (N : Names φ a) (S : Finset (Desc φ N.c)) : Finset (Desc φ N.c) :=
  S.filter (Supported N ↑S)

/-- The surviving descriptions after `|Cand|` deletion rounds. -/
noncomputable def survivors (N : Names φ a) : Finset (Desc φ N.c) :=
  (delStep N)^[(Cand N).card] (Cand N)

omit [Fintype σ.Sym] in
theorem delStep_subset (N : Names φ a) (S : Finset (Desc φ N.c)) : delStep N S ⊆ S :=
  Finset.filter_subset _ _

theorem iterate_subset_cand (N : Names φ a) : ∀ k, (delStep N)^[k] (Cand N) ⊆ Cand N
  | 0 => subset_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (delStep_subset N _).trans (iterate_subset_cand N k)

theorem subset_iterate {N : Names φ a} {S : Finset (Desc φ N.c)} (hS : S ⊆ Cand N)
    (hsup : ∀ D ∈ S, Supported N (↑S) D) : ∀ k, S ⊆ (delStep N)^[k] (Cand N)
  | 0 => hS
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    intro D hD
    have ih := subset_iterate hS hsup k
    exact Finset.mem_filter.2 ⟨ih hD, (hsup D hD).mono (Finset.coe_subset.2 ih)⟩

theorem survivors_spec (N : Names φ a) :
    survivors N ⊆ Cand N ∧ ∀ D ∈ survivors N, Supported N (↑(survivors N)) D := by
  refine ⟨iterate_subset_cand N _, fun D hD => ?_⟩
  have hfix := Dissertation.PML.Elim.iterate_fixed (delStep N) (delStep_subset N) (Cand N)
  have hD' : D ∈ delStep N (survivors N) := by
    rw [survivors, hfix]; exact hD
  exact (Finset.mem_filter.1 hD').2

/-- **Deletion decides the certificate.** -/
theorem passes_iff (N : Names φ a) : Passes N ↔ FinalN N ↑(survivors N) := by
  constructor
  · rintro ⟨S, hS, hsup, hF⟩
    exact hF.mono (Finset.coe_subset.2 (subset_iterate hS hsup _))
  · intro h
    exact ⟨_, (survivors_spec N).1, (survivors_spec N).2, h⟩

/-! ### Counting -/

/-- The number of lists in the Hall families of lengths `d ≤ a`. -/
noncomputable def famSize (φ : Fml σ) (a : ℕ) : ℕ := ∑ d : Fin (a + 1), (Fam φ d).card

theorem card_Desc_le {a : ℕ} (hσ : ∀ R : σ.Sym, σ.nargs R + 2 ≤ a) (c : ℕ) :
    Fintype.card (Desc φ c) ≤ 2 ^ (Small.nL φ + Fintype.card σ.Sym * (c + 1) ^ a) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prop, Fintype.card_fin, Fintype.card_pi,
    pow_add]
  refine Nat.mul_le_mul_left _ ?_
  calc ∏ R : σ.Sym, Fintype.card ((Fin (σ.nargs R + 2) → Option (Fin c)) → Bool)
      ≤ ∏ _R : σ.Sym, 2 ^ ((c + 1) ^ a) := by
        refine Finset.prod_le_prod' fun R _ => ?_
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_option,
          Fintype.card_fin, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (hσ R))
    _ = 2 ^ (Fintype.card σ.Sym * (c + 1) ^ a) := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm]

end Cert

end EqUp

end PBML

end OpenProblems
