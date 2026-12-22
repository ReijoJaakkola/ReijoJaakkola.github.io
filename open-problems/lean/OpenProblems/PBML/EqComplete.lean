import OpenProblems.PBML.EqTruth

/-!
# Completeness of the certificates of Theorem `mod:th:eq`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:eq`: "Completeness
follows by taking `C` from an actual model, reading off its diagrams and descriptions, and using
its witnesses in each deletion round."

Let `φ` hold at `w` in a model `M`, and let every diamond of `φ` have arity at most `a`.

* For every list `sel` of the Hall family of length `d ≤ a`, Lemma `mod:lem:hall` gives a
  non-empty `J` with `|⋃_{j ∈ J} β_j^M| < |J|` (`hJ`). The *marked* elements are the elements
  of these deficient unions; there are at most `(a - 1) P` of them, where `P = famSize φ a` is
  the number of lists (`card_marked`).
* The names are the marked elements with their actual types and facts (`cNames`); they pass the
  checks of step 1 (`valid1_cNames`).
* An unmarked element `x` has the description `descOf x`: its type and the actual facts about
  tuples made of `x` and names. The available descriptions are those of unmarked elements
  (`avail`); they are candidates (`descOK_descOf`).
* An actual witness tuple `b` of a true diamond gives a witness tuple of entries (`entOf`): the
  source, names, and fresh copies of the descriptions of the other unmarked elements, tagged by
  a position where they occur. Its facts are the actual ones (`actF`).

`passes_complete`: the available descriptions are closed under witnesses and pass the final
checks.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model swapLast)

namespace EqUp

open _root_.OpenProblems.PBML.Small (subs self_mem_subs)

variable {σ : Sig} [Fintype σ.Sym]

section Complete

open Classical

variable (φ : Fml σ) {W : Type u} (M : Model σ W) (a : ℕ)

/-! ### Marked elements -/

/-- A Hall witness `J` for every list of the family (Lemma `mod:lem:hall`). -/
noncomputable def hJ (d : ℕ) (sel : Dg σ d → Test φ d) : Finset (Fin d) :=
  if h : sel ∈ Fam φ d then Classical.choose (hall_deficient M h) else ∅

variable {φ M} in
theorem hJ_spec {d : ℕ} {sel : Dg σ d → Test φ d} (h : sel ∈ Fam φ d) :
    (hJ φ M d sel).Nonempty ∧
      (⋃ j ∈ hJ φ M d sel, {x : W | β φ sel j (Small.tp M φ x)}).encard < (hJ φ M d sel).card := by
  unfold hJ
  rw [dite_eq_left h]
  exact Classical.choose_spec (hall_deficient M h)

/-- The lists of the Hall families of lengths `d ≤ a`. -/
noncomputable def pairs : Finset (Σ d : Fin (a + 1), Dg σ d → Test φ d) :=
  Finset.univ.sigma fun d => Fam φ d

theorem card_pairs : (pairs φ a).card = famSize φ a := by
  rw [pairs, Finset.card_sigma]
  rfl

/-- The deficient union of a list, as a finite set. -/
noncomputable def defF (p : Σ d : Fin (a + 1), Dg σ d → Test φ d) : Finset W :=
  if h : p.2 ∈ Fam φ p.1 then (Set.finite_of_encard_le_coe (hJ_spec (M := M) h).2.le).toFinset
  else ∅

theorem mem_defF {p : Σ d : Fin (a + 1), Dg σ d → Test φ d} (hp : p.2 ∈ Fam φ p.1) {x : W} :
    x ∈ defF φ M a p ↔ ∃ j ∈ hJ φ M p.1 p.2, β φ p.2 j (Small.tp M φ x) := by
  unfold defF
  rw [dite_eq_left hp, Set.Finite.mem_toFinset]
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]

/-- The marked elements: the union of the deficient unions. -/
noncomputable def marked : Finset W := (pairs φ a).biUnion (defF φ M a)

theorem mem_marked {x : W} : x ∈ marked φ M a ↔
    ∃ p ∈ pairs φ a, ∃ j ∈ hJ φ M p.1 p.2, β φ p.2 j (Small.tp M φ x) := by
  unfold marked
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨p, hp, (mem_defF φ M a (Finset.mem_sigma.1 hp).2).1 hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨p, hp, (mem_defF φ M a (Finset.mem_sigma.1 hp).2).2 hx⟩

theorem not_marked {x : W} (hx : x ∉ marked φ M a) (d : Fin (a + 1)) (sel : Dg σ d → Test φ d)
    (hsel : sel ∈ Fam φ d) : ¬ ∃ j ∈ hJ φ M d sel, β φ sel j (Small.tp M φ x) := fun h =>
  hx ((mem_marked φ M a).2 ⟨⟨d, sel⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hsel⟩, h⟩)

/-- At most `(a - 1) P` elements are marked. -/
theorem card_marked : (marked φ M a).card ≤ (a - 1) * famSize φ a := by
  calc (marked φ M a).card ≤ ∑ p ∈ pairs φ a, (defF φ M a p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs φ a, (a - 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hsel := (Finset.mem_sigma.1 hp).2
        have hs := hJ_spec (M := M) hsel
        have hfin := Set.finite_of_encard_le_coe hs.2.le
        have hcard : (defF φ M a p).card = hfin.toFinset.card := by
          unfold defF
          rw [dite_eq_left hsel]
        have h1 : ((defF φ M a p).card : ℕ∞) < (hJ φ M p.1 p.2).card := by
          rw [hcard, ← hfin.encard_eq_coe_toFinset_card]
          exact hs.2
        have h2 : (hJ φ M p.1 p.2).card ≤ p.1 := by
          simpa using Finset.card_le_univ (hJ φ M p.1 p.2)
        have h3 : (p.1 : ℕ) ≤ a := p.1.is_le
        have h1' : (defF φ M a p).card < (hJ φ M p.1 p.2).card := by exact_mod_cast h1
        omega
    _ = (a - 1) * famSize φ a := by
        rw [Finset.sum_const, smul_eq_mul, card_pairs, Nat.mul_comm]

/-! ### Names -/

/-- The marked elements, enumerated. -/
noncomputable def en : Fin (marked φ M a).card → W := fun n => ((marked φ M a).equivFin.symm n).1

theorem en_injective : Function.Injective (en φ M a) := fun _ _ h =>
  (marked φ M a).equivFin.symm.injective (Subtype.ext h)

theorem en_mem (n : Fin (marked φ M a).card) : en φ M a n ∈ marked φ M a :=
  ((marked φ M a).equivFin.symm n).2

/-- The index of a marked element. -/
noncomputable def idx {x : W} (h : x ∈ marked φ M a) : Fin (marked φ M a).card :=
  (marked φ M a).equivFin ⟨x, h⟩

theorem en_idx {x : W} (h : x ∈ marked φ M a) : en φ M a (idx φ M a h) = x := by
  simp [en, idx]

/-- The names read off the model. -/
noncomputable def cNames : Names φ a where
  c := (marked φ M a).card
  nt n := Small.tp M φ (en φ M a n)
  NR R h := decide (en φ M a ∘ h ∈ M.rel R)
  J d sel := hJ φ M d sel

/-- The names read off the model pass the checks of step 1. -/
theorem valid1_cNames : Valid1 φ a (cNames φ M a) where
  cons n := consistent_tp M _
  adm S := AdmOn.comp (ty' := Small.tp M φ) (fact' := fun R h => h ∈ M.rel R) (en φ M a)
    (en_injective φ M a).injOn (fun _ _ => rfl)
    (fun R h' _ => by simp [nfact, cNames]) (admOn_actual M _)
  hallJ d sel hsel := by
    have hs := hJ_spec (M := M) hsel
    refine ⟨hs.1, ?_⟩
    have key : ∀ F : Finset (Fin (marked φ M a).card),
        (∀ n ∈ F, ∃ j ∈ hJ φ M d sel, β φ sel j (Small.tp M φ (en φ M a n))) →
          F.card < (hJ φ M d sel).card := by
      intro F hF
      have hsub : en φ M a '' (F : Set (Fin (marked φ M a).card)) ⊆
          ⋃ j ∈ hJ φ M d sel, {x : W | β φ sel j (Small.tp M φ x)} := by
        rintro _ ⟨n, hn, rfl⟩
        obtain ⟨j, hj, hβ⟩ := hF n hn
        exact Set.mem_biUnion hj hβ
      have h := (Set.encard_le_encard hsub).trans_lt hs.2
      rw [(en_injective φ M a).encard_image, Set.encard_coe_eq_coe_finsetCard] at h
      exact_mod_cast h
    exact key _ fun n hn => (Finset.mem_filter.1 hn).2

/-! ### Descriptions -/

/-- An element together with the names. -/
noncomputable def liftX (x : W) : Option (Fin (marked φ M a).card) → W := fun o => o.elim x (en φ M a)

theorem liftX_injective {x : W} (hx : x ∉ marked φ M a) : Function.Injective (liftX φ M a x) := by
  rintro (_ | n) (_ | n') h
  · rfl
  · have h' : x = en φ M a n' := h
    exact absurd (by rw [h']; exact en_mem φ M a n') hx
  · have h' : en φ M a n = x := h
    exact absurd (by rw [← h']; exact en_mem φ M a n) hx
  · exact congrArg some (en_injective φ M a h)

/-- The description of an element: its type and the facts about it together with names. -/
noncomputable def descOf (x : W) : Desc φ (cNames φ M a).c :=
  (Small.tp M φ x, fun R h => decide (liftX φ M a x ∘ h ∈ M.rel R))

/-- The descriptions of the unmarked elements. -/
noncomputable def avail : Finset (Desc φ (cNames φ M a).c) :=
  Finset.univ.filter fun D => ∃ x, x ∉ marked φ M a ∧ descOf φ M a x = D

theorem mem_avail {x : W} (hx : x ∉ marked φ M a) : descOf φ M a x ∈ avail φ M a :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩

/-- The descriptions of unmarked elements pass the checks of step 2. -/
theorem descOK_descOf {x : W} (hx : x ∉ marked φ M a) :
    DescOK (cNames φ M a) (descOf φ M a x) where
  cons := consistent_tp M x
  excl d sel hsel := not_marked φ M a hx d sel hsel
  adm S _ := AdmOn.comp (ty' := Small.tp M φ) (fact' := fun R h => h ∈ M.rel R)
    (liftX φ M a x) (liftX_injective φ M a hx).injOn
    (fun o _ => by rcases o with _ | n <;> rfl)
    (fun R h' _ => decide_eq_true_iff.symm) (admOn_actual M _)

theorem avail_subset : avail φ M a ⊆ Cand (cNames φ M a) := by
  intro D hD
  obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.1 hD).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, descOK_descOf φ M a hx⟩

/-! ### Witnesses -/

/-- The entry of the element `y` in a witness tuple `b` with source `s`: the source, a name, or a
fresh copy of its description tagged by a position where it occurs. -/
noncomputable def entOf (s : W) {m : ℕ} (hm : m + 2 ≤ a) (b : Fin (m + 2) → W) (y : W) :
    Entry (cNames φ M a) :=
  if y = s then none
  else if h : y ∈ marked φ M a then some (.inl (idx φ M a h))
  else some (.inr (descOf φ M a y, Fin.castLE hm (Classical.epsilon fun j => b j = y)))

/-- The element realizing an entry. -/
noncomputable def realize (s : W) {m : ℕ} (b : Fin (m + 2) → W) : Entry (cNames φ M a) → W
  | none => s
  | some (.inl n) => en φ M a n
  | some (.inr p) => if h : (p.2 : ℕ) < m + 2 then b ⟨p.2, h⟩ else s

/-- The actual facts about tuples of entries. -/
noncomputable def actF (s : W) {m : ℕ} (b : Fin (m + 2) → W) : Facts (cNames φ M a) :=
  fun R h' => decide (realize φ M a s b ∘ h' ∈ M.rel R)

variable {φ M a}

theorem realize_entOf (s : W) {m : ℕ} (hm : m + 2 ≤ a) (b : Fin (m + 2) → W) (i : Fin (m + 2)) :
    realize φ M a s b (entOf φ M a s hm b (b i)) = b i := by
  unfold entOf
  split_ifs with h1 h2
  · exact h1.symm
  · exact en_idx φ M a h2
  · have hε := Classical.epsilon_spec (p := fun j => b j = b i) ⟨i, rfl⟩
    simp only [realize, Fin.coe_castLE, Fin.is_lt, dite_true, Fin.eta]
    exact hε

theorem realize_injOn (s : W) {m : ℕ} (hm : m + 2 ≤ a) (b : Fin (m + 2) → W) :
    Set.InjOn (realize φ M a s b) (Set.range fun i => entOf φ M a s hm b (b i)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ h
  simp only [realize_entOf] at h
  simp only [h]

theorem tyE_entOf (s : W) {m : ℕ} (hm : m + 2 ≤ a) (b : Fin (m + 2) → W) (y : W) :
    tyE (cNames φ M a) (Small.tp M φ s) (entOf φ M a s hm b y) = Small.tp M φ y := by
  unfold entOf
  split_ifs with h1 h2
  · rw [h1]
    rfl
  · show Small.tp M φ (en φ M a (idx φ M a h2)) = _
    rw [en_idx]
  · rfl

theorem entOf_none {s : W} {m : ℕ} {hm : m + 2 ≤ a} {b : Fin (m + 2) → W} {y : W} (h : y = s) :
    entOf φ M a s hm b y = none := by
  unfold entOf
  rw [ite_eq_left h]

theorem entOf_inl {s : W} {m : ℕ} {hm : m + 2 ≤ a} {b : Fin (m + 2) → W} {y : W}
    {n : Fin (cNames φ M a).c} (h : entOf φ M a s hm b y = some (.inl n)) :
    y ≠ s ∧ en φ M a n = y := by
  unfold entOf at h
  split_ifs at h with h1 h2
  · have h' := Sum.inl.inj (Option.some.inj h)
    subst h'
    exact ⟨h1, en_idx φ M a h2⟩
  · cases h

theorem entOf_inr {s : W} {m : ℕ} {hm : m + 2 ≤ a} {b : Fin (m + 2) → W} {y : W}
    {p : Desc φ (cNames φ M a).c × Fin a} (h : entOf φ M a s hm b y = some (.inr p)) :
    y ∉ marked φ M a ∧ p.1 = descOf φ M a y := by
  unfold entOf at h
  split_ifs at h with h1 h2
  · cases h
  · have h' := Sum.inr.inj (Option.some.inj h)
    subst h'
    exact ⟨h2, rfl⟩

/-- Term evaluation on the entry tuple, with facts agreeing with the actual ones. -/
theorem fsem_realize (s : W) {m : ℕ} (hm : m + 2 ≤ a) (b : Fin (m + 2) → W) (T : Term σ m)
    {fact : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Entry (cNames φ M a)) → Prop}
    (hfact : ∀ R (h' : Fin (σ.nargs R + 2) → Entry (cNames φ M a)),
      Set.range h' = Set.range (fun i => entOf φ M a s hm b (b i)) →
      (realize φ M a s b ∘ h' ∈ M.rel R ↔ fact R h')) :
    fsem fact T (fun i => entOf φ M a s hm b (b i)) ↔ b ∈ T.sem M := by
  rw [sem_iff_fsem, ← fsem_comp (fact' := fun R h => h ∈ M.rel R) (realize φ M a s b) T _
    (realize_injOn s hm b) hfact]
  have : realize φ M a s b ∘ (fun i => entOf φ M a s hm b (b i)) = b :=
    funext fun i => realize_entOf s hm b i
  rw [this]

theorem admOn_realize (s : W) {m : ℕ} (hm : m + 2 ≤ a) (b : Fin (m + 2) → W) :
    AdmOn φ (Set.range fun i => entOf φ M a s hm b (b i)) (tyE (cNames φ M a) (Small.tp M φ s))
      (ffact (actF φ M a s b)) := by
  refine AdmOn.comp (ty' := Small.tp M φ) (fact' := fun R h => h ∈ M.rel R)
    (realize φ M a s b) (realize_injOn s hm b) ?_ ?_ (admOn_actual M _)
  · rintro _ ⟨i, rfl⟩
    simp only [realize_entOf, tyE_entOf]
  · intro R h' _
    simp [ffact, actF]

theorem fsem_actF (s : W) {m : ℕ} (hm : m + 2 ≤ a) (b : Fin (m + 2) → W) (T : Term σ m) :
    fsem (ffact (actF φ M a s b)) T (fun i => entOf φ M a s hm b (b i)) ↔ b ∈ T.sem M :=
  fsem_realize s hm b T fun R h' _ => by simp [ffact, actF]

/-- Entries of a tuple with range equal to that of the entry tuple come from the entry tuple. -/
theorem mem_range_of {s : W} {m : ℕ} {hm : m + 2 ≤ a} {b : Fin (m + 2) → W} {n' : ℕ}
    {h' : Fin n' → Entry (cNames φ M a)}
    (hr : Set.range h' = Set.range (fun i => entOf φ M a s hm b (b i))) (i : Fin n') :
    ∃ j, entOf φ M a s hm b (b j) = h' i := by
  have : h' i ∈ Set.range (fun i => entOf φ M a s hm b (b i)) := hr ▸ ⟨i, rfl⟩
  exact this

/-- Witnesses for the true diamonds of the names. -/
theorem witN_complete (ha : ∀ k : Fin (nD φ), ((dias φ).get k).1 + 2 ≤ a)
    (n : Fin (cNames φ M a).c) (k : Fin (nD φ))
    (hk : holds φ ((cNames φ M a).nt n) (diaOf φ k)) :
    WitN (cNames φ M a) ↑(avail φ M a) n k := by
  set s := en φ M a n with hs
  have hsat : (diaOf φ k).Sat M s := (holds_tp M s (diaOf_mem k)).1 hk
  obtain ⟨b, hb, h0, hargs⟩ := hsat
  set t : Fin (((dias φ).get k).1 + 2) → Entry (cNames φ M a) :=
    fun i => entOf φ M a s (ha k) b (b i) with ht
  have hreal : ∀ i, realize φ M a s b (t i) = b i := fun i => realize_entOf s (ha k) b i
  refine ⟨t, actF φ M a s b, entOf_none h0, ?_, ?_, ?_, ?_⟩
  · intro j n' hj hn
    obtain ⟨hne, hen⟩ := entOf_inl hj
    rw [hn] at hen
    exact hne hen.symm
  · intro j p hj
    obtain ⟨hm, hp⟩ := entOf_inr hj
    rw [hp]
    exact mem_avail φ M a hm
  · intro l
    have := tyE_entOf (φ := φ) (M := M) s (ha k) b (b l.succ)
    rw [show (cNames φ M a).nt n = Small.tp M φ s from rfl, this]
    exact (holds_tp M _ (Small.mem_subs_arg (diaOf_mem k) l)).2 (hargs l)
  rcases fresh_cases t with hf | ⟨p, hf⟩ | hf
  · refine Or.inl ⟨hf, (fsem_realize s (ha k) b _ fun R h' hr => ?_).2 hb⟩
    have hcomp : en φ M a ∘ nameOf (cNames φ M a) n ∘ h' = realize φ M a s b ∘ h' := by
      funext i
      obtain ⟨j, hj⟩ := mem_range_of hr i
      simp only [Function.comp]
      rw [← hj]
      rcases he : entOf φ M a s (ha k) b (b j) with _ | (n'' | p)
      · rfl
      · rfl
      · exact absurd (hf ▸ mem_freshSet (t := t) (j := j) he) (Set.notMem_empty _)
    show realize φ M a s b ∘ h' ∈ M.rel R ↔
      decide (en φ M a ∘ (nameOf (cNames φ M a) n ∘ h') ∈ M.rel R) = true
    rw [decide_eq_true_iff, hcomp]
  · have hpm : some (.inr p) ∈ freshSet t := hf ▸ Set.mem_singleton _
    obtain ⟨⟨j, hj⟩, _⟩ := hpm
    obtain ⟨_, hp1⟩ := entOf_inr hj
    have hrj : realize φ M a s b (some (.inr p)) = b j := by rw [← hj]; exact hreal j
    refine Or.inr (Or.inl ⟨p, hf, (fsem_realize s (ha k) b _ fun R h' hr => ?_).2 hb⟩)
    have hcomp : liftX φ M a (b j) ∘ liftN (cNames φ M a) n ∘ h' = realize φ M a s b ∘ h' := by
      funext i
      obtain ⟨j', hj'⟩ := mem_range_of hr i
      simp only [Function.comp]
      rw [← hj']
      rcases he : entOf φ M a s (ha k) b (b j') with _ | (n'' | p')
      · rfl
      · rfl
      · have hm : some (.inr p') ∈ freshSet t := mem_freshSet (t := t) (j := j') he
        rw [hf, Set.mem_singleton_iff] at hm
        rw [hm, hrj]
        rfl
    show realize φ M a s b ∘ h' ∈ M.rel R ↔ p.1.2 R (liftN (cNames φ M a) n ∘ h') = true
    rw [hp1]
    show realize φ M a s b ∘ h' ∈ M.rel R ↔
      decide (liftX φ M a (b j) ∘ (liftN (cNames φ M a) n ∘ h') ∈ M.rel R) = true
    rw [decide_eq_true_iff, hcomp]
  · exact Or.inr (Or.inr ⟨hf, (fsem_actF s (ha k) b _).2 hb, admOn_realize s (ha k) b⟩)

/-- Witnesses for the true diamonds of the available descriptions. -/
theorem witD_complete (ha : ∀ k : Fin (nD φ), ((dias φ).get k).1 + 2 ≤ a) {x : W}
    (k : Fin (nD φ))
    (hk : holds φ (descOf φ M a x).1 (diaOf φ k)) :
    WitD (cNames φ M a) ↑(avail φ M a) (descOf φ M a x) k := by
  have hsat : (diaOf φ k).Sat M x := (holds_tp M x (diaOf_mem k)).1 hk
  obtain ⟨b, hb, h0, hargs⟩ := hsat
  set t : Fin (((dias φ).get k).1 + 2) → Entry (cNames φ M a) :=
    fun i => entOf φ M a x (ha k) b (b i) with ht
  refine ⟨t, actF φ M a x b, entOf_none h0, ?_, ?_, ?_⟩
  · intro j p hj
    obtain ⟨hm, hp⟩ := entOf_inr hj
    rw [hp]
    exact mem_avail φ M a hm
  · intro l
    have := tyE_entOf (φ := φ) (M := M) x (ha k) b (b l.succ)
    rw [show (descOf φ M a x).1 = Small.tp M φ x from rfl, this]
    exact (holds_tp M _ (Small.mem_subs_arg (diaOf_mem k) l)).2 (hargs l)
  by_cases hf : freshSet t = ∅
  · refine Or.inl ⟨hf, (fsem_realize x (ha k) b _ fun R h' hr => ?_).2 hb⟩
    have hcomp : liftX φ M a x ∘ liftD (cNames φ M a) ∘ h' = realize φ M a x b ∘ h' := by
      funext i
      obtain ⟨j, hj⟩ := mem_range_of hr i
      simp only [Function.comp]
      rw [← hj]
      rcases he : entOf φ M a x (ha k) b (b j) with _ | (n'' | p)
      · rfl
      · rfl
      · exact absurd (hf ▸ mem_freshSet (t := t) (j := j) he) (Set.notMem_empty _)
    show realize φ M a x b ∘ h' ∈ M.rel R ↔
      decide (liftX φ M a x ∘ (liftD (cNames φ M a) ∘ h') ∈ M.rel R) = true
    rw [decide_eq_true_iff, hcomp]
  · exact Or.inr ⟨Set.nonempty_iff_ne_empty.2 hf, (fsem_actF x (ha k) b _).2 hb,
      admOn_realize x (ha k) b⟩

/-- **Completeness.** The certificate read off a model passes. -/
theorem passes_complete (ha : ∀ k : Fin (nD φ), ((dias φ).get k).1 + 2 ≤ a) {w : W}
    (hw : φ.Sat M w) : Passes (cNames φ M a) := by
  refine ⟨avail φ M a, avail_subset φ M a, ?_, fun n k hk => witN_complete ha n k hk, ?_⟩
  · intro D hD k hk
    obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.1 hD).2
    exact witD_complete ha k hk
  · by_cases hm : w ∈ marked φ M a
    · refine Or.inl ⟨idx φ M a hm, ?_⟩
      show holds φ (Small.tp M φ (en φ M a (idx φ M a hm))) φ
      rw [en_idx]
      exact (holds_tp M w (self_mem_subs φ)).2 hw
    · exact Or.inr ⟨descOf φ M a w, mem_avail φ M a hm, (holds_tp M w (self_mem_subs φ)).2 hw⟩

end Complete

variable {φ : Fml σ} {a : ℕ}

/-- **Completeness of the certificates.** A satisfiable formula whose diamonds have arity at
most `a` has a certificate with at most `(a - 1) P` names that passes. -/
theorem complete (ha : ∀ k : Fin (nD φ), ((dias φ).get k).1 + 2 ≤ a) (h : Satisfiable.{u} φ) :
    ∃ N : Names φ a, N.c ≤ (a - 1) * famSize φ a ∧ Valid1 φ a N ∧ Passes N := by
  obtain ⟨W, _, M, w, hw⟩ := h
  exact ⟨cNames φ M a, card_marked φ M a, valid1_cNames φ M a, passes_complete ha hw⟩

end EqUp

end PBML

end OpenProblems
