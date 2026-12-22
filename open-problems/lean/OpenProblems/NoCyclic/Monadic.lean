import OpenProblems.NoCyclic.Chains
import OpenProblems.GRA.Iso
import Mathlib.Data.Set.Card

/-!
# 002: chains starting at `e`

002 (`GRA-Without-Cyclic-Permutation`), Section "The upper bound", paragraph "The chains starting at
`e`". A chain starting at `e` is a monadic definition with equality: its named tests are unary or
nullary. Two facts about such chains are used in Lemma `rot:lem:eq`.

* **Pullback** (`chain_pullback`). Let `f : X → Y` be surjective, read `e` on `X` as the kernel of
  `f` (`f x = f x'`), and let the named unary tests on `X` be pulled back from `Y`. Then the chain
  on `X` is the pullback of the chain on `Y` with `e` read as equality: equality on `Y` pulls back
  to the kernel, and pullback along a surjection commutes with projection.

* **Ehrenfeucht–Fraïssé** (`chain_ef`). Give the elements of `X` and `Y` *types* `tX`, `tY`, such
  that the named unary tests depend only on the type. If for every type the numbers of its elements
  in `X` and in `Y` agree after truncation at `q`, and the chain has fewer than `q` projections,
  then the chain, with `e` read as equality, gives the same truth values at elements of the same
  type, and the same nullary value. The proof is the back-and-forth argument of the `q`-round game:
  a fresh element is matched by a fresh element of the same type (`Eqv.forth`). Counts may be
  infinite (`Set.encard`).
-/

namespace OpenProblems

open Dissertation GRA

namespace NoCyclic

variable {X Y : Type} {τ : Vocab}

theorem exists_snoc_eq_iff {α : Type} {l : List α} {x : α} {P : List α → α → Prop} :
    (∃ l' a, l ++ [x] = l' ++ [a] ∧ P l' a) ↔ P l x := by
  constructor
  · rintro ⟨l', a, he, h⟩
    obtain ⟨rfl, h2⟩ := List.append_inj' he rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    exact h
  · intro h
    exact ⟨l, x, rfl, h⟩

theorem not_exists_nil_eq_snoc {α : Type} {P : List α → α → Prop} :
    ¬ ∃ l' a, ([] : List α) = l' ++ [a] ∧ P l' a := by
  rintro ⟨l', a, he, -⟩
  simp at he

/-! ### Pullback along a surjection -/

section Pullback

variable (f : X → Y) (νX : ℕ → List X → Prop) (νY : ℕ → List Y → Prop)

/-- The named relations referred to by `σ` are pulled back along `f`. -/
def NamesAlong (σ : List Step) : Prop :=
  ∀ st ∈ σ, ∀ u ∈ st.names, (∀ x, νX u [x] ↔ νY u [f x]) ∧ (νX u [] ↔ νY u [])

theorem Step.rel_map (hf : Function.Surjective f) (st : Step)
    (hst : ∀ u ∈ st.names, (∀ x, νX u [x] ↔ νY u [f x]) ∧ (νX u [] ↔ νY u []))
    (k : ℕ) {HX : List X → Prop} {HY : List Y → Prop} (hH : ∀ l, HX l ↔ HY (l.map f)) :
    ∀ l, st.rel νX k HX l ↔ st.rel νY k HY (l.map f) := by
  intro l
  cases st with
  | s =>
    simp only [Step.rel]
    split_ifs
    · rw [exists_pair_iff, exists_pair_iff, List.length_map, ← map_sw, hH]
    · exact hH l
  | I =>
    simp only [Step.rel]
    split_ifs
    · rw [exists_snoc_dup_iff, exists_snoc_dup_iff]
      rcases eq_nil_or_snoc l with rfl | ⟨l', x, rfl⟩
      · simp
      · rw [List.map_append, List.map_singleton, exists_getLast?_snoc, exists_getLast?_snoc, hH]
        simp
    · exact hH l
  | neg => simp only [Step.rel, List.length_map, hH]
  | ex =>
    simp only [Step.rel]
    split_ifs
    · constructor
      · rintro ⟨a, ha⟩
        exact ⟨f a, by simpa using (hH _).mp ha⟩
      · rintro ⟨b, hb⟩
        obtain ⟨a, rfl⟩ := hf b
        exact ⟨a, (hH _).mpr (by simpa using hb)⟩
    · exact hH l
  | conj P =>
    simp only [Step.rel, hH, (hst P (by simp [Step.names])).2]
  | ap U₀ U₁ =>
    have h0 := hst U₀ (by simp [Step.names])
    have h1 := hst U₁ (by simp [Step.names])
    simp only [Step.rel]
    rcases eq_nil_or_snoc l with rfl | ⟨l', x, rfl⟩
    · simp only [List.map_nil]
      exact ⟨fun h => absurd h not_exists_nil_eq_snoc, fun h => absurd h not_exists_nil_eq_snoc⟩
    · rw [List.map_append, List.map_singleton,
        exists_snoc_eq_iff (P := fun l'' a => l''.length = k ∧
          (HX l'' ∧ νX U₁ [a] ∨ ¬ HX l'' ∧ νX U₀ [a])),
        exists_snoc_eq_iff (P := fun l'' a => l''.length = k ∧
          (HY l'' ∧ νY U₁ [a] ∨ ¬ HY l'' ∧ νY U₀ [a]))]
      simp only [List.length_map, hH, h0.1, h1.1]

theorem run_map (hf : Function.Surjective f) :
    ∀ (σ : List Step), NamesAlong f νX νY σ →
      ∀ (k : ℕ) {HX : List X → Prop} {HY : List Y → Prop}, (∀ l, HX l ↔ HY (l.map f)) →
        ∀ l, run νX σ k HX l ↔ run νY σ k HY (l.map f)
  | [], _, _, _, _, hH => hH
  | st :: σ, hσ, k, _, _, hH =>
      run_map hf σ (fun st' h => hσ st' (by simp [h])) (st.ar k)
        (Step.rel_map f νX νY hf st (hσ st (by simp)) k hH)

/-- **Pullback.** A chain starting at `e`, with `e` read as the kernel of a surjection `f` and its
named tests pulled back along `f`, is the pullback of the chain on the image with `e` read as
equality. -/
theorem chain_pullback (hf : Function.Surjective f) (IX : τ.Interp X) (IY : τ.Interp Y)
    (EX : X → X → Prop) (hE : ∀ x x', EX x x' ↔ f x = f x') (c : Chain τ)
    (hc : c.start = .diag) (hn : NamesAlong f νX νY c.steps) :
    ∀ l, c.rel IX EX νX l ↔ c.rel IY Eq νY (l.map f) := by
  unfold Chain.rel
  rw [hc]
  apply run_map f νX νY hf c.steps hn
  intro l
  simp only [Start.rel]
  constructor
  · rintro ⟨a, b, rfl, h⟩
    exact ⟨f a, f b, rfl, (hE a b).mp h⟩
  · rintro ⟨a', b', he, rfl⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp at he
    · simp at he
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
      exact ⟨a, b, rfl, (hE a b).mpr (he.1.trans he.2.symm)⟩
    · simp at he

end Pullback

/-! ### The Ehrenfeucht–Fraïssé argument -/

section EF

variable {T : Type} (tX : X → T) (tY : Y → T)

/-- A partial isomorphism, as the list of pairs of corresponding coordinates: corresponding
coordinates have the same type, and equalities between coordinates correspond. -/
def PIso (zs : List (X × Y)) : Prop :=
  ∀ p ∈ zs, ∀ p' ∈ zs, tX p.1 = tY p.2 ∧ (p.1 = p'.1 ↔ p.2 = p'.2)

/-- For each type, the numbers of its elements outside the two tuples agree up to `r`. -/
def CountAgree (r : ℕ) (zs : List (X × Y)) : Prop :=
  ∀ t, ∀ j ≤ r, ((j : ℕ∞) ≤ {x | tX x = t ∧ x ∉ zs.map Prod.fst}.encard ↔
    (j : ℕ∞) ≤ {y | tY y = t ∧ y ∉ zs.map Prod.snd}.encard)

/-- The position of the `r`-round game. -/
def Eqv (r : ℕ) (zs : List (X × Y)) : Prop := PIso tX tY zs ∧ CountAgree tX tY r zs

variable {tX tY}

theorem Eqv.mono {r r' : ℕ} {zs : List (X × Y)} (h : Eqv tX tY r zs) (hr : r' ≤ r) :
    Eqv tX tY r' zs :=
  ⟨h.1, fun t j hj => h.2 t j (le_trans hj hr)⟩

theorem mem_map_fst_iff {zs zs' : List (X × Y)} (h : ∀ p, p ∈ zs' ↔ p ∈ zs) (x : X) :
    x ∈ zs'.map Prod.fst ↔ x ∈ zs.map Prod.fst := by
  simp only [List.mem_map]
  exact ⟨fun ⟨p, hp, e⟩ => ⟨p, (h p).mp hp, e⟩, fun ⟨p, hp, e⟩ => ⟨p, (h p).mpr hp, e⟩⟩

theorem mem_map_snd_iff {zs zs' : List (X × Y)} (h : ∀ p, p ∈ zs' ↔ p ∈ zs) (y : Y) :
    y ∈ zs'.map Prod.snd ↔ y ∈ zs.map Prod.snd := by
  simp only [List.mem_map]
  exact ⟨fun ⟨p, hp, e⟩ => ⟨p, (h p).mp hp, e⟩, fun ⟨p, hp, e⟩ => ⟨p, (h p).mpr hp, e⟩⟩

/-- The position depends only on the set of pairs. -/
theorem Eqv.of_mem_iff {r : ℕ} {zs zs' : List (X × Y)} (h : Eqv tX tY r zs)
    (hm : ∀ p, p ∈ zs' ↔ p ∈ zs) : Eqv tX tY r zs' := by
  refine ⟨fun p hp p' hp' => h.1 p ((hm p).mp hp) p' ((hm p').mp hp'), fun t j hj => ?_⟩
  have e1 : {x | tX x = t ∧ x ∉ zs'.map Prod.fst} = {x | tX x = t ∧ x ∉ zs.map Prod.fst} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_map_fst_iff hm]
  have e2 : {y | tY y = t ∧ y ∉ zs'.map Prod.snd} = {y | tY y = t ∧ y ∉ zs.map Prod.snd} := by
    ext y; simp only [Set.mem_ofPred_eq, mem_map_snd_iff hm]
  rw [e1, e2]
  exact h.2 t j hj

theorem enat_le_add_one_iff {j : ℕ} {e e' : ℕ∞} {r : ℕ} (hj : j ≤ r)
    (h : ∀ j' ≤ r, ((j' : ℕ∞) ≤ e ↔ (j' : ℕ∞) ≤ e')) :
    ((j : ℕ∞) ≤ e + 1 ↔ (j : ℕ∞) ≤ e' + 1) := by
  rcases j with _ | j
  · simp
  · have hj' : j ≤ r := by omega
    have e1 : ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by push_cast; rfl
    rw [e1, ENat.add_le_add_iff_right ENat.one_ne_top, ENat.add_le_add_iff_right ENat.one_ne_top]
    exact h j hj'

theorem enat_sub_iff {j : ℕ} {e e' f f' : ℕ∞} (he : f + 1 = e) (he' : f' + 1 = e')
    (h : ((j + 1 : ℕ) : ℕ∞) ≤ e ↔ ((j + 1 : ℕ) : ℕ∞) ≤ e') :
    ((j : ℕ∞) ≤ f ↔ (j : ℕ∞) ≤ f') := by
  have e1 : ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by push_cast; rfl
  rw [e1, ← he, ← he', ENat.add_le_add_iff_right ENat.one_ne_top,
    ENat.add_le_add_iff_right ENat.one_ne_top] at h
  exact h

theorem PIso.mem_snd_of_mem_fst {zs : List (X × Y)} {p : X × Y} (h : PIso tX tY (zs ++ [p]))
    (ha : p.1 ∈ zs.map Prod.fst) : p.2 ∈ zs.map Prod.snd := by
  obtain ⟨p', hp', e⟩ := List.mem_map.mp ha
  have := (h p' (by simp [hp']) p (by simp)).2.mp e
  exact List.mem_map.mpr ⟨p', hp', this⟩

theorem PIso.mem_fst_of_mem_snd {zs : List (X × Y)} {p : X × Y} (h : PIso tX tY (zs ++ [p]))
    (hb : p.2 ∈ zs.map Prod.snd) : p.1 ∈ zs.map Prod.fst := by
  obtain ⟨p', hp', e⟩ := List.mem_map.mp hb
  have := (h p' (by simp [hp']) p (by simp)).2.mpr e
  exact List.mem_map.mpr ⟨p', hp', this⟩

/-- Forgetting the last pair. -/
theorem Eqv.init {r : ℕ} {zs : List (X × Y)} {p : X × Y} (h : Eqv tX tY r (zs ++ [p])) :
    Eqv tX tY r zs := by
  refine ⟨fun q hq q' hq' => h.1 q (by simp [hq]) q' (by simp [hq']), fun t j hj => ?_⟩
  have hs : ∀ (x : X), x ∉ (zs ++ [p]).map Prod.fst ↔ x ∉ zs.map Prod.fst ∧ x ≠ p.1 := by
    intro x; simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
    tauto
  have hs' : ∀ (y : Y), y ∉ (zs ++ [p]).map Prod.snd ↔ y ∉ zs.map Prod.snd ∧ y ≠ p.2 := by
    intro y; simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
    tauto
  by_cases ha : p.1 ∈ zs.map Prod.fst
  · have hb := h.1.mem_snd_of_mem_fst ha
    have e1 : {x | tX x = t ∧ x ∉ zs.map Prod.fst} =
        {x | tX x = t ∧ x ∉ (zs ++ [p]).map Prod.fst} := by
      ext x; simp only [Set.mem_ofPred_eq, hs]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun e => h2 (e ▸ ha)⟩
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    have e2 : {y | tY y = t ∧ y ∉ zs.map Prod.snd} =
        {y | tY y = t ∧ y ∉ (zs ++ [p]).map Prod.snd} := by
      ext y; simp only [Set.mem_ofPred_eq, hs']
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun e => h2 (e ▸ hb)⟩
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    rw [e1, e2]
    exact h.2 t j hj
  · have hb : p.2 ∉ zs.map Prod.snd := fun hb => ha (h.1.mem_fst_of_mem_snd hb)
    have hab : tX p.1 = tY p.2 := (h.1 p (by simp) p (by simp)).1
    by_cases ht : tX p.1 = t
    · have e1 : {x | tX x = t ∧ x ∉ zs.map Prod.fst} =
          insert p.1 {x | tX x = t ∧ x ∉ (zs ++ [p]).map Prod.fst} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, hs]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hx : x = p.1
          · exact Or.inl hx
          · exact Or.inr ⟨h1, h2, hx⟩
        · rintro (rfl | ⟨h1, h2, -⟩)
          · exact ⟨ht, ha⟩
          · exact ⟨h1, h2⟩
      have e2 : {y | tY y = t ∧ y ∉ zs.map Prod.snd} =
          insert p.2 {y | tY y = t ∧ y ∉ (zs ++ [p]).map Prod.snd} := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, hs']
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hy : y = p.2
          · exact Or.inl hy
          · exact Or.inr ⟨h1, h2, hy⟩
        · rintro (rfl | ⟨h1, h2, -⟩)
          · exact ⟨hab ▸ ht, hb⟩
          · exact ⟨h1, h2⟩
      rw [e1, e2, Set.encard_insert_of_notMem (by simp),
        Set.encard_insert_of_notMem (by simp)]
      exact enat_le_add_one_iff hj (fun j' hj' => h.2 t j' hj')
    · have e1 : {x | tX x = t ∧ x ∉ zs.map Prod.fst} =
          {x | tX x = t ∧ x ∉ (zs ++ [p]).map Prod.fst} := by
        ext x; simp only [Set.mem_ofPred_eq, hs]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun e => ht (e ▸ h1)⟩
        · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
      have e2 : {y | tY y = t ∧ y ∉ zs.map Prod.snd} =
          {y | tY y = t ∧ y ∉ (zs ++ [p]).map Prod.snd} := by
        ext y; simp only [Set.mem_ofPred_eq, hs']
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun e => ht (hab.trans (e ▸ h1))⟩
        · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
      rw [e1, e2]
      exact h.2 t j hj

/-- **The forth step.** A new element of `X` is matched by an element of `Y`. -/
theorem Eqv.forth {r : ℕ} {zs : List (X × Y)} (h : Eqv tX tY (r + 1) zs) (a : X) :
    ∃ b, Eqv tX tY r (zs ++ [(a, b)]) := by
  by_cases ha : a ∈ zs.map Prod.fst
  · obtain ⟨p', hp', e⟩ := List.mem_map.mp ha
    refine ⟨p'.2, (h.mono (Nat.le_succ r)).of_mem_iff (fun p => ?_)⟩
    have : (a, p'.2) = p' := by rw [← e]
    rw [this]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h1 | rfl)
      · exact h1
      · exact hp'
    · intro h1; exact Or.inl h1
  · set t := tX a with ht
    have hne : (1 : ℕ∞) ≤ {x | tX x = t ∧ x ∉ zs.map Prod.fst}.encard :=
      Set.one_le_encard_iff_nonempty.mpr ⟨a, rfl, ha⟩
    have hne' := (h.2 t 1 (by omega)).mp (by exact_mod_cast hne)
    obtain ⟨b, hbt, hb⟩ := Set.one_le_encard_iff_nonempty.mp (by exact_mod_cast hne')
    refine ⟨b, ⟨?_, ?_⟩⟩
    · intro p hp p' hp'
      simp only [List.mem_append, List.mem_singleton] at hp hp'
      rcases hp with hp | rfl <;> rcases hp' with hp' | rfl
      · exact h.1 p hp p' hp'
      · refine ⟨(h.1 p hp p hp).1, ?_⟩
        constructor
        · intro e; exact absurd (List.mem_map.mpr ⟨p, hp, e⟩) ha
        · intro e; exact absurd (List.mem_map.mpr ⟨p, hp, e⟩) hb
      · refine ⟨hbt.symm, ?_⟩
        constructor
        · intro e; exact absurd (List.mem_map.mpr ⟨p', hp', e.symm⟩) ha
        · intro e; exact absurd (List.mem_map.mpr ⟨p', hp', e.symm⟩) hb
      · exact ⟨hbt.symm, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · intro t' j hj
      have hs : ∀ (x : X), x ∉ (zs ++ [(a, b)]).map Prod.fst ↔ x ∉ zs.map Prod.fst ∧ x ≠ a := by
        intro x; simp only [List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton]; tauto
      have hs' : ∀ (y : Y), y ∉ (zs ++ [(a, b)]).map Prod.snd ↔ y ∉ zs.map Prod.snd ∧ y ≠ b := by
        intro y; simp only [List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton]; tauto
      by_cases htt : t' = t
      · subst htt
        have e1 : {x | tX x = tX a ∧ x ∉ (zs ++ [(a, b)]).map Prod.fst} =
            {x | tX x = tX a ∧ x ∉ zs.map Prod.fst} \ {a} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, hs]; tauto
        have e2 : {y | tY y = tX a ∧ y ∉ (zs ++ [(a, b)]).map Prod.snd} =
            {y | tY y = tX a ∧ y ∉ zs.map Prod.snd} \ {b} := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, hs']; tauto
        rw [e1, e2]
        exact enat_sub_iff (Set.encard_sdiff_singleton_add_one ⟨rfl, ha⟩)
          (Set.encard_sdiff_singleton_add_one ⟨hbt, hb⟩) (h.2 _ (j + 1) (by omega))
      · have e1 : {x | tX x = t' ∧ x ∉ (zs ++ [(a, b)]).map Prod.fst} =
            {x | tX x = t' ∧ x ∉ zs.map Prod.fst} := by
          ext x; simp only [Set.mem_ofPred_eq, hs]
          constructor
          · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun e => htt (by rw [← h1, e])⟩
        have e2 : {y | tY y = t' ∧ y ∉ (zs ++ [(a, b)]).map Prod.snd} =
            {y | tY y = t' ∧ y ∉ zs.map Prod.snd} := by
          ext y; simp only [Set.mem_ofPred_eq, hs']
          constructor
          · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun e => htt (by rw [← h1, e, hbt])⟩
        rw [e1, e2]
        exact h.2 t' j (by omega)

/-- The position seen from the other side. -/
theorem Eqv.swap {r : ℕ} {zs : List (X × Y)} (h : Eqv tX tY r zs) :
    Eqv tY tX r (zs.map Prod.swap) := by
  refine ⟨fun p hp p' hp' => ?_, fun t j hj => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hp'
    obtain ⟨h1, h2⟩ := h.1 q hq q' hq'
    exact ⟨h1.symm, h2.symm⟩
  · have e1 : (zs.map Prod.swap).map Prod.fst = zs.map Prod.snd := by simp
    have e2 : (zs.map Prod.swap).map Prod.snd = zs.map Prod.fst := by simp
    rw [e1, e2]
    exact (h.2 t j hj).symm

/-- **The back step.** A new element of `Y` is matched by an element of `X`. -/
theorem Eqv.back {r : ℕ} {zs : List (X × Y)} (h : Eqv tX tY (r + 1) zs) (b : Y) :
    ∃ a, Eqv tX tY r (zs ++ [(a, b)]) := by
  obtain ⟨a, ha⟩ := h.swap.forth b
  refine ⟨a, ?_⟩
  have := ha.swap
  simp only [List.map_append, List.map_map, List.map_singleton] at this
  have e : (Prod.swap ∘ Prod.swap : X × Y → X × Y) = id := by funext p; simp
  rw [e, List.map_id] at this
  exact this

variable (tX tY) in
/-- The game invariant for a pair of relations. -/
def Inv (r : ℕ) (HX : List X → Prop) (HY : List Y → Prop) : Prop :=
  ∀ zs, Eqv tX tY r zs → (HX (zs.map Prod.fst) ↔ HY (zs.map Prod.snd))

/-- The quantifier rank of a step. -/
def Step.rk : Step → ℕ
  | .ex => 1
  | _ => 0

/-- The number of projections in a sequence of steps. -/
def numEx : List Step → ℕ
  | [] => 0
  | st :: σ => st.rk + numEx σ

theorem numEx_le_length : ∀ σ : List Step, numEx σ ≤ σ.length
  | [] => le_rfl
  | st :: σ => by
      have := numEx_le_length σ
      cases st <;> simp [numEx, Step.rk] <;> omega

variable (tX tY)

/-- The named relations referred to by `σ` depend only on the type. -/
def NamesTyped (νX : ℕ → List X → Prop) (νY : ℕ → List Y → Prop) (σ : List Step) : Prop :=
  ∀ st ∈ σ, ∀ u ∈ st.names,
    (∀ x y, tX x = tY y → (νX u [x] ↔ νY u [y])) ∧ (νX u [] ↔ νY u [])

variable {tX tY}

theorem Step.inv (νX : ℕ → List X → Prop) (νY : ℕ → List Y → Prop) (st : Step)
    (hst : ∀ u ∈ st.names,
      (∀ x y, tX x = tY y → (νX u [x] ↔ νY u [y])) ∧ (νX u [] ↔ νY u []))
    (k r : ℕ) {HX : List X → Prop} {HY : List Y → Prop} (h : Inv tX tY r HX HY) :
    Inv tX tY (r + st.rk) (st.rel νX k HX) (st.rel νY k HY) := by
  intro zs hz
  cases st with
  | s =>
    simp only [Step.rk, Nat.add_zero] at hz
    simp only [Step.rel]
    split_ifs
    · rw [exists_pair_iff, exists_pair_iff, List.length_map, List.length_map, ← map_sw,
        ← map_sw]
      exact and_congr_right fun _ => h _ (hz.of_mem_iff (fun p => by
        constructor
        · intro hp
          by_cases h2 : 2 ≤ zs.length
          · obtain ⟨l', a, b, rfl⟩ := exists_append_pair h2
            simp only [sw_append_pair, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false] at hp ⊢
            tauto
          · rwa [sw_of_length_lt (by omega)] at hp
        · intro hp
          by_cases h2 : 2 ≤ zs.length
          · obtain ⟨l', a, b, rfl⟩ := exists_append_pair h2
            simp only [sw_append_pair, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false] at hp ⊢
            tauto
          · rwa [sw_of_length_lt (by omega)]))
    · exact h zs hz
  | I =>
    simp only [Step.rk, Nat.add_zero] at hz
    simp only [Step.rel]
    split_ifs
    · rw [exists_snoc_dup_iff, exists_snoc_dup_iff]
      rcases eq_nil_or_snoc zs with rfl | ⟨zs', p, rfl⟩
      · simp
      · simp only [List.map_append, List.map_singleton]
        rw [exists_getLast?_snoc, exists_getLast?_snoc]
        have := h (zs' ++ [p] ++ [p]) (hz.of_mem_iff (fun q => by simp))
        simpa using this
    · exact h zs hz
  | neg =>
    simp only [Step.rk, Nat.add_zero] at hz
    simp only [Step.rel, List.length_map, h zs hz]
  | ex =>
    simp only [Step.rk] at hz
    simp only [Step.rel]
    split_ifs
    · constructor
      · rintro ⟨a, ha⟩
        obtain ⟨b, hb⟩ := hz.forth a
        refine ⟨b, ?_⟩
        have := (h _ hb).mp (by simpa using ha)
        simpa using this
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha⟩ := hz.back b
        refine ⟨a, ?_⟩
        have := (h _ ha).mpr (by simpa using hb)
        simpa using this
    · exact h zs (hz.mono (Nat.le_succ r))
  | conj P =>
    simp only [Step.rk, Nat.add_zero] at hz
    simp only [Step.rel, h zs hz, (hst P (by simp [Step.names])).2]
  | ap U₀ U₁ =>
    simp only [Step.rk, Nat.add_zero] at hz
    have h0 := hst U₀ (by simp [Step.names])
    have h1 := hst U₁ (by simp [Step.names])
    simp only [Step.rel]
    rcases eq_nil_or_snoc zs with rfl | ⟨zs', p, rfl⟩
    · simp only [List.map_nil]
      exact ⟨fun h => absurd h not_exists_nil_eq_snoc, fun h => absurd h not_exists_nil_eq_snoc⟩
    · simp only [List.map_append, List.map_singleton]
      rw [exists_snoc_eq_iff (P := fun l'' a => l''.length = k ∧
          (HX l'' ∧ νX U₁ [a] ∨ ¬ HX l'' ∧ νX U₀ [a])),
        exists_snoc_eq_iff (P := fun l'' a => l''.length = k ∧
          (HY l'' ∧ νY U₁ [a] ∨ ¬ HY l'' ∧ νY U₀ [a]))]
      have hp : tX p.1 = tY p.2 := (hz.1 p (by simp) p (by simp)).1
      simp only [List.length_map, h zs' hz.init, h0.1 _ _ hp, h1.1 _ _ hp]

theorem run_inv (νX : ℕ → List X → Prop) (νY : ℕ → List Y → Prop) :
    ∀ (σ : List Step), NamesTyped tX tY νX νY σ →
      ∀ (k r : ℕ) {HX : List X → Prop} {HY : List Y → Prop}, Inv tX tY r HX HY →
        Inv tX tY (r + numEx σ) (run νX σ k HX) (run νY σ k HY)
  | [], _, _, r, _, _, h => by simp only [numEx, Nat.add_zero, run]; exact h
  | st :: σ, hσ, k, r, _, _, h => by
      have := run_inv νX νY σ (fun st' h' => hσ st' (by simp [h'])) (st.ar k) (r + st.rk)
        (Step.inv νX νY st (hσ st (by simp)) k r h)
      simp only [numEx]
      rw [← Nat.add_assoc]
      exact this

/-- The start `e`, read as equality, is invariant. -/
theorem inv_diag (IX : τ.Interp X) (IY : τ.Interp Y) :
    Inv tX tY 0 ((Start.diag : Start τ).rel IX Eq) ((Start.diag : Start τ).rel IY Eq) := by
  intro zs hz
  simp only [Start.rel]
  constructor
  · rintro ⟨a, b, he, rfl⟩
    rcases zs with _ | ⟨p, _ | ⟨p', _ | ⟨p'', zs⟩⟩⟩
    · simp at he
    · simp at he
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
      obtain ⟨rfl, h2⟩ := he
      exact ⟨p.2, p'.2, rfl, (hz.1 p (by simp) p' (by simp)).2.mp h2.symm⟩
    · simp at he
  · rintro ⟨a, b, he, rfl⟩
    rcases zs with _ | ⟨p, _ | ⟨p', _ | ⟨p'', zs⟩⟩⟩
    · simp at he
    · simp at he
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
      obtain ⟨rfl, h2⟩ := he
      exact ⟨p.1, p'.1, rfl, (hz.1 p (by simp) p' (by simp)).2.mpr h2.symm⟩
    · simp at he

/-- **The Ehrenfeucht–Fraïssé lemma for chains starting at `e`.** If the named tests depend only on
the type, the numbers of elements of each type agree up to `q`, and the chain has fewer than `q`
projections, then the chain (with `e` read as equality) has the same truth value at elements of the
same type, and the same nullary value. -/
theorem chain_ef (IX : τ.Interp X) (IY : τ.Interp Y) (νX : ℕ → List X → Prop)
    (νY : ℕ → List Y → Prop) (c : Chain τ) (hc : c.start = .diag)
    (hn : NamesTyped tX tY νX νY c.steps) {q : ℕ} (hq : numEx c.steps < q)
    (hcount : ∀ t, ∀ j ≤ q,
      ((j : ℕ∞) ≤ {x | tX x = t}.encard ↔ (j : ℕ∞) ≤ {y | tY y = t}.encard)) :
    (∀ x y, tX x = tY y → (c.rel IX Eq νX [x] ↔ c.rel IY Eq νY [y])) ∧
      (c.rel IX Eq νX [] ↔ c.rel IY Eq νY []) := by
  have hinv : Inv tX tY (0 + numEx c.steps) (c.rel IX Eq νX) (c.rel IY Eq νY) := by
    unfold Chain.rel
    rw [hc]
    exact run_inv νX νY c.steps hn _ 0 (inv_diag IX IY)
  rw [Nat.zero_add] at hinv
  refine ⟨fun x y hxy => ?_, ?_⟩
  · have hz : Eqv tX tY (numEx c.steps) [(x, y)] := by
      refine ⟨fun p hp p' hp' => ?_, fun t j hj => ?_⟩
      · simp only [List.mem_singleton] at hp hp'
        subst hp; subst hp'
        exact ⟨hxy, ⟨fun _ => rfl, fun _ => rfl⟩⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton]
        by_cases ht : tX x = t
        · have e1 : {x' | tX x' = t ∧ ¬ x' = x} = {x' | tX x' = t} \ {x} := by
            ext x'; simp
          have e2 : {y' | tY y' = t ∧ ¬ y' = y} = {y' | tY y' = t} \ {y} := by
            ext y'; simp
          rw [e1, e2]
          exact enat_sub_iff (Set.encard_sdiff_singleton_add_one ht)
            (Set.encard_sdiff_singleton_add_one (show tY y = t from hxy ▸ ht))
            (hcount t (j + 1) (by omega))
        · have e1 : {x' | tX x' = t ∧ ¬ x' = x} = {x' | tX x' = t} := by
            ext x'; simp only [Set.mem_ofPred_eq]
            exact ⟨fun h => h.1, fun h => ⟨h, fun e => ht (e ▸ h)⟩⟩
          have e2 : {y' | tY y' = t ∧ ¬ y' = y} = {y' | tY y' = t} := by
            ext y'; simp only [Set.mem_ofPred_eq]
            exact ⟨fun h => h.1, fun h => ⟨h, fun e => ht (hxy.trans (e ▸ h))⟩⟩
          rw [e1, e2]
          exact hcount t j (by omega)
    exact hinv [(x, y)] hz
  · have hz : Eqv tX tY (numEx c.steps) [] := by
      refine ⟨fun p hp => by simp at hp, fun t j hj => ?_⟩
      simp only [List.map_nil, List.not_mem_nil, not_false_eq_true, and_true]
      exact hcount t j (by omega)
    exact hinv [] hz

end EF

end NoCyclic

end OpenProblems
