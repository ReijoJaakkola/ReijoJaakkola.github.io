import CQC.Theorem1

/-!
# The shape of the two queries

Theorem 1 claims that the reduction produces two Boolean conjunctive queries without constants,
comparisons or repeated identical atoms, and that both are α-acyclic. Constants and comparisons
are not part of the syntax `CQ`. Here we prove:

* `reduce_nodup`: no atom is repeated in either query;
* `reduce_acyclic`: both queries are α-acyclic, i.e. some ordering of their atoms has the
  running intersection property (every atom meets the union of the earlier atoms inside one
  earlier atom); this is the standard characterisation of α-acyclic hypergraphs by join trees
  (Beeri, Fagin, Maier and Yannakakis). The construction order itself works: each copy of `A` is
  centred at its atom `R`, the copies of `Q₂` are chained along the path, and the remaining atoms
  have fresh variables.
-/

open Finset

namespace CQC

/-! ### The running intersection property -/

/-- The running intersection property, read from the last atom backwards: the head atom meets
the union of the remaining (earlier) atoms inside a single one of them. -/
def RIPrev {R V : Type} : List (R × List V) → Prop
  | [] => True
  | a :: Q => RIPrev Q ∧ (Q = [] ∨ ∃ b ∈ Q, ∀ v ∈ a.2, (∃ c ∈ Q, v ∈ c.2) → v ∈ b.2)

/-- **α-acyclicity**: some ordering of the atoms has the running intersection property. -/
def AlphaAcyclic {R V : Type} (Q : CQ R V) : Prop :=
  ∃ Q' : CQ R V, Q'.Perm Q ∧ RIPrev Q'.reverse

namespace RIP

variable {R V : Type}

/-- Appending a block: a centre `r` meeting the earlier atoms inside one of them, followed by atoms
whose variables are variables of `r`. -/
theorem block {L : List (R × List V)} {r : R × List V} {P : List (R × List V)}
    (hL : RIPrev L.reverse)
    (hr : L = [] ∨ ∃ b ∈ L, ∀ v ∈ r.2, (∃ c ∈ L, v ∈ c.2) → v ∈ b.2)
    (hP : ∀ a ∈ P, ∀ v ∈ a.2, v ∈ r.2) :
    RIPrev (L ++ r :: P).reverse := by
  have base : RIPrev (r :: L.reverse) := by
    refine ⟨hL, ?_⟩
    rcases hr with h | ⟨b, hb, h⟩
    · left; simp [h]
    · right
      refine ⟨b, List.mem_reverse.mpr hb, fun v hv hc => ?_⟩
      obtain ⟨c, hc, hvc⟩ := hc
      exact h v hv ⟨c, List.mem_reverse.mp hc, hvc⟩
  have key : ∀ P' : List (R × List V), (∀ a ∈ P', ∀ v ∈ a.2, v ∈ r.2) →
      RIPrev (P' ++ r :: L.reverse) := by
    intro P' hP'
    induction P' with
    | nil => exact base
    | cons a P'' ih =>
      refine ⟨ih (fun a' ha' => hP' a' (List.mem_cons_of_mem _ ha')), Or.inr ⟨r, by simp,
        fun v hv _ => hP' a List.mem_cons_self v hv⟩⟩
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  exact key P.reverse (fun a ha => hP a (List.mem_reverse.mp ha))

/-- Appending a list of blocks. -/
theorem flatMap {β : Type} (blk : β → R × List V) (ps : β → List (R × List V)) :
    ∀ (l : List β) (L : List (R × List V)), RIPrev L.reverse →
    (∀ c ∈ l, ∀ a ∈ ps c, ∀ v ∈ a.2, v ∈ (blk c).2) →
    (∀ pre c post, l = pre ++ c :: post →
      (L ++ pre.flatMap (fun c => blk c :: ps c)) = [] ∨
      ∃ b ∈ L ++ pre.flatMap (fun c => blk c :: ps c), ∀ v ∈ (blk c).2,
        (∃ d ∈ L ++ pre.flatMap (fun c => blk c :: ps c), v ∈ d.2) → v ∈ b.2) →
    RIPrev (L ++ l.flatMap (fun c => blk c :: ps c)).reverse
  | [], L, hL, _, _ => by simpa using hL
  | c :: l, L, hL, hP, hr => by
    have h1 : RIPrev (L ++ blk c :: ps c).reverse := by
      apply block hL _ (hP c List.mem_cons_self)
      have := hr [] c l rfl
      simpa using this
    have h2 := flatMap blk ps l (L ++ blk c :: ps c) h1
      (fun c' hc' => hP c' (List.mem_cons_of_mem _ hc'))
      (fun pre c' post he => by
        have := hr (c :: pre) c' post (by rw [he]; rfl)
        rw [List.flatMap_cons, ← List.append_assoc] at this
        exact this)
    rw [List.flatMap_cons, ← List.append_assoc]
    exact h2

/-- Injective renaming of variables preserves the running intersection property. -/
theorem rename {V' : Type} (e : V → V') (he : Function.Injective e) :
    ∀ L : List (R × List V), RIPrev L → RIPrev (L.map fun a => (a.1, a.2.map e))
  | [], _ => trivial
  | a :: Q, ⟨h1, h2⟩ => by
    refine ⟨rename e he Q h1, ?_⟩
    rcases h2 with h | ⟨b, hb, h⟩
    · left; simp [h]
    · right
      refine ⟨(b.1, b.2.map e), List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
      intro v hv hc
      obtain ⟨c, hc, hvc⟩ := hc
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      obtain ⟨u', hu', he'⟩ := List.mem_map.mp hvc
      have hu'u : u' = u := he he'
      subst hu'u
      exact List.mem_map.mpr ⟨u', h u' hu ⟨c', hc', hu'⟩, rfl⟩

theorem alphaAcyclic_rename {V' : Type} {Q : CQ R V} (e : V → V') (he : Function.Injective e)
    (h : RIPrev Q.reverse) : AlphaAcyclic (Q.rename e) := by
  refine ⟨Q.rename e, List.Perm.refl _, ?_⟩
  unfold CQ.rename
  rw [← List.map_reverse]
  exact rename e he _ h

theorem nodup_rename {V' : Type} {Q : CQ R V} (e : V → V') (he : Function.Injective e)
    (h : Q.Nodup) : (Q.rename e).Nodup := by
  apply List.Nodup.map _ h
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext hab.1 (List.map_injective_iff.mpr he hab.2)

end RIP

/-! ### The queries of Proposition 5 -/

namespace Prop5

variable {n : ℕ} (S T : List (Finset (Fin n)))

theorem block_vars {W : Type} (x : Fin n → W) :
    ∀ a ∈ block S x, ∀ v ∈ a.2, ∃ k, x k = v := by
  intro a ha v hv
  simp only [block, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at ha
  rcases ha with rfl | ⟨ℓ, rfl⟩
  · obtain ⟨k, -, hk⟩ := List.mem_map.mp hv
    exact ⟨k, hk⟩
  · obtain ⟨k, -, hk⟩ := List.mem_map.mp hv
    exact ⟨k, hk⟩

theorem block_star {W : Type} (x : Fin n → W) (star : Fin n) (hS : ∀ A ∈ S, star ∈ A) :
    ∀ a ∈ block S x, x star ∈ a.2 := by
  intro a ha
  simp only [block, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at ha
  rcases ha with rfl | ⟨ℓ, rfl⟩
  · exact List.mem_map.mpr ⟨star, List.mem_finRange _, rfl⟩
  · refine List.mem_map.mpr ⟨star, ?_, rfl⟩
    rw [Finset.mem_sort]
    exact hS _ (List.get_mem _ _)

theorem block_sub {W : Type} (x : Fin n → W) :
    ∀ a ∈ (List.finRange S.length).map (fun ℓ => (ℓ.1 + 1, proj (S.get ℓ) x)),
      ∀ v ∈ a.2, v ∈ ((0 : ℕ), (List.finRange n).map x).2 := by
  intro a ha v hv
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩

theorem nodup_block {W : Type} (x : Fin n → W) : (block S x).Nodup := by
  unfold block
  rw [List.nodup_cons]
  constructor
  · intro h
    obtain ⟨ℓ, -, he⟩ := List.mem_map.mp h
    simp at he
  · apply List.Nodup.map _ (List.nodup_finRange _)
    intro ℓ ℓ' h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)

theorem pv_star (star : Fin n) (hT : ∀ A ∈ T, star ∉ A) (j : ℕ) : pv T j star = j := by
  cases j with
  | zero => rfl
  | succ j =>
    have : star ∉ T.getD j ∅ := by
      rw [List.getD_eq_getElem?_getD]
      cases h : T[j]? with
      | none => simp
      | some A => simpa using hT A (List.mem_of_getElem? h)
    rw [pv, ite_eq_right this]

/-- **`Q₁` has no repeated atom.** -/
theorem nodup_Q1 (star : Fin n) (hS : ∀ A ∈ S, star ∈ A) : (Q1 S T).Nodup := by
  unfold Q1
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => nodup_block S _, ?_⟩
  apply (List.nodup_finRange _).imp
  intro c c' hcc' a ha ha'
  have h1 := block_star S (fun k => (c, k)) star hS a ha
  obtain ⟨k, hk⟩ := block_vars S (fun k => (c', k)) a ha' _ h1
  exact hcc' (congrArg Prod.fst hk).symm

theorem pvar_star (star : Fin n) (hT : ∀ A ∈ T, star ∉ A) (j : Fin (T.length + 1)) :
    pvar T j star = (j, star) := by
  simp only [pvar]
  congr 1
  exact Fin.ext (pv_star T star hT j)

/-- **`Q₂` has no repeated atom.** -/
theorem nodup_Q2 (star : Fin n) (hS : ∀ A ∈ S, star ∈ A) (hT : ∀ A ∈ T, star ∉ A) :
    (Q2 S T).Nodup := by
  have hpath : (pathQ S T).Nodup := by
    unfold pathQ
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => nodup_block S _, ?_⟩
    apply (List.nodup_finRange _).imp
    intro j j' hjj' a ha ha'
    have h1 := block_star S (pvar T j) star hS a ha
    obtain ⟨k, hk⟩ := block_vars S (pvar T j') a ha' _ h1
    rw [pvar_star T star hT] at hk
    have hk2 : k = star := congrArg Prod.snd hk
    subst hk2
    rw [pvar_star T k hT] at hk
    exact hjj' (congrArg Prod.fst hk).symm
  have hext : (extrasQ S).Nodup := by
    unfold extrasQ
    apply List.Nodup.map _ (List.nodup_finRange _)
    intro ℓ ℓ' h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  unfold Q2
  rw [List.nodup_append]
  refine ⟨RIP.nodup_rename _ Sum.inl_injective hpath,
    RIP.nodup_rename _ Sum.inr_injective hext, ?_⟩
  intro a ha b hb hab
  subst hab
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨b', hb', hb'e⟩ := List.mem_map.mp hb
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hb'
  have hpos : 0 < (S.get ℓ).card := Finset.card_pos.mpr ⟨star, hS _ (List.get_mem _ _)⟩
  have hmem : (Sum.inr ⟨ℓ, ⟨0, hpos⟩⟩ : W2 S T) ∈ (a'.2.map Sum.inl) := by
    have := congrArg Prod.snd hb'e
    simp only at this
    rw [← this]
    exact List.mem_map.mpr ⟨⟨ℓ, ⟨0, hpos⟩⟩, List.mem_map.mpr ⟨⟨0, hpos⟩, List.mem_finRange _, rfl⟩,
      rfl⟩
  obtain ⟨u, -, hu⟩ := List.mem_map.mp hmem
  exact Sum.inl_ne_inr hu

/-- **`Q₁` is α-acyclic** (in its construction order). -/
theorem rip_Q1 : RIPrev (Q1 S T).reverse := by
  have := RIP.flatMap (fun c : Fin (T.length + 1) => ((0 : ℕ), (List.finRange n).map fun k => (c, k)))
    (fun c => (List.finRange S.length).map fun ℓ => (ℓ.1 + 1, proj (S.get ℓ) fun k => (c, k)))
    (List.finRange (T.length + 1)) [] trivial
    (fun c _ => block_sub S _)
    (fun pre c post he => by
      rcases pre with _ | ⟨c₀, pre⟩
      · left; rfl
      · right
        refine ⟨((0 : ℕ), (List.finRange n).map fun k => (c₀, k)), by simp, ?_⟩
        intro v hv hd
        exfalso
        obtain ⟨d, hd, hvd⟩ := hd
        simp only [List.nil_append, List.mem_flatMap] at hd
        obtain ⟨c', hc', hdc'⟩ := hd
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
        obtain ⟨k', hk'⟩ := block_vars S (fun k => (c', k)) d hdc' _ hvd
        have hcc : c' = c := congrArg Prod.fst hk'
        subst hcc
        have hnd := List.nodup_finRange (T.length + 1)
        rw [he, List.nodup_append] at hnd
        exact hnd.2.2 c' hc' c' List.mem_cons_self rfl)
  simpa [Q1, block] using this

/-- **The path part of `Q₂` is α-acyclic** (in its construction order). -/
theorem rip_pathQ : RIPrev (pathQ S T).reverse := by
  have := RIP.flatMap (fun j : Fin (T.length + 1) => ((0 : ℕ), (List.finRange n).map (pvar T j)))
    (fun j => (List.finRange S.length).map fun ℓ => (ℓ.1 + 1, proj (S.get ℓ) (pvar T j)))
    (List.finRange (T.length + 1)) [] trivial
    (fun j _ => block_sub S _)
    (fun pre j post he => by
      have hsorted := List.pairwise_lt_finRange (T.length + 1)
      rw [he, List.pairwise_append] at hsorted
      rcases pre with _ | ⟨i₀, pre'⟩
      · left; rfl
      · right
        -- `j - 1` is an earlier copy
        have hj : 0 < j.1 := lt_of_le_of_lt (Nat.zero_le _)
          (hsorted.2.2 i₀ List.mem_cons_self j List.mem_cons_self)
        set j' : Fin (T.length + 1) := ⟨j.1 - 1, by omega⟩ with hj'
        have hj'mem : j' ∈ i₀ :: pre' := by
          have hm : j' ∈ (i₀ :: pre') ++ j :: post := by rw [← he]; exact List.mem_finRange _
          rw [List.mem_append] at hm
          rcases hm with hm | hm
          · exact hm
          · exfalso
            rcases List.mem_cons.mp hm with hm | hm
            · have := congrArg Fin.val hm; simp [hj'] at this; omega
            · have := (List.pairwise_cons.mp hsorted.2.1).1 j' hm
              rw [Fin.lt_def] at this; simp [hj'] at this; omega
        refine ⟨((0 : ℕ), (List.finRange n).map (pvar T j')), ?_, ?_⟩
        · simp only [List.nil_append, List.mem_flatMap]
          exact ⟨j', hj'mem, List.mem_cons_self⟩
        · intro v hv hd
          obtain ⟨d, hd, hvd⟩ := hd
          simp only [List.nil_append, List.mem_flatMap] at hd
          obtain ⟨i, hi, hdi⟩ := hd
          obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
          obtain ⟨k', hk'⟩ := block_vars S (pvar T i) d hdi _ hvd
          have hkk : k' = k := congrArg Prod.snd hk'
          subst hkk
          have hpv : pv T i k' = pv T j k' := congrArg (fun p => p.1.1) hk'
          have hi_lt : i.1 < j.1 := hsorted.2.2 i hi j List.mem_cons_self
          have hle := pv_le T i k'
          -- the variable was created before copy `j`, hence `k' ∈ T_j`
          obtain ⟨jj, hjj⟩ : ∃ jj, j.1 = jj + 1 := ⟨j.1 - 1, by omega⟩
          have hcase : k' ∈ T.getD jj ∅ := by
            by_contra hnot
            have : pv T j k' = j.1 := by rw [hjj, pv, ite_eq_right hnot]
            omega
          have hj'v : (j'.1 : ℕ) = jj := by simp [hj']; omega
          refine List.mem_map.mpr ⟨k', List.mem_finRange _, ?_⟩
          simp only [pvar, Prod.mk.injEq, and_true]
          apply Fin.ext
          simp only
          rw [hj'v, show pv T j.1 k' = pv T jj k' by rw [hjj, pv, ite_eq_left hcase]])
  simpa [pathQ, block] using this

/-- **`Q₂` is α-acyclic.** -/
theorem rip_Q2 : RIPrev (Q2 S T).reverse := by
  have hpath : RIPrev ((pathQ S T).rename (Sum.inl : _ → W2 S T)).reverse := by
    unfold CQ.rename
    rw [← List.map_reverse]
    exact RIP.rename _ Sum.inl_injective _ (rip_pathQ S T)
  have := RIP.flatMap
    (fun ℓ : Fin S.length => (ℓ.1 + 1, (List.finRange (S.get ℓ).card).map
      fun i => (Sum.inr ⟨ℓ, i⟩ : W2 S T))) (fun _ => [])
    (List.finRange S.length) ((pathQ S T).rename (Sum.inl : _ → W2 S T)) hpath
    (fun _ _ a ha => by simp at ha)
    (fun pre ℓ post he => by
      by_cases hE : ((pathQ S T).rename (Sum.inl : _ → W2 S T) ++ pre.flatMap fun c =>
          [((c.1 + 1 : ℕ), (List.finRange (S.get c).card).map fun i => (Sum.inr ⟨c, i⟩ : W2 S T))]) = []
      · exact Or.inl hE
      · right
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hE
        refine ⟨b, hb, fun v hv hd => ?_⟩
        exfalso
        obtain ⟨d, hd, hvd⟩ := hd
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · obtain ⟨d', -, rfl⟩ := List.mem_map.mp hd
          obtain ⟨u, -, hu⟩ := List.mem_map.mp hvd
          exact Sum.inl_ne_inr hu
        · simp only [List.mem_flatMap, List.mem_singleton] at hd
          obtain ⟨ℓ', hℓ', rfl⟩ := hd
          obtain ⟨i', -, hi'⟩ := List.mem_map.mp hvd
          have hℓℓ : ℓ' = ℓ := by
            have := Sum.inr_injective hi'
            exact congrArg Sigma.fst this
          subst hℓℓ
          have hnd := List.nodup_finRange S.length
          rw [he, List.nodup_append] at hnd
          exact hnd.2.2 ℓ' hℓ' ℓ' List.mem_cons_self rfl)
  have e : (extrasQ S).rename Sum.inr = (List.finRange S.length).flatMap fun ℓ =>
      [(ℓ.1 + 1, (List.finRange (S.get ℓ).card).map fun i => (Sum.inr ⟨ℓ, i⟩ : W2 S T))] := by
    unfold extrasQ CQ.rename
    rw [List.map_map, List.map_eq_flatMap]
    congr 1
    funext ℓ
    simp [List.map_map, Function.comp_def]
  unfold Q2
  rw [e]
  exact this

end Prop5

/-! ### The concrete queries -/

open Reduction Prop5

theorem Slist_star {α : Type} [DecidableEq α] [Inhabited α] (code : α → ℕ) (L : LForm α) :
    ∀ A ∈ Slist code L, Fin.last _ ∈ A := by
  intro A hA
  unfold Slist at hA
  rw [← Multiset.mem_coe, sortSets_coe] at hA
  obtain ⟨B, -, rfl⟩ := Multiset.mem_map.mp hA
  exact Finset.mem_insert_self _ _

theorem Tlist_star {α : Type} [DecidableEq α] [Inhabited α] (code : α → ℕ) (L : LForm α) :
    ∀ A ∈ Tlist code L, Fin.last _ ∉ A := by
  intro A hA
  unfold Tlist at hA
  rw [← Multiset.mem_coe, sortSets_coe] at hA
  obtain ⟨B, -, rfl⟩ := Multiset.mem_map.mp hA
  exact last_not_mem_toPos code L B

theorem red_nodup {α : Type} [DecidableEq α] [Inhabited α] (code : α → ℕ) (L : LForm α) :
    (reduceL code L).1.Nodup ∧ (reduceL code L).2.Nodup :=
  ⟨RIP.nodup_rename _ enc1_injective (nodup_Q1 _ _ _ (Slist_star code L)),
    RIP.nodup_rename _ (enc2_injective _ _)
      (nodup_Q2 _ _ _ (Slist_star code L) (Tlist_star code L))⟩

theorem red_acyclic {α : Type} [DecidableEq α] [Inhabited α] (code : α → ℕ) (L : LForm α) :
    AlphaAcyclic (reduceL code L).1 ∧ AlphaAcyclic (reduceL code L).2 :=
  ⟨RIP.alphaAcyclic_rename _ enc1_injective (rip_Q1 _ _),
    RIP.alphaAcyclic_rename _ (enc2_injective _ _) (rip_Q2 _ _)⟩

/-- **No repeated identical atoms** in the queries produced by the reduction. -/
theorem reduce_nodup (c : MCode) : (reduce c).1.Nodup ∧ (reduce c).2.Nodup :=
  red_nodup (obsCode symCode) (form4 c.decode.ruleSystem)

/-- **Both queries produced by the reduction are α-acyclic.** -/
theorem reduce_acyclic (c : MCode) : AlphaAcyclic (reduce c).1 ∧ AlphaAcyclic (reduce c).2 :=
  red_acyclic (obsCode symCode) (form4 c.decode.ruleSystem)

end CQC
