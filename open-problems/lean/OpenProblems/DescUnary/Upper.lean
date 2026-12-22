import OpenProblems.DescUnary.UpperParts

/-!
# 015: the upper bound of Theorem `una:thm:det`

`defines_sent` assembles the defining sentence of the manuscript (section *A defining sentence of
size `3m + O_τ(√(m+1))`*):

  `Supp ∧ ∃a₀ ⋯ ∃a_H (Distinct(a₀, …, a_H) ∧ ∀s ∃x₁ ⋯ ∃x_S Ψ)`,

where `Supp` says which types are realized, the labels `aᵢ` are pairwise distinct, and `Ψ` is the
formula of Lemma `una:lem:share` for the checks `Φ(R)` (file `Checks`) and the table `D(z, y)`.
The sentence defines the structure among the structures of the same size, and its size is at most
`3S + 11H + 15 + |Supp| + 8|Φ|`, where `S ≤ m` is the number of witnesses and `H` the number of
blocks.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO

variable {k n : ℕ}

/-- The realized types. -/
noncomputable def realized (I : (uvoc k).Interp (Fin n)) : List (UType k) :=
  (Finset.univ.filter fun π => 1 ≤ mult I π).toList

/-- The realized types other than `π₀`. -/
noncomputable def realizedNot (I : (uvoc k).Interp (Fin n)) (π₀ : UType k) : List (UType k) :=
  (Finset.univ.filter fun π => 1 ≤ mult I π ∧ π ≠ π₀).toList

theorem mem_realized {I : (uvoc k).Interp (Fin n)} {π : UType k} :
    π ∈ realized I ↔ 1 ≤ mult I π := by
  simp [realized]

theorem mem_realizedNot {I : (uvoc k).Interp (Fin n)} {π₀ π : UType k} :
    π ∈ realizedNot I π₀ ↔ 1 ≤ mult I π ∧ π ≠ π₀ := by
  simp [realizedNot]

theorem mult_pos_iff (J : (uvoc k).Interp (Fin n)) (π : UType k) :
    1 ≤ mult J π ↔ ∃ a, typeOf J a = π := by
  unfold mult
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨a, ha⟩; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩

theorem pre_length (caps : List ℕ) : pre caps caps.length = caps.sum := by
  simp [pre]

theorem size_suppF (Tl : List (UType k)) : (suppF k Tl).size ≤ Tl.length * (4 * k + 7) + 6 := by
  have h1 := size_bigOr_le (Tl.map fun π => tyF π 0)
  have h2 := size_bigAnd_le (Tl.map fun π => (Fml.ex 0 (tyF π 0) : Fml (uvoc k)))
  have h3 := sum_map_size_le (2 * k + 2) (Tl.map fun π => tyF π 0) (by
    intro ψ hψ
    obtain ⟨π, _, rfl⟩ := List.mem_map.mp hψ
    exact size_tyF_le π 0)
  have h4 := sum_map_size_le (2 * k + 3)
    (Tl.map fun π => (Fml.ex 0 (tyF π 0) : Fml (uvoc k))) (by
    intro ψ hψ
    obtain ⟨π, _, rfl⟩ := List.mem_map.mp hψ
    have := size_tyF_le π 0
    simp only [Fml.size]
    omega)
  rw [List.length_map] at h1 h2 h3 h4
  simp only [suppF, Fml.size]
  have : Tl.length * (4 * k + 7) = Tl.length * (2 * k + 2) + Tl.length * (2 * k + 3) + 2 * Tl.length := by
    rw [← Nat.mul_add, show 2 * k + 2 + (2 * k + 3) = 4 * k + 5 by omega,
      show 4 * k + 7 = (4 * k + 5) + 2 by omega, Nat.mul_add, Nat.mul_comm Tl.length 2]
  omega

/-- The sentence of the upper bound:
`Supp ∧ ∃a₀ ⋯ ∃a_H (Distinct(a₀, …, a_H) ∧ ∀s ∃x₁ ⋯ ∃x_S Ψ)`, with the labels `aᵨ = v_{5+ρ}`,
the selector `s = v₁` and the witnesses `x_{p+1} = v_{H+6+p}`. -/
noncomputable def sentF (Tl : List (UType k)) (caps : List ℕ) (Θ : Fml (withR (uvoc k))) :
    Fml (uvoc k) :=
  .and (suppF k Tl) (exL (List.range' 5 (caps.length + 1))
    (.and (distinct (caps.length + 6) (List.range' (caps.length + 7) caps.length)
      (List.range' 5 (caps.length + 1)))
      (.all 1 (exL (List.range' (caps.length + 6) caps.sum) (fill (tableD k caps) Θ)))))

theorem labels_inj {A : Type*} (H : ℕ) (g : ℕ → A)
    (hnd : ((List.range' 5 (H + 1)).map g).Nodup) :
    ∀ ρ ρ', ρ ≤ H → ρ' ≤ H → g (5 + ρ) = g (5 + ρ') → ρ = ρ' := by
  intro ρ ρ' hρ hρ' heq
  have := List.inj_on_of_nodup_map hnd (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩) heq
  omega

/-- A finite set can be listed without repetition along the positions `0, …, |T| − 1`. -/
theorem exists_enum {A : Type*} (T : Finset A) (a : A) :
    ∃ x : ℕ → A, (∀ p p', p < T.card → p' < T.card → x p = x p' → p = p') ∧
      ∀ y, y ∈ T ↔ ∃ p, p < T.card ∧ x p = y := by
  classical
  refine ⟨fun p => if hp : p < T.card then (T.equivFin.symm ⟨p, hp⟩).1 else a, ?_, ?_⟩
  · intro p p' hp hp' h
    simp only [dite_eq_left hp, dite_eq_left hp'] at h
    have := T.equivFin.symm.injective (Subtype.ext h)
    exact congrArg Fin.val this
  · intro y
    constructor
    · intro hy
      refine ⟨(T.equivFin ⟨y, hy⟩).1, (T.equivFin ⟨y, hy⟩).2, ?_⟩
      simp
    · rintro ⟨p, hp, rfl⟩
      simp only [dite_eq_left hp]
      exact (T.equivFin.symm ⟨p, hp⟩).2

/-- **Meaning of the sentence.** Under the assumptions of `defines_sent`, the sentence holds in a
structure on `Fin n` exactly when the structure is isomorphic to `𝔐`. -/
theorem holds_sentF (I : (uvoc k).Interp (Fin n)) (π₀ : UType k) (caps : List ℕ) (b : ℕ)
    (hOf : UType k → ℕ) (hHn : caps.length + 1 ≤ n)
    (hOfspec : ∀ π, 1 ≤ mult I π → π ≠ π₀ → hOf π ≤ caps.length ∧ pre caps (hOf π) = mult I π)
    (Θ : Fml (withR (uvoc k)))
    (hΘsem : ∀ (J : (uvoc k).Interp (Fin n)) (r : ℕ → Fin n),
      (fill (tableD k caps) Θ).Holds J r ↔ (PhiF k caps b (realizedNot I π₀) hOf).Holds
        (expand J fun c y => (tableD k caps).Holds J
          (Function.update (Function.update r 2 c) 4 y)) r)
    (J : (uvoc k).Interp (Fin n)) (s : ℕ → Fin n) :
    (sentF (realized I) caps Θ).Holds J s ↔ Nonempty (Iso J I) := by
  -- the variables of `Distinct`
  have hnd : (List.range' (caps.length + 7) caps.length).Nodup := List.nodup_range'
  have hy : caps.length + 6 ∉ List.range' (caps.length + 7) caps.length := by
    rw [List.mem_range'_1]; omega
  have has : ∀ u ∈ List.range' (caps.length + 7) caps.length,
      u ∉ List.range' 5 (caps.length + 1) := by
    intro u hu
    rw [List.mem_range'_1] at hu ⊢
    omega
  have hlen : (List.range' (caps.length + 7) caps.length).length + 1 =
      (List.range' 5 (caps.length + 1)).length := by simp
  have hya : caps.length + 6 ∉ List.range' 5 (caps.length + 1) := by
    rw [List.mem_range'_1]; omega
  -- the witnesses are neither the selector nor a label
  have hwit1 : 1 ∉ List.range' (caps.length + 6) caps.sum := by
    rw [List.mem_range'_1]; omega
  have hwitlab : ∀ ρ, ρ ≤ caps.length → 5 + ρ ∉ List.range' (caps.length + 6) caps.sum := by
    intro ρ hρ
    rw [List.mem_range'_1]; omega
  unfold sentF
  simp only [Fml.Holds]
  rw [holds_suppF, holds_exL]
  simp only [Fml.Holds]
  constructor
  · rintro ⟨⟨hsupp1, hsupp2⟩, g, -, hdist, hall⟩
    rw [holds_distinct J hnd hy has hlen hya] at hdist
    have hinj := labels_inj caps.length g hdist
    rw [nonempty_iso_iff_mult_ne J I rfl π₀]
    intro π hπ
    by_cases hm : 1 ≤ mult I π
    · obtain ⟨a, ha⟩ := hsupp2 π (mem_realized.mpr hm)
      have hwa := hall a
      rw [holds_exL] at hwa
      obtain ⟨g', hg', hfill⟩ := hwa
      rw [hΘsem] at hfill
      unfold PhiF at hfill
      rw [holds_bigAnd] at hfill
      have hT := hfill _ (List.mem_map.mpr ⟨π, mem_realizedNot.mpr ⟨hm, hπ⟩, rfl⟩)
      have hg'lab : ∀ ρ, ρ ≤ caps.length → g' (5 + ρ) = g (5 + ρ) := by
        intro ρ hρ
        rw [hg' _ (hwitlab ρ hρ), Function.update_of_ne (by omega)]
      have hinj' : ∀ ρ ρ', ρ ≤ caps.length → ρ' ≤ caps.length → g' (5 + ρ) = g' (5 + ρ') →
          ρ = ρ' := by
        intro ρ ρ' hρ hρ' h
        rw [hg'lab ρ hρ, hg'lab ρ' hρ'] at h
        exact hinj ρ ρ' hρ hρ' h
      have hspec := hOfspec π hm hπ
      rw [holds_typeChecks_iff J caps b π (hOf π) hspec.1 g' hinj'] at hT
      have hg'1 : g' 1 = a := by rw [hg' 1 hwit1, Function.update_self]
      rcases hT with hT | ⟨hcov, hchk⟩
      · exact absurd (hg'1 ▸ ha) hT
      · have hc := card_eq_of_checks (Finset.univ.filter fun y => typeOf J y = π)
          (rowF caps fun p => g' (caps.length + 6 + p)) (capR caps) (hOf π)
          (fun ρ h1 h2 => card_rowF_le caps _ ρ h1 (le_trans h2 hspec.1))
          (by simp [rowF]) (by simp [capR])
          (fun y hy => hcov y (Finset.mem_filter.mp hy).2) hchk
        rw [sum_capR caps (hOf π) hspec.1, hspec.2] at hc
        exact hc
    · have h0 : mult I π = 0 := by omega
      rw [h0]
      by_contra hJ
      obtain ⟨a, ha⟩ := (mult_pos_iff J π).mp (by omega)
      have := mem_realized.mp (hsupp1 a)
      rw [ha] at this
      exact hm this
  · intro hiso
    have hmult : ∀ π, mult J π = mult I π := (nonempty_iso_iff_mult J I).mp hiso
    -- the labels take the values `0, …, H`
    let g : ℕ → Fin n := fun w =>
      if 5 ≤ w ∧ w ≤ caps.length + 5 then ⟨(w - 5) % n, Nat.mod_lt _ (by omega)⟩ else s w
    have hglab : ∀ ρ (hρ : ρ ≤ caps.length), g (5 + ρ) = ⟨ρ, by omega⟩ := by
      intro ρ hρ
      simp only [g]
      rw [ite_eq_left (by omega)]
      ext
      simp only
      rw [show 5 + ρ - 5 = ρ by omega, Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨?_, ?_⟩, g, ?_, ?_, fun a => ?_⟩
    · intro a
      rw [mem_realized, ← hmult]
      exact (mult_pos_iff J _).mpr ⟨a, rfl⟩
    · intro π hπ
      rw [mem_realized, ← hmult] at hπ
      exact (mult_pos_iff J π).mp hπ
    · intro w hw
      rw [List.mem_range'_1] at hw
      simp only [g]
      rw [ite_eq_right (by omega)]
    · rw [holds_distinct J hnd hy has hlen hya]
      refine List.Nodup.map_on ?_ (List.nodup_range')
      intro w hw w' hw' heq
      rw [List.mem_range'_1] at hw hw'
      have e1 := hglab (w - 5) (by omega)
      have e2 := hglab (w' - 5) (by omega)
      rw [show 5 + (w - 5) = w by omega] at e1
      rw [show 5 + (w' - 5) = w' by omega] at e2
      rw [e1, e2] at heq
      have := congrArg Fin.val heq
      simp only at this
      omega
    · -- the witnesses list the elements of the type of the selector
      rw [holds_exL]
      obtain ⟨x, hxinj, hxT⟩ :=
        exists_enum (Finset.univ.filter fun y => typeOf J y = typeOf J a) a
      let g' : ℕ → Fin n := fun w =>
        if caps.length + 6 ≤ w ∧ w < caps.length + 6 + caps.sum then x (w - (caps.length + 6))
        else Function.update g 1 a w
      have hg'out : ∀ w, w ∉ List.range' (caps.length + 6) caps.sum →
          g' w = Function.update g 1 a w := by
        intro w hw
        rw [List.mem_range'_1] at hw
        simp only [g']
        rw [ite_eq_right hw]
      have hg'x : ∀ p, p < caps.sum → g' (caps.length + 6 + p) = x p := by
        intro p hp
        simp only [g']
        rw [ite_eq_left (by omega), show caps.length + 6 + p - (caps.length + 6) = p by omega]
      refine ⟨g', hg'out, ?_⟩
      rw [hΘsem]
      unfold PhiF
      rw [holds_bigAnd]
      intro ψ hψ
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hψ
      have hg'lab : ∀ ρ, ρ ≤ caps.length → g' (5 + ρ) = g (5 + ρ) := by
        intro ρ hρ
        rw [hg'out _ (hwitlab ρ hρ), Function.update_of_ne (by omega)]
      have hinj' : ∀ ρ ρ', ρ ≤ caps.length → ρ' ≤ caps.length → g' (5 + ρ) = g' (5 + ρ') →
          ρ = ρ' := by
        intro ρ ρ' hρ hρ' h
        rw [hg'lab ρ hρ, hg'lab ρ' hρ', hglab ρ hρ, hglab ρ' hρ'] at h
        exact congrArg Fin.val h
      obtain ⟨hm, hπ0⟩ := mem_realizedNot.mp hπ
      have hspec := hOfspec π hm hπ0
      rw [holds_typeChecks_iff J caps b π (hOf π) hspec.1 g' hinj']
      have hg'1 : g' 1 = a := by rw [hg'out 1 hwit1, Function.update_self]
      rw [hg'1]
      by_cases hπa : typeOf J a = π
      · right
        subst hπa
        have hcard : (Finset.univ.filter fun y => typeOf J y = typeOf J a).card =
            pre caps (hOf (typeOf J a)) := by
          rw [hspec.2, ← hmult]; rfl
        have hpreS : pre caps (hOf (typeOf J a)) ≤ caps.sum := by
          rw [← pre_length]; exact pre_mono caps hspec.1
        obtain ⟨h1, h2⟩ := checks_of_enum caps (hOf (typeOf J a)) hspec.1
          (Finset.univ.filter fun y => typeOf J y = typeOf J a)
          (fun p => g' (caps.length + 6 + p))
          (by
            intro p p' hp hp' h
            rw [hg'x p (by omega), hg'x p' (by omega)] at h
            exact hxinj p p' (by omega) (by omega) h)
          (by
            intro y
            rw [hxT y, hcard]
            constructor
            · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, hg'x p (by omega)⟩
            · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (hg'x p (by omega)).symm⟩)
        exact ⟨fun y hy => h1 y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩), h2⟩
      · left; exact hπa

/-- **The defining sentence.** For blocks `caps` (with `H + 1 ≤ n` labels available) and block
counts `hOf` such that the first `hOf π` blocks add up to the multiplicity of every realized type
`π ≠ π₀`, there is a sentence defining `𝔐` among the structures on `Fin n` of size at most
`3S + 11H + 15 + |Supp| + 8|Φ|`. -/
theorem defines_sent (I : (uvoc k).Interp (Fin n)) (π₀ : UType k) (caps : List ℕ) (b : ℕ)
    (hOf : UType k → ℕ) (hn : 2 ≤ n) (hHn : caps.length + 1 ≤ n)
    (hOfspec : ∀ π, 1 ≤ mult I π → π ≠ π₀ → hOf π ≤ caps.length ∧ pre caps (hOf π) = mult I π) :
    ∃ φ : Fml (uvoc k), DefinesAmongCard φ n I ∧
      φ.size ≤ 3 * caps.sum + 11 * caps.length + 15 + (suppF k (realized I)).size +
        8 * (PhiF k caps b (realizedNot I π₀) hOf).size := by
  have hΦ2 : ¬ (PhiF k caps b (realizedNot I π₀) hOf).Free 2 := by
    intro h
    rcases free_PhiF k caps b _ hOf 2 h with h | ⟨π, _, h⟩ <;> omega
  have hΦ4 : ¬ (PhiF k caps b (realizedNot I π₀) hOf).Free 4 := by
    intro h
    rcases free_PhiF k caps b _ hOf 4 h with h | ⟨π, _, h⟩ <;> omega
  obtain ⟨Θ, -, hΘsize, hΘfree, hΘsem⟩ := share.{0} (PhiF k caps b (realizedNot I π₀) hOf)
    (posR_PhiF k caps b _ hOf) (tableD k caps) (u := 2) (v := 4) (by omega) hΦ2 hΦ4
  have hOfR : ∀ π ∈ realizedNot I π₀, hOf π ≤ caps.length ∧ pre caps (hOf π) = mult I π := by
    intro π hπ
    rw [mem_realizedNot] at hπ
    exact hOfspec π hπ.1 hπ.2
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine ⟨sentF (realized I) caps Θ, ⟨?_, ?_⟩, ?_⟩
  · -- no free variables
    intro z hz
    unfold sentF at hz
    rcases hz with hz | hz
    · exact isSentence_suppF (realized I) z hz
    · rw [free_exL, List.mem_range'_1] at hz
      obtain ⟨hz, hzl⟩ := hz
      rcases hz with hz | ⟨hz1, hz⟩
      · have := (free_distinct hz).1
        rw [List.mem_range'_1] at this
        exact hzl this
      · rw [free_exL, List.mem_range'_1] at hz
        obtain ⟨hz, hzx⟩ := hz
        rcases hΘfree z hz with hz | ⟨hz, hz2, hz4⟩
        · rcases free_PhiF k caps b _ hOf z hz with h | ⟨π, hπ, h⟩
          · exact hz1 h
          · have := (hOfR π hπ).1
            exact hzl ⟨by omega, by omega⟩
        · rcases free_tableD k caps z hz with h | h | h | h
          · exact hz2 h
          · exact hz4 h
          · exact hzl ⟨by omega, by omega⟩
          · exact hzx ⟨by omega, by omega⟩
  · -- the meaning
    intro J
    have key := holds_sentF I π₀ caps b hOf hHn hOfspec Θ (fun J r => hΘsem J r) J
    constructor
    · intro hM
      exact (key _).mp (hM fun _ => ⟨0, by omega⟩)
    · intro hI s
      exact (key s).mpr hI
  · -- the size
    have h1 := hΘsize
    have h2 := size_tableD k caps
    have h3 : (distinct (caps.length + 6) (List.range' (caps.length + 7) caps.length)
        (List.range' 5 (caps.length + 1)) : Fml (uvoc k)).size = 5 * caps.length + 2 := by
      rw [List.range'_succ, size_distinct, List.length_range', List.length_range']
      omega
    simp only [sentF, Fml.size, size_exL, List.length_range', h3]
    omega

end DescUnary

end OpenProblems