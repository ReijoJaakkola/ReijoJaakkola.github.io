import CQC.Binary3
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Section 9, part 4: fragments in the host graph

For the fragment of a relation `R` of arity `k = ar R ≥ 1` and a homomorphism into the host
`G_D` (arguments fixed):

* every tag copy goes into one host tag of its own type (`rigid`), its root to the root
  (incidence edges only join roots), so the tuple vertex goes to a fact of `R`, the position
  vertices to the positions of that fact, and the arguments to its values (`frag_valid`);
* hence the number of homomorphisms with arguments `ā` is at most `M^c` (with `M`, `c` depending
  only on the tags and `R`) if `ā` is the value tuple of a fact, and `0` otherwise (`frag_upper`);
* for a fact, the canonical map is a homomorphism (`frag_lower`).
-/

open Finset

namespace CQC

section Frag

variable (s : ℕ) {Dom : Type} [Fintype Dom] [DecidableEq Dom] {A : ℕ} {ar : ℕ → ℕ}
  {D : DB ℕ Dom}

/-- The private tag variables of a fragment. -/
abbrev TP (r k : ℕ) : Type := Σ τ : TagIdx k, Fin (tagSz s (τ.ty r) - 1)

variable {s}

/-- The skeleton vertex carrying the tag copy `τ` for the fact `(r, d)`. -/
def svOf {r : ℕ} (hr : r < A) (d : Fin (ar r) → Dom) (hd : D r (List.ofFn d) = 1) :
    TagIdx (ar r) → SVx A ar D
  | .inl _ => Sum.inr (Sum.inl ⟨⟨r, hr⟩, ⟨d, hd⟩⟩)
  | .inr (.inl j) => Sum.inr (Sum.inr ⟨⟨⟨r, hr⟩, ⟨d, hd⟩⟩, j⟩)
  | .inr (.inr j) => Sum.inl (d j)

theorem svOf_ty {r : ℕ} (hr : r < A) (d : Fin (ar r) → Dom) (hd : D r (List.ofFn d) = 1)
    (τ : TagIdx (ar r)) : (svOf hr d hd τ).ty = τ.ty r := by
  rcases τ with ⟨⟩ | j | j <;> rfl

/-- The assignment of the private variables determined by a fact and local coordinates. -/
def recon {r : ℕ} (hM : 0 < maxSz s) (hr : r < A) (d : Fin (ar r) → Dom)
    (hd : D r (List.ofFn d) = 1) (c : TP s r (ar r) → Fin (maxSz s)) :
    FPriv s r (ar r) → HV s A ar D
  | .inl _ => (svOf hr d hd (Sum.inl ()), ⟨0, hM⟩)
  | .inr (.inl j) => (svOf hr d hd (Sum.inr (Sum.inl j)), ⟨0, hM⟩)
  | .inr (.inr p) => (svOf hr d hd p.1, c p)

/-- The vertices of a fragment. -/
abbrev zV (r k : ℕ) : Fin k ⊕ FPriv s r k := Sum.inr (Sum.inl ())
/-- The position vertices of a fragment. -/
abbrev pV (r : ℕ) {k : ℕ} (j : Fin k) : Fin k ⊕ FPriv s r k := Sum.inr (Sum.inr (Sum.inl j))
/-- The argument vertices of a fragment. -/
abbrev xV (r : ℕ) {k : ℕ} (j : Fin k) : Fin k ⊕ FPriv s r k := Sum.inl j

variable (s)

theorem mem_frag_skel {r k : ℕ} (j : Fin k) :
    ((0 : ℕ), [zV (s := s) r k, pV (s := s) r j]) ∈ frag s r k ∧
    ((0 : ℕ), [pV (s := s) r j, zV (s := s) r k]) ∈ frag s r k ∧
    ((0 : ℕ), [pV (s := s) r j, xV (s := s) r j]) ∈ frag s r k ∧
    ((0 : ℕ), [xV (s := s) r j, pV (s := s) r j]) ∈ frag s r k := by
  unfold frag skelAtoms
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.mem_nil_iff]
  refine ⟨Or.inl ⟨j, by simp⟩, Or.inl ⟨j, by simp⟩, Or.inl ⟨j, by simp⟩, Or.inl ⟨j, by simp⟩⟩

theorem mem_frag_tag {r k : ℕ} (τ : TagIdx k) (u v : Fin (tagSz s (τ.ty r)))
    (h : tagAdj s (τ.ty r) u v = true) : ((0 : ℕ), [tv s τ u, tv s τ v]) ∈ frag s r k := by
  unfold frag
  rw [List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨τ, ?_, ?_⟩
  · rcases τ with ⟨⟩ | j | j <;> simp [allTags]
  · unfold tagAtoms
    rw [List.mem_flatMap]
    refine ⟨u, List.mem_finRange _, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨v, List.mem_finRange _, by simp [h]⟩

theorem mem_frag {r k : ℕ} {a : ℕ × List (Fin k ⊕ FPriv s r k)} (ha : a ∈ frag s r k) :
    (∃ j : Fin k, a = (0, [zV (s := s) r k, pV (s := s) r j]) ∨
      a = (0, [pV (s := s) r j, zV (s := s) r k]) ∨ a = (0, [pV (s := s) r j, xV (s := s) r j]) ∨
      a = (0, [xV (s := s) r j, pV (s := s) r j])) ∨
    (∃ τ : TagIdx k, ∃ u v : Fin (tagSz s (τ.ty r)), tagAdj s (τ.ty r) u v = true ∧
      a = (0, [tv s τ u, tv s τ v])) := by
  unfold frag at ha
  rw [List.mem_append] at ha
  rcases ha with ha | ha
  · left
    unfold skelAtoms at ha
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.mem_nil_iff, or_false] at ha
    obtain ⟨j, hj⟩ := ha
    exact ⟨j, hj⟩
  · right
    obtain ⟨τ, -, hτ⟩ := List.mem_flatMap.mp ha
    unfold tagAtoms at hτ
    obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp hτ
    obtain ⟨v, -, hv⟩ := List.mem_filterMap.mp hu
    split_ifs at hv with hadj
    · simp only [Option.some.injEq] at hv
      exact ⟨τ, u, v, hadj, hv.symm⟩

variable {s}

omit [Fintype Dom] [DecidableEq Dom] in
theorem tv_zero {r k : ℕ} (τ : TagIdx k) (h : 0 < tagSz s (τ.ty r)) :
    tv s (r := r) τ ⟨0, h⟩ = att s τ := by
  simp [tv]

omit [Fintype Dom] [DecidableEq Dom] in
theorem tv_succ {r k : ℕ} (τ : TagIdx k) (u : ℕ) (h : u + 1 < tagSz s (τ.ty r)) :
    tv s (r := r) τ ⟨u + 1, h⟩ = Sum.inr (Sum.inr (Sum.inr ⟨τ, ⟨u, by omega⟩⟩)) := by
  simp [tv]

/-- A fragment has nonzero weight in the host iff all its edges go to host edges. -/
theorem frag_weight_ne_zero {r k : ℕ} {φ : Fin k ⊕ FPriv s r k → HV s A ar D} :
    (frag s r k).weight (hostDB s A ar D) φ ≠ 0 ↔
      ∀ a ∈ frag s r k, ∀ u v, a.2 = [u, v] → hadj s (φ u) (φ v) = true := by
  unfold CQ.weight
  rw [Ne, List.prod_eq_zero_iff, List.mem_map]
  constructor
  · intro h a ha u v huv
    by_contra hn
    apply h
    refine ⟨a, ha, ?_⟩
    rcases mem_frag s ha with ⟨j, hj⟩ | ⟨τ, u', v', -, hj⟩
    · rcases hj with rfl | rfl | rfl | rfl <;>
        (simp only [List.cons.injEq, and_true] at huv; obtain ⟨rfl, rfl⟩ := huv;
          simp [hostDB_pair, hn])
    · subst hj
      simp only [List.cons.injEq, and_true] at huv
      obtain ⟨rfl, rfl⟩ := huv
      simp [hostDB_pair, hn]
  · rintro h ⟨a, ha, h0⟩
    rcases mem_frag s ha with ⟨j, hj⟩ | ⟨τ, u', v', -, hj⟩
    · rcases hj with rfl | rfl | rfl | rfl <;>
        (have := h _ ha _ _ rfl; simp [hostDB_pair, this] at h0)
    · subst hj
      have := h _ ha _ _ rfl
      simp [hostDB_pair, this] at h0

omit [Fintype Dom] [DecidableEq Dom] in
theorem prod_le_one_nat : ∀ {l : List ℕ}, (∀ x ∈ l, x ≤ 1) → l.prod ≤ 1
  | [], _ => by simp
  | x :: l, h => by
    rw [List.prod_cons]
    have h1 := h x List.mem_cons_self
    have h2 := prod_le_one_nat (fun y hy => h y (List.mem_cons_of_mem _ hy))
    calc x * l.prod ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

theorem frag_weight_le_one {r k : ℕ} (φ : Fin k ⊕ FPriv s r k → HV s A ar D) :
    (frag s r k).weight (hostDB s A ar D) φ ≤ 1 := by
  unfold CQ.weight
  apply prod_le_one_nat
  intro x hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
  exact hostDB_isSet s _ _

theorem frag_weight_eq_one {r k : ℕ} {φ : Fin k ⊕ FPriv s r k → HV s A ar D}
    (h : ∀ a ∈ frag s r k, ∀ u v, a.2 = [u, v] → hadj s (φ u) (φ v) = true) :
    (frag s r k).weight (hostDB s A ar D) φ = 1 := by
  have h1 := frag_weight_le_one (s := s) (A := A) (ar := ar) (D := D) φ
  have h2 := (frag_weight_ne_zero (s := s)).mpr h
  omega

variable (hL6 : Lemma6 s) (hty : ∀ v : SVx A ar D, v.ty < s)
include hL6 hty

/-- **The structure of a homomorphism of a fragment into the host.** -/
theorem frag_valid {r : ℕ} (hr : r < A) (hk : 0 < ar r) (hM : 0 < maxSz s)
    (hts : ∀ τ : TagIdx (ar r), τ.ty r < s)
    (a : Fin (ar r) → HV s A ar D) (g : FPriv s r (ar r) → HV s A ar D)
    (hw : (frag s r (ar r)).weight (hostDB s A ar D) (Sum.elim a g) ≠ 0) :
    ∃ (d : Fin (ar r) → Dom) (hd : D r (List.ofFn d) = 1),
      (∀ j, a j = (Sum.inl (d j), ⟨0, hM⟩)) ∧
        g = recon hM hr d hd (fun p => (g (Sum.inr (Sum.inr p))).2) := by
  set φ := Sum.elim a g with hφ
  have hadjφ := (frag_weight_ne_zero (s := s)).mp hw
  -- every tag copy lies in one host tag of its type
  have htag : ∀ τ : TagIdx (ar r), ∃ sv : SVx A ar D, sv.ty = τ.ty r ∧
      ∀ u : Fin (tagSz s (τ.ty r)), (φ (tv s τ u)).1 = sv := by
    intro τ
    let ψ : ℕ → HV s A ar D := fun u =>
      if h : u < tagSz s (τ.ty r) then φ (tv s τ ⟨u, h⟩) else φ (tv s τ ⟨0, by
        have := tagSz_pos s (τ.ty r); omega⟩)
    obtain ⟨sv, hsv, hall⟩ := rigid s hL6 hty (hts τ) ψ (by
      intro u v huv
      obtain ⟨hu, hv⟩ := tagAdj_lt huv
      simp only [ψ, dite_eq_left hu, dite_eq_left hv]
      exact hadjφ _ (mem_frag_tag s τ ⟨u, hu⟩ ⟨v, hv⟩ huv) _ _ rfl)
    refine ⟨sv, hsv, fun u => ?_⟩
    have := hall u.1 u.2
    simp only [ψ, dite_eq_left u.2] at this
    exact this
  have hroot : ∀ τ : TagIdx (ar r), (φ (att s τ)).1.ty = τ.ty r := by
    intro τ
    obtain ⟨sv, hsv, hall⟩ := htag τ
    have h0 := hall ⟨0, by have := tagSz_pos s (τ.ty r); omega⟩
    rw [tv_zero] at h0
    rw [h0, hsv]
  have hz : (φ (zV r (ar r))).1.ty = tyTup r := hroot (Sum.inl ())
  have hp : ∀ j : Fin (ar r), (φ (pV r j)).1.ty = tyPos r j := fun j => hroot (Sum.inr (Sum.inl j))
  have hx : ∀ j : Fin (ar r), (φ (xV r j)).1.ty = tyVal := fun j => hroot (Sum.inr (Sum.inr j))
  -- the skeleton edges are incidence edges between roots
  have hzp : ∀ j : Fin (ar r), (φ (zV r (ar r))).2.1 = 0 ∧ (φ (pV r j)).2.1 = 0 ∧
      incid (φ (zV r (ar r))).1 (φ (pV r j)).1 = true := by
    intro j
    apply hadj_cross s (hadjφ _ (mem_frag_skel s j).1 _ _ rfl)
    intro he
    have := congrArg SVx.ty he
    rw [hz, hp j] at this
    exact tyPos_ne_tyTup _ _ _ this.symm
  have hpx : ∀ j : Fin (ar r), (φ (pV r j)).2.1 = 0 ∧ (φ (xV r j)).2.1 = 0 ∧
      incid (φ (pV r j)).1 (φ (xV r j)).1 = true := by
    intro j
    apply hadj_cross s (hadjφ _ (mem_frag_skel s j).2.2.1 _ _ rfl)
    intro he
    have := congrArg SVx.ty he
    rw [hp j, hx j] at this
    exact tyPos_ne_tyVal _ _ this
  -- the tuple vertex goes to a fact of `r`
  obtain ⟨j₀⟩ : Nonempty (Fin (ar r)) := ⟨⟨0, hk⟩⟩
  have hzf : ∃ (d : Fin (ar r) → Dom) (hd : D r (List.ofFn d) = 1),
      (φ (zV r (ar r))).1 = Sum.inr (Sum.inl ⟨⟨r, hr⟩, ⟨d, hd⟩⟩) := by
    rcases hzv : (φ (zV r (ar r))).1 with dv | ⟨⟨r', hr'⟩, d, hd⟩ | ⟨f, j⟩
    · rw [hzv] at hz; exact absurd hz.symm (tyTup_ne_tyVal r)
    · rw [hzv] at hz
      simp only [SVx.ty, tyTup] at hz
      have : r' = r := by omega
      subst this
      exact ⟨d, hd, rfl⟩
    · rw [hzv] at hz; exact absurd hz (tyPos_ne_tyTup _ _ _)
  obtain ⟨d, hd, hzd⟩ := hzf
  -- the position vertices go to the positions of that fact
  have hpj : ∀ j : Fin (ar r), (φ (pV r j)).1 = Sum.inr (Sum.inr ⟨⟨⟨r, hr⟩, ⟨d, hd⟩⟩, j⟩) := by
    intro j
    have hinc := (hzp j).2.2
    rw [hzd] at hinc
    rcases hpv : (φ (pV r j)).1 with dv | f | ⟨f, j'⟩
    · rw [hpv] at hinc; simp [incid] at hinc
    · rw [hpv] at hinc; simp [incid] at hinc
    · rw [hpv] at hinc
      simp only [incid, decide_eq_true_eq] at hinc
      subst hinc
      have hpt := hp j
      rw [hpv] at hpt
      simp only [SVx.ty, tyPos] at hpt
      have hpair : Nat.pair r j' = Nat.pair r j := by omega
      have := (Nat.pair_eq_pair.mp hpair).2
      rw [show j' = j from Fin.ext this]
  -- the arguments go to the values of that fact
  have hxj : ∀ j : Fin (ar r), (φ (xV r j)).1 = Sum.inl (d j) := by
    intro j
    have hinc := (hpx j).2.2
    rw [hpj j] at hinc
    have hxt := hx j
    rcases hxv : (φ (xV r j)).1 with dv | f | ⟨f, j'⟩
    · rw [hxv] at hinc
      simp only [incid, decide_eq_true_eq] at hinc
      rw [← hinc]
    · rw [hxv] at hxt; exact absurd hxt (tyTup_ne_tyVal _)
    · rw [hxv] at hinc; simp [incid] at hinc
  refine ⟨d, hd, fun j => ?_, ?_⟩
  · have h1 := hxj j
    have h2 := (hpx j).2.1
    exact Prod.ext h1 (Fin.ext h2)
  · funext v
    rcases v with ⟨⟩ | j | ⟨τ, u⟩
    · exact Prod.ext hzd (Fin.ext (hzp j₀).1)
    · exact Prod.ext (hpj j) (Fin.ext (hpx j).1)
    · -- a tag vertex: same host tag as the root of its copy
      obtain ⟨sv, hsv, hall⟩ := htag τ
      have hu := hall ⟨u.1 + 1, by omega⟩
      have h0 := hall ⟨0, by have := tagSz_pos s (τ.ty r); omega⟩
      rw [tv_zero] at h0
      rw [tv_succ] at hu
      refine Prod.ext ?_ rfl
      show (g (Sum.inr (Sum.inr ⟨τ, u⟩))).1 = (svOf hr d hd τ)
      have hgu : (g (Sum.inr (Sum.inr ⟨τ, u⟩))).1 = sv := hu
      rw [hgu, ← h0]
      rcases τ with ⟨⟩ | j | j
      · exact hzd
      · exact hpj j
      · exact hxj j

end Frag

end CQC
