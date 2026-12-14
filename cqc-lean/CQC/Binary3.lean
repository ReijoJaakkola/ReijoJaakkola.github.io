import CQC.Binary2

/-!
# Section 9, part 3: Lemma 6, the host graph and the rigidity of tags

* `Lemma6 s` is the statement of Lemma 6 for the explicit tags `H_i` (`i < s`): simple graphs,
  every edge in a triangle, triangles linked through shared edges, pairwise homomorphically
  incomparable. It is a hypothesis of the lemmas here and is proved in `CQC.Lemma6`.
* `hostDB`: the host graph `G_D` of a set database `D`, with one tag at every value, fact and fact
  position, and the incidence edges between their roots.
* `tri_same`: every triangle of the host lies in one tag (the incidence graph is bipartite and
  tags meet the rest only at their roots).
* `rigid`: a homomorphism from a tag into the host maps it into one host tag, of the same type
  (Lemma 6).
-/

open Finset

namespace CQC

/-! ### Lemma 6 -/

/-- A vertex of a triangle (given as a triple). -/
def MemT (a : ℕ) (T : ℕ × ℕ × ℕ) : Prop := a = T.1 ∨ a = T.2.1 ∨ a = T.2.2

/-- A triangle of the tag `i` among `s` tags. -/
def IsTri (s i : ℕ) (T : ℕ × ℕ × ℕ) : Prop :=
  tagAdj s i T.1 T.2.1 = true ∧ tagAdj s i T.2.1 T.2.2 = true ∧ tagAdj s i T.1 T.2.2 = true

/-- Two triangles share an edge. -/
def ShareEdge (T T' : ℕ × ℕ × ℕ) : Prop :=
  ∃ a b, a ≠ b ∧ MemT a T ∧ MemT b T ∧ MemT a T' ∧ MemT b T'

/-- **Lemma 6** for the explicit tags `H_i` (`i < s`): simple graphs in which every edge lies in a
triangle, any two triangles are linked by a sequence of triangles sharing edges, and which are
pairwise homomorphically incomparable. -/
def Lemma6 (s : ℕ) : Prop :=
  (∀ i < s, ∀ u v, tagAdj s i u v = tagAdj s i v u) ∧
  (∀ i < s, ∀ u, tagAdj s i u u = false) ∧
  (∀ i < s, ∀ u v, tagAdj s i u v = true → ∃ w, IsTri s i (u, v, w)) ∧
  (∀ i < s, ∀ T T', IsTri s i T → IsTri s i T' →
    Relation.ReflTransGen (fun T T' => IsTri s i T ∧ IsTri s i T' ∧ ShareEdge T T') T T') ∧
  (∀ i < s, ∀ j < s, i ≠ j → ∀ e : ℕ → ℕ,
    ¬ ∀ u v, tagAdj s i u v = true → tagAdj s j (e u) (e v) = true)

theorem tagAdj_lt {s i u v : ℕ} (h : tagAdj s i u v = true) : u < tagSz s i ∧ v < tagSz s i := by
  have hsz : i + 2 ≤ tagSz s i := by unfold tagSz; omega
  unfold tagAdj at h
  by_cases h1 : u < i + 2 ∧ v < i + 2
  · exact ⟨by omega, by omega⟩
  · have h1' : (decide (u < i + 2) && decide (v < i + 2)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    rw [ite_eq_right (by simp [h1'])] at h
    by_cases h2 : u < tagSz s i ∧ v < tagSz s i
    · exact h2
    · have h2' : (decide (u < tagSz s i) && decide (v < tagSz s i)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      rw [ite_eq_right (by simp [h2'])] at h
      exact absurd h (by simp)

/-- The largest tag size. -/
def maxSz (s : ℕ) : ℕ := (Finset.range s).sup (tagSz s)

theorem tagSz_le_maxSz {s i : ℕ} (h : i < s) : tagSz s i ≤ maxSz s :=
  Finset.le_sup (f := tagSz s) (Finset.mem_range.mpr h)

/-! ### The host graph -/

section Host

variable (s : ℕ) {Dom : Type} [Fintype Dom] [DecidableEq Dom] (A : ℕ) (ar : ℕ → ℕ)
  (D : DB ℕ Dom)

/-- The facts of `D` in the relations `r < A`, with `ar r` arguments. -/
abbrev Fact : Type := Σ r : Fin A, {d : Fin (ar r) → Dom // D r (List.ofFn d) = 1}

/-- Skeleton vertices of the host: values, facts, and positions of facts. -/
abbrev SVx : Type := Dom ⊕ Fact A ar D ⊕ (Σ f : Fact A ar D, Fin (ar f.1))

variable {A ar D}

/-- The type of a skeleton vertex. -/
def SVx.ty : SVx A ar D → ℕ
  | .inl _ => tyVal
  | .inr (.inl f) => tyTup f.1
  | .inr (.inr ⟨f, j⟩) => tyPos f.1 j

/-- Incidence of skeleton vertices: a fact with its positions, a position with its value. -/
def incid : SVx A ar D → SVx A ar D → Bool
  | .inr (.inl f), .inr (.inr ⟨f', _⟩) => decide (f = f')
  | .inr (.inr ⟨f, _⟩), .inr (.inl f') => decide (f = f')
  | .inr (.inr ⟨f, j⟩), .inl d => decide (f.2.1 j = d)
  | .inl d, .inr (.inr ⟨f, j⟩) => decide (f.2.1 j = d)
  | _, _ => false

theorem incid_symm (a b : SVx A ar D) : incid a b = incid b a := by
  rcases a with d | f | ⟨f, j⟩ <;> rcases b with d' | f' | ⟨f', j'⟩ <;>
    simp [incid, eq_comm]

theorem incid_irrefl (a : SVx A ar D) : incid a a = false := by
  rcases a with d | f | ⟨f, j⟩ <;> simp [incid]

/-- The incidence graph is bipartite: it has no triangle. -/
theorem incid_no_tri (a b c : SVx A ar D) (h1 : incid a b = true) (h2 : incid b c = true)
    (h3 : incid a c = true) : False := by
  rcases a with d | f | ⟨f, j⟩ <;> rcases b with d' | f' | ⟨f', j'⟩ <;>
    rcases c with d'' | f'' | ⟨f'', j''⟩ <;> simp [incid] at h1 h2 h3

theorem tyPos_ne_tyTup (r j r' : ℕ) : tyPos r j ≠ tyTup r' := by
  unfold tyPos tyTup; omega

theorem tyPos_ne_tyVal (r j : ℕ) : tyPos r j ≠ tyVal := by
  unfold tyPos tyVal; omega

theorem tyTup_ne_tyVal (r : ℕ) : tyTup r ≠ tyVal := by
  unfold tyTup tyVal; omega

/-- Incident skeleton vertices have different types. -/
theorem incid_ty {a b : SVx A ar D} (h : incid a b = true) : a.ty ≠ b.ty := by
  rcases a with d | f | ⟨f, j⟩ <;> rcases b with d' | f' | ⟨f', j'⟩ <;>
    simp [incid, SVx.ty] at h ⊢ <;>
    first
    | exact (tyPos_ne_tyVal _ _).symm
    | exact (tyPos_ne_tyTup _ _ _).symm
    | exact tyPos_ne_tyTup _ _ _
    | exact tyPos_ne_tyVal _ _

variable (A ar D)

/-- The vertices of the host: a skeleton vertex and a vertex of its tag. -/
abbrev HV : Type := SVx A ar D × Fin (maxSz s)

variable {A ar D}

/-- **Adjacency of the host graph `G_D`**: inside a tag, or an incidence edge between roots. -/
def hadj (x y : HV s A ar D) : Bool :=
  (decide (x.1 = y.1) && tagAdj s x.1.ty x.2 y.2) || (x.2.1 == 0 && y.2.1 == 0 && incid x.1 y.1)

variable (A ar D)

/-- **The host `G_D`** as a set database over the binary relation `E` (named `0`). -/
def hostDB : DB ℕ (HV s A ar D) := fun r l =>
  if r = 0 then (match l with | [x, y] => if hadj s x y then 1 else 0 | _ => 0) else 0

variable {A ar D}

theorem hostDB_isSet : (hostDB s A ar D).IsSet := by
  intro r l
  unfold hostDB
  split_ifs
  · split
    · split_ifs <;> simp
    · simp
  · simp

theorem hostDB_finite : (hostDB s A ar D).Finite := by
  classical
  refine ⟨(univ : Finset (HV s A ar D × HV s A ar D)).image fun p => (0, [p.1, p.2]), ?_⟩
  intro r l h
  unfold hostDB at h
  split_ifs at h with h0
  · subst h0
    match l, h with
    | [x, y], _ => exact mem_image.mpr ⟨(x, y), mem_univ _, rfl⟩
  · exact absurd rfl h

theorem hostDB_pair (x y : HV s A ar D) :
    hostDB s A ar D 0 [x, y] = if hadj s x y then 1 else 0 := by
  simp [hostDB]

variable (hL6 : Lemma6 s) (hty : ∀ v : SVx A ar D, v.ty < s)
include hL6 hty

theorem hadj_symm (x y : HV s A ar D) : hadj s x y = hadj s y x := by
  unfold hadj
  by_cases h : x.1 = y.1
  · rw [h, hL6.1 _ (hty y.1) x.2 y.2, incid_symm]
    simp [Bool.and_comm]
  · have h' : ¬ y.1 = x.1 := fun e => h e.symm
    simp only [decide_eq_false h, decide_eq_false h', Bool.false_and, Bool.false_or]
    rw [incid_symm]
    simp [Bool.and_comm]

theorem hadj_irrefl (x : HV s A ar D) : hadj s x x = false := by
  unfold hadj
  simp [hL6.2.1 _ (hty x.1), incid_irrefl]

omit hL6 hty in
theorem hadj_cross {x y : HV s A ar D} (h : hadj s x y = true) (hne : x.1 ≠ y.1) :
    x.2.1 = 0 ∧ y.2.1 = 0 ∧ incid x.1 y.1 = true := by
  unfold hadj at h
  simp only [decide_eq_false hne, Bool.false_and, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

omit hL6 hty in
theorem hadj_same {x y : HV s A ar D} (h : hadj s x y = true) (he : x.1 = y.1) :
    tagAdj s x.1.ty x.2 y.2 = true := by
  unfold hadj at h
  rw [he] at h ⊢
  simp only [decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · rw [incid_irrefl] at h; exact absurd h (by simp)

/-- **Every triangle of the host lies in a single tag.** -/
theorem tri_same {x y z : HV s A ar D} (hxy : hadj s x y = true) (hyz : hadj s y z = true)
    (hxz : hadj s x z = true) : x.1 = y.1 ∧ x.1 = z.1 := by
  have key : ∀ {x y z : HV s A ar D}, hadj s x y = true → hadj s y z = true →
      hadj s x z = true → x.1 = y.1 := by
    intro x y z hxy hyz hxz
    by_contra hne
    obtain ⟨hx0, hy0, hixy⟩ := hadj_cross s hxy hne
    by_cases hzx : z.1 = x.1
    · have hzy : y.1 ≠ z.1 := fun e => hne (hzx ▸ e.symm)
      obtain ⟨-, hz0, -⟩ := hadj_cross s hyz hzy
      have : z = x := Prod.ext hzx (Fin.ext (by rw [hz0, hx0]))
      rw [this, hadj_irrefl s hL6 hty] at hxz
      exact absurd hxz (by simp)
    · by_cases hzy : z.1 = y.1
      · have hxz' : x.1 ≠ z.1 := fun e => hzx e.symm
        obtain ⟨-, hz0, -⟩ := hadj_cross s hxz hxz'
        have : z = y := Prod.ext hzy (Fin.ext (by rw [hz0, hy0]))
        rw [this, hadj_irrefl s hL6 hty] at hyz
        exact absurd hyz (by simp)
      · obtain ⟨-, -, hiyz⟩ := hadj_cross s hyz (fun e => hzy e.symm)
        obtain ⟨-, -, hixz⟩ := hadj_cross s hxz (fun e => hzx e.symm)
        exact incid_no_tri _ _ _ hixy hiyz hixz
  refine ⟨key hxy hyz hxz, ?_⟩
  have hzy : hadj s z y = true := by rw [hadj_symm s hL6 hty]; exact hyz
  exact key hxz (by rw [hadj_symm s hL6 hty]; exact hyz) hxy

/-- **Rigidity of tags** (Lemma 6): a homomorphism from the tag of type `t` into the host maps
it into a single host tag, whose type is `t`. -/
theorem rigid {t : ℕ} (ht : t < s) (ψ : ℕ → HV s A ar D)
    (hψ : ∀ u v, tagAdj s t u v = true → hadj s (ψ u) (ψ v) = true) :
    ∃ sv : SVx A ar D, sv.ty = t ∧ ∀ u < tagSz s t, (ψ u).1 = sv := by
  have htri := hL6.2.2.1
  have hlink := hL6.2.2.2.1
  have hinc := hL6.2.2.2.2
  -- the images of a triangle lie in one tag
  have htri_same : ∀ T, IsTri s t T → (ψ T.1).1 = (ψ T.2.1).1 ∧ (ψ T.1).1 = (ψ T.2.2).1 :=
    fun T hT => tri_same s hL6 hty (hψ _ _ hT.1) (hψ _ _ hT.2.1) (hψ _ _ hT.2.2)
  have hmem : ∀ T a, IsTri s t T → MemT a T → (ψ a).1 = (ψ T.1).1 := by
    intro T a hT ha
    obtain ⟨h1, h2⟩ := htri_same T hT
    rcases ha with rfl | rfl | rfl
    · rfl
    · exact h1.symm
    · exact h2.symm
  -- a reference triangle at the root
  obtain ⟨v₀, hv₀, hadj₀⟩ := tagAdj_nonisolated s t 0 (by have := tagSz_pos s t; omega)
  obtain ⟨w₀, hT₀⟩ := htri t ht 0 v₀ hadj₀
  set sv := (ψ 0).1 with hsv
  have hall : ∀ T, IsTri s t T → (ψ T.1).1 = sv := by
    intro T hT
    have := hlink t ht (0, v₀, w₀) T hT₀ hT
    induction this with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨hT1, hT2, a, b, -, ha1, -, ha2, -⟩ := hstep
      rw [← hmem _ a hT2 ha2, hmem _ a hT1 ha1, ih hT1]
  have hvert : ∀ u < tagSz s t, (ψ u).1 = sv := by
    intro u hu
    obtain ⟨v, -, hv⟩ := tagAdj_nonisolated s t u hu
    obtain ⟨w, hT⟩ := htri t ht u v hv
    exact hall _ hT
  refine ⟨sv, ?_, hvert⟩
  -- the type: the local coordinates form a homomorphism of tags
  by_contra hne
  apply hinc t ht sv.ty (hty sv) (Ne.symm hne) (fun u => (ψ u).2.1)
  intro u v huv
  obtain ⟨hu, hv⟩ := tagAdj_lt huv
  have h := hψ u v huv
  have hu' := hvert u hu
  have hv' := hvert v hv
  have := hadj_same s h (hu'.trans hv'.symm)
  rw [hu'] at this
  exact this

end Host

end CQC
