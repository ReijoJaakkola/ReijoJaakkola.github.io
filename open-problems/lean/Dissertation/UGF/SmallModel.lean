import Dissertation.UGF.Template
import Dissertation.UGF.Offsets
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination

/-!
# The finite model of manuscript 004

This file covers §"A finite system of block copies" and §"Verification of the normal form".
Let `A` satisfy a strong normal form `n`, and let `S` be a finite set of symbols that contains
those of the normal form.

* `RTp`: the realized one-types over `S`. Each has a chosen center `center π : A`.
* `pos`: the global numbering. Centers get `0`. The noncentral vertices of all templates get
  `1, …, L`, injectively.
* `Dom = RTp × ℤ/Mℤ` with `M = modulus L`. The block `(π, a)` maps a vertex `v` of the template
  of `π` to `(type of last v, a + d_{pos v})`.
* `model`: on a constant tuple, the one-type decides. On a non-constant tuple `t`, the atom holds
  if `t` lifts to a block, exactly onto the support of a node, and the atom holds in `A` at the
  image under `last`. Every other non-singleton exact table is false.

Main results:
* `blk_inj` (a block is injective) and `blk_two` (distinct blocks share at most one element).
* `similar_lift`: along an exact lifting, `A` and the model agree on everything a uniform
  quantifier-free formula sees.
* `model_sat`: the model satisfies the normal form.
* `exists_small_model_nf`: a finite model with an explicit size bound.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

instance (L : ℕ) : NeZero (modulus L) := ⟨(modulus_pos L).ne'⟩

theorem off_strictMono (L : ℕ) : StrictMono (off L) := fun i j h => by
  unfold off
  have h2 : i ^ 2 < j ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
  have h3 : 2 * (L + 1) ^ 2 * i < 2 * (L + 1) ^ 2 * j :=
    mul_lt_mul_of_pos_left h (by positivity)
  exact Nat.add_lt_add h3 h2

theorem off_cast_inj {L i j : ℕ} (hi : i ≤ L) (hj : j ≤ L)
    (h : (off L i : ZMod (modulus L)) = off L j) : i = j := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (off_lt_modulus hi),
    Nat.mod_eq_of_lt (off_lt_modulus hj)] at h
  exact (off_strictMono L).injective h

theorem modulus_mono {L L' : ℕ} (h : L ≤ L') : modulus L ≤ modulus L' := by
  unfold modulus off
  have : (L + 1) ^ 2 ≤ (L' + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have : L ^ 2 ≤ L' ^ 2 := Nat.pow_le_pow_left h _
  have : 2 * (L + 1) ^ 2 * L ≤ 2 * (L' + 1) ^ 2 * L' := by gcongr
  omega

variable {τ : Vocab} {V : Type} [DecidableEq V] {A : Type u}

section Model

variable (n : NF τ V) (I : τ.Interp A) (S : Finset τ.Sym)

/-- The one-type of an element: the symbols of `S` that hold on its diagonal. -/
noncomputable def tp (a : A) : {R // R ∈ S} → Bool := fun R => decide (I R.1 fun _ => a)

/-- The realized one-types. -/
abbrev RTp : Type := {p : {R // R ∈ S} → Bool // ∃ a : A, tp I S a = p}

/-- The chosen center of a realized one-type. -/
noncomputable def center (π : RTp I S) : A := Classical.choose π.2

theorem tp_center (π : RTp I S) : tp I S (center I S π) = π.1 := Classical.choose_spec π.2

/-- The realized one-type of an element. -/
noncomputable def rtp (a : A) : RTp I S := ⟨tp I S a, a, rfl⟩

theorem rtp_center (π : RTp I S) : rtp I S (center I S π) = π := Subtype.ext (tp_center I S π)

/-- The noncentral vertices of all templates. -/
abbrev NC : Type u :=
  Σ π : RTp I S, {v // v ∈ (verts n I (center I S π)).erase [center I S π]}

/-- `L`, the number of noncentral vertices. -/
noncomputable def numL : ℕ := Fintype.card (NC n I S)

/-- A numbering of the noncentral vertices. -/
noncomputable def enc : NC n I S ≃ Fin (numL n I S) := Fintype.equivFin _

/-- The global position of a vertex: `0` for the center, `1, …, L` for noncentral vertices. -/
noncomputable def pos (π : RTp I S) (v : List A) : ℕ :=
  if hv : v ∈ (verts n I (center I S π)).erase [center I S π] then
    (enc n I S ⟨π, v, hv⟩).1 + 1
  else 0

/-- The domain `P × ℤ/Mℤ`. -/
abbrev Dom : Type := RTp I S × ZMod (modulus (numL n I S))

/-- The block `(π, a)`: `v ↦ (type of last v, a + d_{pos v})`. -/
noncomputable def blk (π : RTp I S) (a : ZMod (modulus (numL n I S))) (v : List A) :
    Dom n I S :=
  (rtp I S (last (center I S π) v), a + (off (numL n I S) (pos n I S π v) : ZMod _))

/-- The interpretation on the domain. -/
def model : τ.Interp (Dom n I S) := fun R t =>
  ((∀ i j, t i = t j) ∧ ∃ hR : R ∈ S, ∀ i, (t i).1.1 ⟨R, hR⟩ = true) ∨
    ((¬ ∀ i j, t i = t j) ∧
      ∃ (π : RTp I S) (a : ZMod (modulus (numL n I S))), ∃ U ∈ nodes n I (center I S π),
        ∃ f : Fin (τ.arity R) → List A, (∀ i, f i ∈ supp U) ∧ (∀ v ∈ supp U, ∃ i, f i = v) ∧
          (∀ i, blk n I S π a (f i) = t i) ∧ I R fun i => last (center I S π) (f i))

variable {n I S}

theorem model_const {R : τ.Sym} {t : Fin (τ.arity R) → Dom n I S} (h : ∀ i j, t i = t j) :
    model n I S R t ↔ ∃ hR : R ∈ S, ∀ i, (t i).1.1 ⟨R, hR⟩ = true :=
  ⟨fun h' => h'.elim (fun h'' => h''.2) (fun h'' => absurd h h''.1), fun h' => Or.inl ⟨h, h'⟩⟩

theorem model_nonconst {R : τ.Sym} {t : Fin (τ.arity R) → Dom n I S} (h : ¬ ∀ i j, t i = t j) :
    model n I S R t ↔
      ∃ (π : RTp I S) (a : ZMod (modulus (numL n I S))), ∃ U ∈ nodes n I (center I S π),
        ∃ f : Fin (τ.arity R) → List A, (∀ i, f i ∈ supp U) ∧ (∀ v ∈ supp U, ∃ i, f i = v) ∧
          (∀ i, blk n I S π a (f i) = t i) ∧ I R fun i => last (center I S π) (f i) :=
  ⟨fun h' => h'.elim (fun h'' => absurd h''.1 h) (fun h'' => h''.2), fun h' => Or.inr ⟨h, h'⟩⟩

/-! ### Positions and blocks -/

theorem pos_le (π : RTp I S) (v : List A) : pos n I S π v ≤ numL n I S := by
  unfold pos
  split_ifs with hv
  · have := (enc n I S ⟨π, v, hv⟩).2
    omega
  · omega

theorem pos_root (π : RTp I S) : pos n I S π [center I S π] = 0 := by
  unfold pos
  rw [dif_neg]
  simp

theorem pos_eq_zero {π : RTp I S} {v : List A} (hv : v ∈ verts n I (center I S π))
    (h : pos n I S π v = 0) : v = [center I S π] := by
  by_contra hne
  unfold pos at h
  rw [dif_pos (Finset.mem_erase.2 ⟨hne, hv⟩)] at h
  omega

theorem pos_inj' {π π' : RTp I S} {v v' : List A} (hv : v ∈ verts n I (center I S π))
    (hv' : v' ∈ verts n I (center I S π')) (h : pos n I S π v = pos n I S π' v')
    (h0 : pos n I S π v ≠ 0) : π = π' ∧ v = v' := by
  have hne : v ≠ [center I S π] := fun e => h0 (e ▸ pos_root π)
  have hne' : v' ≠ [center I S π'] := fun e => h0 (h.trans (e ▸ pos_root π'))
  unfold pos at h
  rw [dif_pos (Finset.mem_erase.2 ⟨hne, hv⟩), dif_pos (Finset.mem_erase.2 ⟨hne', hv'⟩)] at h
  have hval : (enc n I S ⟨π, v, Finset.mem_erase.2 ⟨hne, hv⟩⟩).1 =
      (enc n I S ⟨π', v', Finset.mem_erase.2 ⟨hne', hv'⟩⟩).1 := by omega
  have := (enc n I S).injective (Fin.ext hval)
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 this
  exact ⟨rfl, congrArg Subtype.val (eq_of_heq h2)⟩

theorem pos_inj {π : RTp I S} {v u : List A} (hv : v ∈ verts n I (center I S π))
    (hu : u ∈ verts n I (center I S π)) (h : pos n I S π v = pos n I S π u) : v = u := by
  by_cases h0 : pos n I S π v = 0
  · rw [pos_eq_zero hv h0, pos_eq_zero hu (h ▸ h0)]
  · exact (pos_inj' hv hu h h0).2

theorem blk_snd (π : RTp I S) (a : ZMod (modulus (numL n I S))) (v : List A) :
    (blk n I S π a v).2 = a + (off (numL n I S) (pos n I S π v) : ZMod _) := rfl

theorem blk_root (π : RTp I S) (a : ZMod (modulus (numL n I S))) :
    blk n I S π a [center I S π] = (π, a) := by
  have h1 : last (center I S π) [center I S π] = center I S π := rfl
  simp only [blk, h1, rtp_center, pos_root, off_zero, Nat.cast_zero, add_zero]

/-- A block is injective on the vertices of its template. -/
theorem blk_inj {π : RTp I S} {a : ZMod (modulus (numL n I S))} {v u : List A}
    (hv : v ∈ verts n I (center I S π)) (hu : u ∈ verts n I (center I S π))
    (h : blk n I S π a v = blk n I S π a u) : v = u := by
  have h2 := congrArg Prod.snd h
  simp only [blk_snd, add_right_inj] at h2
  exact pos_inj hv hu (off_cast_inj (pos_le _ _) (pos_le _ _) h2)

/-- **One-point intersection.** Two blocks sharing two distinct elements are the same block. -/
theorem blk_two {π π' : RTp I S} {a a' : ZMod (modulus (numL n I S))} {v u v' u' : List A}
    (hv : v ∈ verts n I (center I S π)) (hu : u ∈ verts n I (center I S π))
    (hv' : v' ∈ verts n I (center I S π')) (hu' : u' ∈ verts n I (center I S π'))
    (h1 : blk n I S π a v = blk n I S π' a' v') (h2 : blk n I S π a u = blk n I S π' a' u')
    (hvu : v ≠ u) : π = π' ∧ a = a' := by
  have e1 := congrArg Prod.snd h1
  have e2 := congrArg Prod.snd h2
  simp only [blk_snd] at e1 e2
  have hd : (off (numL n I S) (pos n I S π v) : ZMod (modulus (numL n I S))) -
      off (numL n I S) (pos n I S π u) =
      (off (numL n I S) (pos n I S π' v') : ZMod (modulus (numL n I S))) -
      off (numL n I S) (pos n I S π' u') := by
    linear_combination e1 - e2
  have hpq : pos n I S π v ≠ pos n I S π u := fun h => hvu (pos_inj hv hu h)
  obtain ⟨hp, hq⟩ := off_diff_inj (pos_le _ _) (pos_le _ _) (pos_le _ _) (pos_le _ _) hpq hd
  by_cases h0 : pos n I S π v = 0
  · have h0' : pos n I S π u ≠ 0 := fun h => hpq (h0.trans h.symm)
    obtain ⟨rfl, -⟩ := pos_inj' hu hu' hq h0'
    refine ⟨rfl, ?_⟩
    rw [hq] at e2
    exact add_right_cancel e2
  · obtain ⟨rfl, -⟩ := pos_inj' hv hv' hp h0
    refine ⟨rfl, ?_⟩
    rw [hp] at e1
    exact add_right_cancel e1

/-! ### Transfer along liftings -/

/-- Elements of the same one-type agree on all atoms in one variable. -/
theorem similar_tp {a b : A} (h : tp I S a = tp I S b) (X : Finset V) :
    Similar (↑S) X I (fun _ => a) I (fun _ => b) := by
  refine ⟨fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun R hR zs _ => ?_⟩
  have := congrFun h ⟨R, hR⟩
  simp only [tp, decide_eq_decide] at this
  exact this

/-- **Exact-support transfer.** Let `s̃` lift an assignment into the template of `π`. Suppose it
maps `X` either to one vertex or exactly onto the support of a node. Then the assignment `last ∘ s̃`
in `A` and the assignment `blk π a ∘ s̃` in the model agree on everything a uniform
quantifier-free formula over `X` can see. -/
theorem similar_lift (hτ : ∀ R, 0 < τ.arity R) {π : RTp I S} (a : ZMod (modulus (numL n I S)))
    {s' : V → List A} {X : Finset V} (hX : ∀ x ∈ X, s' x ∈ verts n I (center I S π))
    (hex : (∀ x ∈ X, ∀ y ∈ X, s' x = s' y) ∨
      ∃ U ∈ nodes n I (center I S π), (∀ x ∈ X, s' x ∈ supp U) ∧
        ∀ v ∈ supp U, ∃ x ∈ X, s' x = v) :
    Similar (↑S) X I (fun z => last (center I S π) (s' z)) (model n I S)
      (fun z => blk n I S π a (s' z)) := by
  refine ⟨fun x hx y hy => ⟨fun h => ?_, fun h => ?_⟩, fun R hR zs hzs => ?_⟩
  · dsimp only at h ⊢
    rcases hex with hc | ⟨U, hU, hsU, -⟩
    · rw [hc x hx y hy]
    · rw [last_injOn (node_inv hU).1 (hsU x hx) (hsU y hy) h]
  · dsimp only at h ⊢
    rw [blk_inj (hX x hx) (hX y hy) h]
  · have hzX : ∀ i, zs i ∈ X := fun i => by
      rcases hzs with h | ⟨x, hx, h⟩
      · rw [← h]
        exact Finset.mem_image_of_mem zs (Finset.mem_univ i)
      · have : zs i ∈ Finset.univ.image zs := Finset.mem_image_of_mem zs (Finset.mem_univ i)
        rw [h, Finset.mem_singleton] at this
        rw [this]
        exact hx
    let i0 : Fin (τ.arity R) := ⟨0, hτ R⟩
    show (I R fun i => last (center I S π) (s' (zs i))) ↔
      model n I S R fun i => blk n I S π a (s' (zs i))
    by_cases hconst : ∀ i j, blk n I S π a (s' (zs i)) = blk n I S π a (s' (zs j))
    · have hs : ∀ i, s' (zs i) = s' (zs i0) := fun i =>
        blk_inj (hX _ (hzX i)) (hX _ (hzX i0)) (hconst i i0)
      rw [model_const hconst]
      have e : (fun i => last (center I S π) (s' (zs i))) =
          fun _ => last (center I S π) (s' (zs i0)) := funext fun i => by rw [hs i]
      rw [e]
      constructor
      · intro h
        refine ⟨hR, fun i => ?_⟩
        simp only [blk, rtp, tp, hs i, decide_eq_true_eq]
        exact h
      · rintro ⟨hR', h⟩
        have := h i0
        simp only [blk, rtp, tp, decide_eq_true_eq] at this
        exact this
    · rw [model_nonconst hconst]
      constructor
      · intro h
        rcases hex with hc | ⟨U, hU, hsU, hUs⟩
        · exact absurd (fun i j => by rw [hc _ (hzX i) _ (hzX j)]) hconst
        have himg : Finset.univ.image zs = X := by
          rcases hzs with h | ⟨x, hx, h⟩
          · exact h
          · exfalso
            apply hconst
            intro i j
            have hi : zs i ∈ Finset.univ.image zs := Finset.mem_image_of_mem zs (Finset.mem_univ i)
            have hj : zs j ∈ Finset.univ.image zs := Finset.mem_image_of_mem zs (Finset.mem_univ j)
            rw [h, Finset.mem_singleton] at hi hj
            rw [hi, hj]
        refine ⟨π, a, U, hU, fun i => s' (zs i), fun i => hsU _ (hzX i), fun v hv => ?_,
          fun i => rfl, h⟩
        obtain ⟨x, hx, rfl⟩ := hUs v hv
        rw [← himg] at hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨i, rfl⟩
      · rintro ⟨π', a', U', hU', f, hf1, -, hf3, hf4⟩
        push Not at hconst
        obtain ⟨i, j, hij⟩ := hconst
        have hvu : s' (zs i) ≠ s' (zs j) := fun e => hij (by rw [e])
        obtain ⟨rfl, rfl⟩ := blk_two (hX _ (hzX i)) (hX _ (hzX j))
          (supp_subset_verts hU' (hf1 i)) (supp_subset_verts hU' (hf1 j)) (hf3 i).symm
          (hf3 j).symm hvu
        have hf : ∀ k, f k = s' (zs k) := fun k =>
          blk_inj (supp_subset_verts hU' (hf1 k)) (hX _ (hzX k)) (hf3 k)
        have e : (fun k => last (center I S π) (f k)) =
            fun k => last (center I S π) (s' (zs k)) := funext fun k => by rw [hf k]
        rw [e] at hf4
        exact hf4

/-- **Lifting a true guard.** A true atomic guard with variable set `X` lifts exactly onto the
support of a node of some block. A singleton image lifts to the root of its template. -/
theorem lift_guard {g : Fml τ V} (hg : g.IsAtomic) {X : Finset V} (hgX : g.freeVars = X)
    (hXne : X.Nonempty) {s : V → Dom n I S} (h : Sat (model n I S) g s) :
    ∃ (π : RTp I S) (a : ZMod (modulus (numL n I S))), ∃ U ∈ nodes n I (center I S π),
      ∃ s' : V → List A, (∀ x ∈ X, s' x ∈ supp U) ∧ (∀ v ∈ supp U, ∃ x ∈ X, s' x = v) ∧
        ∀ x ∈ X, blk n I S π a (s' x) = s x := by
  obtain ⟨x0, hx0⟩ := hXne
  by_cases hc : ∀ x ∈ X, ∀ y ∈ X, s x = s y
  · refine ⟨(s x0).1, (s x0).2, [center I S (s x0).1], root_mem_nodes _ _ _,
      fun _ => [center I S (s x0).1], fun x _ => ?_, fun v hv => ?_, fun x hx => ?_⟩
    · rw [supp_singleton]
      exact Finset.mem_singleton_self _
    · rw [supp_singleton, Finset.mem_singleton] at hv
      exact ⟨x0, hx0, hv.symm⟩
    · rw [blk_root, Prod.mk.eta, hc x hx x0 hx0]
  · push Not at hc
    obtain ⟨x, hx, y, hy, hxy⟩ := hc
    cases g with
    | eq u w =>
      exfalso
      simp only [freeVars] at hgX
      subst hgX
      simp only [sat_eq] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    | rel R zs =>
      simp only [freeVars] at hgX
      subst hgX
      simp only [sat_rel] at h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      have hnc : ¬ ∀ i j, (s ∘ zs) i = (s ∘ zs) j := fun hall => hxy (hall i j)
      obtain ⟨π, a, U, hU, f, hf1, hf2, hf3, -⟩ := (model_nonconst hnc).1 h
      have hf : ∀ k k', zs k = zs k' → f k = f k' := fun k k' hk =>
        blk_inj (supp_subset_verts hU (hf1 k)) (supp_subset_verts hU (hf1 k'))
          (by rw [hf3 k, hf3 k']; simp [hk])
      refine ⟨π, a, U, hU, fun z => if hz : ∃ k, zs k = z then f (Classical.choose hz)
        else [center I S π], ?_, ?_, ?_⟩
      · intro z hz
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
        have hz' : ∃ k', zs k' = zs k := ⟨k, rfl⟩
        simp only [dif_pos hz']
        exact hf1 _
      · intro v hv
        obtain ⟨k, rfl⟩ := hf2 v hv
        refine ⟨zs k, Finset.mem_image_of_mem zs (Finset.mem_univ k), ?_⟩
        have hz' : ∃ k', zs k' = zs k := ⟨k, rfl⟩
        simp only [dif_pos hz']
        exact hf _ _ (Classical.choose_spec hz')
      · intro z hz
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
        have hz' : ∃ k', zs k' = zs k := ⟨k, rfl⟩
        simp only [dif_pos hz']
        rw [hf3]
        simp only [Function.comp_apply, Classical.choose_spec hz']
    | neg _ => simp [IsAtomic] at hg
    | conj _ _ => simp [IsAtomic] at hg
    | ex _ _ => simp [IsAtomic] at hg

/-- **The outer guard sits in the same block.** If the inner guard lifts `X ∪ Y` onto a node of
the block `(π, a)`, and an outer guard with variable set `X` is true, then `X` is mapped to one
vertex or exactly onto the support of a node of the same block. -/
theorem lift_sub {π : RTp I S} {a : ZMod (modulus (numL n I S))} {U : List A}
    (hU : U ∈ nodes n I (center I S π)) {s' : V → List A} {X Y : Finset V} (hXY : X ⊆ Y)
    (hsU : ∀ x ∈ Y, s' x ∈ supp U) {s : V → Dom n I S}
    (hs : ∀ x ∈ Y, blk n I S π a (s' x) = s x) {κ : Fml τ V} (hκ : κ.IsAtomic)
    (hκX : κ.freeVars = X) (hXne : X.Nonempty) (h : Sat (model n I S) κ s) :
    (∀ x ∈ X, ∀ y ∈ X, s' x = s' y) ∨
      ∃ U' ∈ nodes n I (center I S π), (∀ x ∈ X, s' x ∈ supp U') ∧
        ∀ v ∈ supp U', ∃ x ∈ X, s' x = v := by
  obtain ⟨π', a', U', hU', t, h1, h2, h3⟩ := lift_guard hκ hκX hXne h
  have hV : ∀ x ∈ X, s' x ∈ verts n I (center I S π) := fun x hx =>
    supp_subset_verts hU (hsU x (hXY hx))
  by_cases hc : ∀ x ∈ X, ∀ y ∈ X, s x = s y
  · left
    intro x hx y hy
    exact blk_inj (hV x hx) (hV y hy) (by rw [hs x (hXY hx), hs y (hXY hy), hc x hx y hy])
  · right
    push Not at hc
    obtain ⟨x1, hx1, x2, hx2, h12⟩ := hc
    have hvu : s' x1 ≠ s' x2 := fun e => h12 (by rw [← hs x1 (hXY hx1), ← hs x2 (hXY hx2), e])
    obtain ⟨rfl, rfl⟩ := blk_two (hV x1 hx1) (hV x2 hx2) (supp_subset_verts hU' (h1 x1 hx1))
      (supp_subset_verts hU' (h1 x2 hx2)) ((hs x1 (hXY hx1)).trans (h3 x1 hx1).symm)
      ((hs x2 (hXY hx2)).trans (h3 x2 hx2).symm) hvu
    have ht : ∀ x ∈ X, t x = s' x := fun x hx =>
      blk_inj (supp_subset_verts hU' (h1 x hx)) (hV x hx) ((h3 x hx).trans (hs x (hXY hx)).symm)
    refine ⟨U', hU', fun x hx => ht x hx ▸ h1 x hx, fun v hv => ?_⟩
    obtain ⟨x, hx, rfl⟩ := h2 v hv
    exact ⟨x, hx, (ht x hx).symm⟩

end Model

end UGF

end Dissertation
