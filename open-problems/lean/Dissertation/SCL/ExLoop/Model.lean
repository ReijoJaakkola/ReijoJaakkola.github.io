import Dissertation.SCL.ExLoop.PairStructure
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.WellFounded
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Manuscript 011, §2–3: the small model

Fix a structure `(A, I)` and a formula `φ` of SCL². This file builds the small structure of the
manuscript and proves its combinatorial properties.

* **Kings** (§2): elements whose extended 1-type no other element has.
* **Witnesses**: `wit q a`, a winning choice at the existential occurrence `q` that lowers the
  rank, and `needs q a`, the quantifier occurrences at which the witness must later keep a small
  rank (the manuscript's `S_b`; here every candidate occurrence is included).
* **Representatives** `rep π S` and `repK k t S`: elements of a given extended 1-type (or of a given
  pair type with a king) minimizing `ρ_S`, the largest quantifier rank over `S` (the manuscript's
  selection by `ρ`).
* **The carrier** `Carrier`: each king once, and every other used element in copies `(a, i, j)`
  with a layer `i ∈ Fin 3` and a tag `j`, an optional quantifier occurrence.
* **Prescribed pair types** `tpB` (§3): on witness edges between copies of non-kings, the pair type
  of the original witness; otherwise the pair type of the underlying elements (or of an element
  and another element of the same extended 1-type).

Main facts: `tpB` satisfies the hypotheses of `PairData` (`model`); the witness edges carry the
right pair types (`tpB_witB`); the representative keeps the ranks small (`rkq_witB_lt`); and
`card_carrier_le_pow` bounds the size by `2^(24·|φ| + 4)`.

The ranks are the ordinal ranks of the whole evaluation game, not finite ranks of restricted
games as in the manuscript. Only their minima, their strict descent along winning moves, and their
independence of the overwritten register are used.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace SCL

namespace ExLoop

open Formula Classical

variable {τ : Vocab} (φ : Formula τ (Fin 2)) {A : Type u} (I : τ.Interp A)

theorem rev_zero : Fin.rev (0 : Fin 2) = 1 := rfl

theorem rev_one : Fin.rev (1 : Fin 2) = 0 := rfl

theorem vec_comp_rev {α : Type*} (a b : α) : ![a, b] ∘ Fin.rev = ![b, a] := by
  funext r
  rcases fin2_cases r with rfl | rfl <;> rfl

theorem vec_same {α : Type*} (a : α) : ![a, a] = fun _ => a := by
  funext r
  rcases fin2_cases r with rfl | rfl <;> rfl

theorem update_const_zero {α : Type*} (a b : α) : Function.update (fun _ => a) (0 : Fin 2) b = ![b, a] := by
  funext r
  rcases fin2_cases r with rfl | rfl <;> rfl

theorem update_const_one {α : Type*} (a b : α) : Function.update (fun _ => a) (1 : Fin 2) b = ![a, b] := by
  funext r
  rcases fin2_cases r with rfl | rfl <;> rfl

theorem swapT_ptype_vec (a b : A) : swapT φ (ptype φ I ![a, b]) = ptype φ I ![b, a] := by
  rw [← ptype_swap, vec_comp_rev]

theorem ext1_snd_ptype_vec (a b : A) : (ptype φ I ![a, b]).2.2.1 = ext1 φ I b := rfl

theorem eq_bit_ptype_vec (a b : A) : (ptype φ I ![a, b]).2.2.2 = decide (a = b) := rfl

/-! ### Kings -/

/-- A *king*: an element whose extended 1-type no other element has. -/
def IsKing (a : A) : Prop := ∀ c, ext1 φ I c = ext1 φ I a → c = a

variable {φ I} in
theorem not_isKing_of_ext1 {a c : A} (h : ext1 φ I c = ext1 φ I a) (ha : ¬ IsKing φ I a) :
    ¬ IsKing φ I c :=
  fun hc => ha fun d hd => (hc d (hd.trans h.symm)).trans (hc a h.symm).symm

/-- Another element with the same extended 1-type (junk for kings). -/
noncomputable def other (a : A) : A :=
  if h : ∃ c, c ≠ a ∧ ext1 φ I c = ext1 φ I a then Classical.choose h else a

variable {φ I} in
theorem other_spec {a : A} (ha : ¬ IsKing φ I a) :
    other φ I a ≠ a ∧ ext1 φ I (other φ I a) = ext1 φ I a := by
  have h : ∃ c, c ≠ a ∧ ext1 φ I c = ext1 φ I a := by
    unfold IsKing at ha
    push Not at ha
    obtain ⟨c, h1, h2⟩ := ha
    exact ⟨c, h2, h1⟩
  unfold other
  rw [dif_pos h]
  exact Classical.choose_spec h

/-! ### Quantifier ranks and witnesses -/

/-- The rank of the position at the quantifier occurrence `q` with `a` in both registers. -/
noncomputable def rkq (q : QIdx φ) (a : A) : Ordinal.{u} := rk φ I ⟨q.1, fun _ => a, true⟩

/-- The winning bit of `a` at `q` (polarity `+`). -/
def Bit (q : QIdx φ) (a : A) : Prop := (⟨q.1, fun _ => a, true⟩ : Pos (Fin 2) A) ∈ W φ I

/-- The position reached from `q`, with `a` in the surviving register, by choosing `b`. -/
def after (q : QIdx φ) (a b : A) : Pos (Fin 2) A :=
  ⟨q.1 ++ [false], Function.update (fun _ => a) (qvar φ q.1) b, true⟩

/-- A witness of `a` at `q`: a winning choice that lowers the rank (cf. Proposition 4.3). -/
noncomputable def wit (q : QIdx φ) (a : A) : A :=
  if h : ∃ b, after φ q a b ∈ W φ I ∧ rk φ I (after φ q a b) < rkq φ I q a then Classical.choose h
  else a

variable {φ I} in
theorem wit_spec {q : QIdx φ} {a : A} {x : Fin 2} {χ : Formula τ (Fin 2)}
    (hq : φ.subAt q.1 = some (ex x χ)) (hb : Bit φ I q a) :
    after φ q a (wit φ I q a) ∈ W φ I ∧ rk φ I (after φ q a (wit φ I q a)) < rkq φ I q a := by
  have hex : ∃ b, after φ q a b ∈ W φ I ∧ rk φ I (after φ q a b) < rkq φ I q a := by
    have ho : (arena I φ).owner ⟨q.1, fun _ => a, true⟩ = .ver := by
      show owner I φ _ = _
      simp [owner, hq]
    obtain ⟨w, hmv, hw, hlt⟩ :=
      (arena I φ).exists_descent_move (i := .ver) (v := ⟨q.1, fun _ => a, true⟩) hb ho
    change Move φ ⟨q.1, fun _ => a, true⟩ w at hmv
    simp only [Move, hq] at hmv
    obtain ⟨b, rfl⟩ := hmv
    refine ⟨b, ?_, ?_⟩
    · simp only [after, qvar_of_ex hq]
      exact hw
    · simp only [after, qvar_of_ex hq]
      exact hlt
  unfold wit
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- The quantifier occurrences at which the witness of `a` at `q` must keep a rank below that of
`a` at `q` (the manuscript's `S_b`). -/
noncomputable def needs (q : QIdx φ) (a : A) : Finset (QIdx φ) :=
  Finset.univ.filter fun q' => qvar φ q'.1 ≠ qvar φ q.1 ∧ Bit φ I q' (wit φ I q a) ∧
    rkq φ I q' (wit φ I q a) < rkq φ I q a

/-- `ρ_S(c)`, the largest quantifier rank of `c` over `S`. -/
noncomputable def rho (S : Finset (QIdx φ)) (c : A) : Ordinal.{u} := S.sup fun q => rkq φ I q c

variable {φ I} in
theorem rkq_le_rho {S : Finset (QIdx φ)} {q : QIdx φ} (hq : q ∈ S) (c : A) :
    rkq φ I q c ≤ rho φ I S c :=
  Finset.le_sup (f := fun q => rkq φ I q c) hq

variable {φ I} in
theorem rho_needs_lt {q : QIdx φ} {a : A} (hne : (needs φ I q a).Nonempty) :
    rho φ I (needs φ I q a) (wit φ I q a) < rkq φ I q a := by
  obtain ⟨q₀, hq₀⟩ := hne
  have h₀ := (Finset.mem_filter.1 hq₀).2.2.2
  refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le h₀)).2 fun q' hq' => ?_
  exact (Finset.mem_filter.1 hq').2.2.2

/-! ### Representatives -/

variable [Nonempty A]

/-- A representative of the extended 1-type `π` minimizing `ρ_S` (the manuscript's `b*`). -/
noncomputable def rep (π : Ext1 φ) (S : Finset (QIdx φ)) : A :=
  if h : ∃ c, ext1 φ I c = π then Function.argminOn (rho φ I S) {c | ext1 φ I c = π} h
  else Classical.arbitrary A

/-- A representative of the pair type `t` with `k` in the first place, minimizing `ρ_S` (the
manuscript's selection for kings). -/
noncomputable def repK (k : A) (t : PType φ) (S : Finset (QIdx φ)) : A :=
  if h : ∃ c, ptype φ I ![k, c] = t then
    Function.argminOn (rho φ I S) {c | ptype φ I ![k, c] = t} h
  else Classical.arbitrary A

/-- An element of each realized extended 1-type. -/
noncomputable def pick (π : Ext1 φ) : A :=
  if h : ∃ c, ext1 φ I c = π then Classical.choose h else Classical.arbitrary A

variable {φ I}

theorem ext1_rep (S : Finset (QIdx φ)) (c : A) :
    ext1 φ I (rep φ I (ext1 φ I c) S) = ext1 φ I c := by
  have h : ∃ c', ext1 φ I c' = ext1 φ I c := ⟨c, rfl⟩
  unfold rep
  rw [dif_pos h]
  exact Function.argminOn_mem (rho φ I S) {c' | ext1 φ I c' = ext1 φ I c} h

theorem rho_rep_le (S : Finset (QIdx φ)) (c : A) :
    rho φ I S (rep φ I (ext1 φ I c) S) ≤ rho φ I S c := by
  have h : ∃ c', ext1 φ I c' = ext1 φ I c := ⟨c, rfl⟩
  unfold rep
  rw [dif_pos h]
  exact Function.argminOn_le (rho φ I S) {c' | ext1 φ I c' = ext1 φ I c} (a := c) rfl

theorem ptype_repK (k : A) (S : Finset (QIdx φ)) (c : A) :
    ptype φ I ![k, repK φ I k (ptype φ I ![k, c]) S] = ptype φ I ![k, c] := by
  have h : ∃ c', ptype φ I ![k, c'] = ptype φ I ![k, c] := ⟨c, rfl⟩
  unfold repK
  rw [dif_pos h]
  exact Function.argminOn_mem (rho φ I S) {c' | ptype φ I ![k, c'] = ptype φ I ![k, c]} h

theorem rho_repK_le (k : A) (S : Finset (QIdx φ)) (c : A) :
    rho φ I S (repK φ I k (ptype φ I ![k, c]) S) ≤ rho φ I S c := by
  have h : ∃ c', ptype φ I ![k, c'] = ptype φ I ![k, c] := ⟨c, rfl⟩
  unfold repK
  rw [dif_pos h]
  exact Function.argminOn_le (rho φ I S) {c' | ptype φ I ![k, c'] = ptype φ I ![k, c]} (a := c) rfl

theorem ext1_repK (k : A) (S : Finset (QIdx φ)) (c : A) :
    ext1 φ I (repK φ I k (ptype φ I ![k, c]) S) = ext1 φ I c := by
  have := congrArg (fun t => t.2.2.1) (ptype_repK (φ := φ) (I := I) k S c)
  simpa only [ext1_snd_ptype_vec] using this

theorem pick_of_isKing {a : A} (ha : IsKing φ I a) : pick φ I (ext1 φ I a) = a := by
  have h : ∃ c, ext1 φ I c = ext1 φ I a := ⟨a, rfl⟩
  unfold pick
  rw [dif_pos h]
  exact ha _ (Classical.choose_spec h)

/-! ### The carrier -/

variable (φ I) in
/-- The elements of `A` used by the small model. -/
noncomputable def used : Finset A :=
  Finset.univ.image (pick φ I) ∪
    Finset.univ.image (fun p : Ext1 φ × Finset (QIdx φ) => rep φ I p.1 p.2) ∪
    Finset.univ.image
      (fun p : Ext1 φ × PType φ × Finset (QIdx φ) => repK φ I (pick φ I p.1) p.2.1 p.2.2)

theorem mem_used_of_isKing {a : A} (ha : IsKing φ I a) : a ∈ used φ I := by
  unfold used
  exact Finset.mem_union.2 <| Or.inl <| Finset.mem_union.2 <| Or.inl <|
    Finset.mem_image.2 ⟨ext1 φ I a, Finset.mem_univ _, pick_of_isKing ha⟩

theorem rep_mem_used (π : Ext1 φ) (S : Finset (QIdx φ)) : rep φ I π S ∈ used φ I := by
  unfold used
  exact Finset.mem_union.2 <| Or.inl <| Finset.mem_union.2 <| Or.inr <|
    Finset.mem_image.2 ⟨(π, S), Finset.mem_univ _, rfl⟩

theorem repK_mem_used {k : A} (hk : IsKing φ I k) (t : PType φ) (S : Finset (QIdx φ)) :
    repK φ I k t S ∈ used φ I := by
  unfold used
  refine Finset.mem_union.2 <| Or.inr <| Finset.mem_image.2 ⟨(ext1 φ I k, t, S), Finset.mem_univ _, ?_⟩
  show repK φ I (pick φ I (ext1 φ I k)) t S = repK φ I k t S
  rw [pick_of_isKing hk]

variable (φ I) in
/-- The universe of the small model: each king once, every other used element in copies with a
layer `i ∈ Fin 3` and an optional quantifier-occurrence tag. -/
@[ext] structure Carrier : Type u where
  a : A
  layer : Fin 3
  tag : Option (QIdx φ)
  mem : a ∈ used φ I
  king : IsKing φ I a → layer = 0 ∧ tag = none

theorem Carrier.eq_of_a_eq_of_isKing {x y : Carrier φ I} (hxy : x.a = y.a) (hk : IsKing φ I x.a) :
    x = y := by
  obtain ⟨hx1, hx2⟩ := x.king hk
  obtain ⟨hy1, hy2⟩ := y.king (hxy ▸ hk)
  exact Carrier.ext hxy (hx1.trans hy1.symm) (hx2.trans hy2.symm)

theorem Carrier.tag_eq_none_of_isKing {x : Carrier φ I} (hk : IsKing φ I x.a) : x.tag = none :=
  (x.king hk).2

/-- The map into the finite type `used × Fin 3 × Option QIdx`. -/
def Carrier.code (x : Carrier φ I) : (used φ I) × Fin 3 × Option (QIdx φ) :=
  (⟨x.a, x.mem⟩, x.layer, x.tag)

theorem Carrier.code_injective : Function.Injective (Carrier.code (φ := φ) (I := I)) := by
  intro x y hxy
  simp only [Carrier.code, Prod.mk.injEq, Subtype.mk.injEq] at hxy
  exact Carrier.ext hxy.1 hxy.2.1 hxy.2.2

noncomputable instance : Fintype (Carrier φ I) :=
  Fintype.ofInjective _ Carrier.code_injective

/-! ### Witnesses in the small model -/

theorem not_isKing_repK {k b : A} (hb : ¬ IsKing φ I b) (S : Finset (QIdx φ)) :
    ¬ IsKing φ I (repK φ I k (ptype φ I ![k, b]) S) :=
  not_isKing_of_ext1 (ext1_repK k S b) hb

theorem not_isKing_rep {b : A} (hb : ¬ IsKing φ I b) (S : Finset (QIdx φ)) :
    ¬ IsKing φ I (rep φ I (ext1 φ I b) S) :=
  not_isKing_of_ext1 (ext1_rep S b) hb

/-- The witness of `u` at `q` in the small model (the manuscript's witness cases): `u` itself if
the original witness is the element of `u`, the king if the original witness is a king, and
otherwise a copy, on the next layer and tagged `q`, of a representative minimizing `ρ`. -/
noncomputable def witB (u : Carrier φ I) (q : QIdx φ) : Carrier φ I :=
  if wit φ I q u.a = u.a then u
  else if hk : IsKing φ I (wit φ I q u.a) then
    ⟨wit φ I q u.a, 0, none, mem_used_of_isKing hk, fun _ => ⟨rfl, rfl⟩⟩
  else if hu : IsKing φ I u.a then
    ⟨repK φ I u.a (ptype φ I ![u.a, wit φ I q u.a]) (needs φ I q u.a), 0, some q,
      repK_mem_used hu _ _, fun hk' => absurd hk' (not_isKing_repK hk _)⟩
  else
    ⟨rep φ I (ext1 φ I (wit φ I q u.a)) (needs φ I q u.a), u.layer + 1, some q,
      rep_mem_used _ _, fun hk' => absurd hk' (not_isKing_rep hk _)⟩

/-- **The representative keeps ranks small.** At every occurrence of `needs q (u.a)`, the element
of the witness of `u` has a smaller quantifier rank than `u.a` at `q`. -/
theorem rkq_witB_lt {u : Carrier φ I} {q q' : QIdx φ} (hq' : q' ∈ needs φ I q u.a) :
    rkq φ I q' (witB u q).a < rkq φ I q u.a := by
  have hspec := (Finset.mem_filter.1 hq').2.2.2
  have hne : (needs φ I q u.a).Nonempty := ⟨q', hq'⟩
  unfold witB
  split_ifs with h1 h2 h3
  · have h := hspec
    rw [h1] at h
    exact h
  · exact hspec
  · calc rkq φ I q' (repK φ I u.a (ptype φ I ![u.a, wit φ I q u.a]) (needs φ I q u.a))
        ≤ rho φ I (needs φ I q u.a)
            (repK φ I u.a (ptype φ I ![u.a, wit φ I q u.a]) (needs φ I q u.a)) :=
          rkq_le_rho hq' _
      _ ≤ rho φ I (needs φ I q u.a) (wit φ I q u.a) := rho_repK_le _ _ _
      _ < rkq φ I q u.a := rho_needs_lt hne
  · calc rkq φ I q' (rep φ I (ext1 φ I (wit φ I q u.a)) (needs φ I q u.a))
        ≤ rho φ I (needs φ I q u.a) (rep φ I (ext1 φ I (wit φ I q u.a)) (needs φ I q u.a)) :=
          rkq_le_rho hq' _
      _ ≤ rho φ I (needs φ I q u.a) (wit φ I q u.a) := rho_rep_le _ _
      _ < rkq φ I q u.a := rho_needs_lt hne

/-! ### Prescribed pair types -/

/-- The pair type prescribed on a witness edge from `u` to `v` between copies of non-kings, if
there is one: `v` is on the next layer, tagged with an occurrence `q` at which the original
witness of `u.a` is a different element of the extended 1-type of `v.a`. -/
noncomputable def fwd (u v : Carrier φ I) : Option (PType φ) :=
  match v.tag with
  | none => none
  | some q =>
    if ¬ IsKing φ I u.a ∧ v.layer = u.layer + 1 ∧ wit φ I q u.a ≠ u.a ∧
        ext1 φ I v.a = ext1 φ I (wit φ I q u.a)
    then some (ptype φ I ![u.a, wit φ I q u.a]) else none

theorem fwd_spec {u v : Carrier φ I} {t : PType φ} (h : fwd u v = some t) :
    ∃ q, v.tag = some q ∧ ¬ IsKing φ I u.a ∧ v.layer = u.layer + 1 ∧ wit φ I q u.a ≠ u.a ∧
      ext1 φ I v.a = ext1 φ I (wit φ I q u.a) ∧ t = ptype φ I ![u.a, wit φ I q u.a] := by
  unfold fwd at h
  cases hv : v.tag with
  | none => simp [hv] at h
  | some q =>
    simp only [hv] at h
    split_ifs at h with hc
    · obtain ⟨h1, h2, h3, h4⟩ := hc
      exact ⟨q, rfl, h1, h2, h3, h4, (Option.some.inj h).symm⟩

theorem fwd_eq_some {u v : Carrier φ I} {q : QIdx φ} (hv : v.tag = some q)
    (h1 : ¬ IsKing φ I u.a) (h2 : v.layer = u.layer + 1) (h3 : wit φ I q u.a ≠ u.a)
    (h4 : ext1 φ I v.a = ext1 φ I (wit φ I q u.a)) :
    fwd u v = some (ptype φ I ![u.a, wit φ I q u.a]) := by
  unfold fwd
  rw [hv]
  exact if_pos ⟨h1, h2, h3, h4⟩

theorem fwd_eq_none_of_isKing {u : Carrier φ I} (hk : IsKing φ I u.a) (v : Carrier φ I) :
    fwd u v = none := by
  cases h : fwd u v with
  | none => rfl
  | some t => exact absurd hk (fwd_spec h).choose_spec.2.1

theorem fwd_eq_none_of_tag {v : Carrier φ I} (hv : v.tag = none) (u : Carrier φ I) :
    fwd u v = none := by
  unfold fwd
  simp [hv]

theorem fin3_add_add_ne (i : Fin 3) : i + 1 + 1 ≠ i := by revert i; decide

theorem fwd_eq_none_of_fwd {u v : Carrier φ I} {t : PType φ} (h : fwd u v = some t) :
    fwd v u = none := by
  cases h' : fwd v u with
  | none => rfl
  | some t' =>
    obtain ⟨_, _, _, h1, _⟩ := fwd_spec h
    obtain ⟨_, _, _, h2, _⟩ := fwd_spec h'
    rw [h1] at h2
    exact absurd h2.symm (fin3_add_add_ne u.layer)

theorem ne_of_fwd {u v : Carrier φ I} {t : PType φ} (h : fwd u v = some t) : u ≠ v := by
  rintro rfl
  obtain ⟨_, _, _, h1, _⟩ := fwd_spec h
  exact absurd h1 (by revert h1; generalize u.layer = i; revert i; decide)

/-- The pair type prescribed on a pair of distinct elements, in the orientation `(u, v)`. -/
noncomputable def T (u v : Carrier φ I) : PType φ :=
  match fwd u v, fwd v u with
  | some t, _ => t
  | none, some t => swapT φ t
  | none, none => if u.a = v.a then ptype φ I ![u.a, other φ I u.a] else ptype φ I ![u.a, v.a]

theorem T_spec {u v : Carrier φ I} (huv : u ≠ v) :
    ∃ σ : Fin 2 → A, ptype φ I σ = T u v ∧ ext1 φ I (σ 0) = ext1 φ I u.a ∧
      ext1 φ I (σ 1) = ext1 φ I v.a ∧ σ 0 ≠ σ 1 := by
  unfold T
  rcases h1 : fwd u v with _ | t
  · rcases h2 : fwd v u with _ | t
    · dsimp only
      split_ifs with hab
      · have hk : ¬ IsKing φ I u.a := fun hk => huv (Carrier.eq_of_a_eq_of_isKing hab hk)
        obtain ⟨hne, hext⟩ := other_spec hk
        refine ⟨![u.a, other φ I u.a], rfl, rfl, ?_, ?_⟩
        · change ext1 φ I (other φ I u.a) = ext1 φ I v.a
          rw [hext, hab]
        · exact fun h => hne h.symm
      · exact ⟨![u.a, v.a], rfl, rfl, rfl, hab⟩
    · obtain ⟨q, _, _, _, hne, hext, rfl⟩ := fwd_spec h2
      refine ⟨![wit φ I q v.a, v.a], ?_, hext.symm, rfl, hne⟩
      dsimp only
      rw [swapT_ptype_vec]
  · obtain ⟨q, _, _, _, hne, hext, rfl⟩ := fwd_spec h1
    exact ⟨![u.a, wit φ I q u.a], rfl, rfl, hext.symm, fun h => hne h.symm⟩

/-- An auxiliary strict total order on the carrier, used only to orient pairs. -/
def Before (u v : Carrier φ I) : Prop := embeddingToCardinal u < embeddingToCardinal v

theorem before_or_before {u v : Carrier φ I} (h : u ≠ v) : Before u v ∨ Before v u := by
  rcases lt_trichotomy (embeddingToCardinal u) (embeddingToCardinal v) with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd (embeddingToCardinal.injective h1) h
  · exact Or.inr h1

theorem not_before_of_before {u v : Carrier φ I} (h : Before u v) : ¬ Before v u :=
  fun h' => lt_asymm h h'

/-- **The prescribed pair types** (manuscript §3). -/
noncomputable def tpB (u v : Carrier φ I) : PType φ :=
  if u = v then ptype φ I (fun _ => u.a)
  else if Before u v then T u v else swapT φ (T v u)

theorem tpB_spec (u v : Carrier φ I) :
    ∃ σ : Fin 2 → A, ptype φ I σ = tpB u v ∧ ext1 φ I (σ 0) = ext1 φ I u.a ∧
      ext1 φ I (σ 1) = ext1 φ I v.a ∧ (σ 0 = σ 1 ↔ u = v) := by
  unfold tpB
  split_ifs with h1 h2
  · subst h1
    exact ⟨fun _ => u.a, rfl, rfl, rfl, by simp⟩
  · obtain ⟨σ, h, e0, e1, hne⟩ := T_spec h1
    exact ⟨σ, h, e0, e1, by simp [hne, h1]⟩
  · obtain ⟨σ, h, e0, e1, hne⟩ := T_spec (Ne.symm h1)
    refine ⟨σ ∘ Fin.rev, by rw [ptype_swap, h], e1, e0, ?_⟩
    simp only [Function.comp, rev_zero, rev_one]
    constructor
    · intro h'; exact absurd h'.symm hne
    · intro h'; exact absurd h' h1

theorem tpB_swap (u v : Carrier φ I) : tpB v u = swapT φ (tpB u v) := by
  by_cases h : u = v
  · subst h
    unfold tpB
    rw [if_pos rfl, ← ptype_swap]
    rfl
  · rcases before_or_before h with hb | hb
    · unfold tpB
      rw [if_neg (Ne.symm h), if_neg h, if_neg (not_before_of_before hb), if_pos hb]
    · unfold tpB
      rw [if_neg (Ne.symm h), if_neg h, if_pos hb, if_neg (not_before_of_before hb),
        swapT_swapT]

variable (φ I) in
/-- **The prescriptions define a structure**: they satisfy the hypotheses of `PairData`. -/
noncomputable def model : PairData φ I (Carrier φ I) where
  h := Carrier.a
  tp := tpB
  real u v := by
    obtain ⟨σ, h, _⟩ := tpB_spec u v
    exact ⟨σ, h⟩
  ext_fst u v := by
    obtain ⟨σ, h, e0, _⟩ := tpB_spec u v
    rw [← h]
    exact e0
  ext_snd u v := by
    obtain ⟨σ, h, _, e1, _⟩ := tpB_spec u v
    rw [← h]
    exact e1
  swap := tpB_swap
  eq_bit u v := by
    obtain ⟨σ, h, _, _, he⟩ := tpB_spec u v
    rw [← h]
    simp only [ptype]
    exact decide_eq_decide.2 he

/-! ### Witness edges carry the original pair types -/

theorem tpB_of_fwd {u v : Carrier φ I} {t : PType φ} (h : fwd u v = some t) : tpB u v = t := by
  have huv := ne_of_fwd h
  have h' := fwd_eq_none_of_fwd h
  have e1 : T u v = t := by unfold T; rw [h]
  have e2 : T v u = swapT φ t := by unfold T; rw [h', h]
  unfold tpB
  rw [if_neg huv]
  split_ifs
  · exact e1
  · rw [e2, swapT_swapT]

theorem tpB_default {u v : Carrier φ I} (hab : u.a ≠ v.a) (h1 : fwd u v = none)
    (h2 : fwd v u = none) : tpB u v = ptype φ I ![u.a, v.a] := by
  have huv : u ≠ v := fun h => hab (h ▸ rfl)
  have e1 : T u v = ptype φ I ![u.a, v.a] := by unfold T; rw [h1, h2]; simp [hab]
  have e2 : T v u = ptype φ I ![v.a, u.a] := by
    unfold T; rw [h1, h2]; simp [Ne.symm hab]
  unfold tpB
  rw [if_neg huv]
  split_ifs
  · exact e1
  · rw [e2, swapT_ptype_vec]

/-- **Witness edges** (manuscript, cases 1–4): the pair type prescribed between `u` and its
witness at `q` is the pair type of `u.a` and its original witness. -/
theorem tpB_witB (u : Carrier φ I) (q : QIdx φ) :
    tpB u (witB u q) = ptype φ I ![u.a, wit φ I q u.a] := by
  unfold witB
  split_ifs with h1 h2 h3
  · unfold tpB
    rw [if_pos rfl, h1, vec_same]
  · -- the original witness is a king
    refine tpB_default (Ne.symm h1) (fwd_eq_none_of_tag rfl u) (fwd_eq_none_of_isKing h2 u)
  · -- `u` is a king
    have hrep := ptype_repK (φ := φ) (I := I) u.a (needs φ I q u.a) (wit φ I q u.a)
    have hab : u.a ≠ repK φ I u.a (ptype φ I ![u.a, wit φ I q u.a]) (needs φ I q u.a) := by
      intro h
      have := congrArg (fun t => t.2.2.2) hrep
      simp only [eq_bit_ptype_vec, decide_eq_decide] at this
      exact h1 (this.1 h).symm
    rw [tpB_default hab (fwd_eq_none_of_isKing h3 _)
      (fwd_eq_none_of_tag (Carrier.tag_eq_none_of_isKing h3) _)]
    exact hrep
  · -- copies of non-kings: a forward witness edge
    exact tpB_of_fwd (fwd_eq_some rfl h3 rfl h1 (ext1_rep _ _))

/-! ### The size of the small model -/

theorem card_used_le :
    (used φ I).card ≤ Fintype.card (Ext1 φ) + Fintype.card (Ext1 φ) * Fintype.card (Finset (QIdx φ)) +
      Fintype.card (Ext1 φ) * (Fintype.card (PType φ) * Fintype.card (Finset (QIdx φ))) := by
  have h1 : (Finset.univ.image (pick φ I)).card ≤ Fintype.card (Ext1 φ) :=
    Finset.card_image_le.trans_eq Finset.card_univ
  have h2 : (Finset.univ.image (fun p : Ext1 φ × Finset (QIdx φ) => rep φ I p.1 p.2)).card ≤
      Fintype.card (Ext1 φ) * Fintype.card (Finset (QIdx φ)) :=
    Finset.card_image_le.trans_eq
      (Finset.card_univ.trans (Fintype.card_prod (Ext1 φ) (Finset (QIdx φ))))
  have h3 : (Finset.univ.image (fun p : Ext1 φ × PType φ × Finset (QIdx φ) =>
        repK φ I (pick φ I p.1) p.2.1 p.2.2)).card ≤
      Fintype.card (Ext1 φ) * (Fintype.card (PType φ) * Fintype.card (Finset (QIdx φ))) :=
    Finset.card_image_le.trans_eq (Finset.card_univ.trans
      ((Fintype.card_prod (Ext1 φ) (PType φ × Finset (QIdx φ))).trans
        (congrArg _ (Fintype.card_prod (PType φ) (Finset (QIdx φ))))))
  unfold used
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)

theorem card_carrier_le :
    Fintype.card (Carrier φ I) ≤ (used φ I).card * 3 * (Fintype.card (QIdx φ) + 1) := by
  have := Fintype.card_le_of_injective _ (Carrier.code_injective (φ := φ) (I := I))
  simpa [Fintype.card_prod, Fintype.card_option, Fintype.card_coe, mul_assoc] using this

theorem card_ext1_eq :
    Fintype.card (Ext1 φ) = 2 ^ Fintype.card (Pat φ) * 2 ^ (Fintype.card (QIdx φ) * 2) :=
  (Fintype.card_prod (Pat φ → Bool) (QIdx φ × Bool → Bool)).trans (by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool])

theorem card_ptype_eq :
    Fintype.card (PType φ) =
      2 ^ Fintype.card (Pat φ) * (Fintype.card (Ext1 φ) * (Fintype.card (Ext1 φ) * 2)) :=
  ((Fintype.card_prod (Pat φ → Bool) (Ext1 φ × Ext1 φ × Bool)).trans (congrArg _
    ((Fintype.card_prod (Ext1 φ) (Ext1 φ × Bool)).trans
      (congrArg _ (Fintype.card_prod (Ext1 φ) Bool))))).trans (by
    rw [Fintype.card_fun, Fintype.card_bool])

/-- **Size bound.** The small model has at most `2^(24·|φ| + 4)` elements. -/
theorem card_carrier_le_pow : Fintype.card (Carrier φ I) ≤ 2 ^ (24 * φ.size + 4) := by
  have ht1 : 1 ≤ 2 ^ φ.size := Nat.one_le_two_pow
  have hP : Fintype.card (Pat φ) ≤ 4 * φ.size := by
    simpa [Fintype.card_coe] using card_patFinset_le φ
  have hm : Fintype.card (QIdx φ) ≤ φ.size := by
    simpa [Fintype.card_coe] using card_qFinset_le φ
  have hpowP : 2 ^ Fintype.card (Pat φ) ≤ (2 ^ φ.size) ^ 4 := by
    calc 2 ^ Fintype.card (Pat φ) ≤ 2 ^ (φ.size * 4) := Nat.pow_le_pow_right two_pos (by omega)
      _ = (2 ^ φ.size) ^ 4 := pow_mul 2 φ.size 4
  have hpowm : 2 ^ Fintype.card (QIdx φ) ≤ 2 ^ φ.size := Nat.pow_le_pow_right two_pos hm
  have hE : Fintype.card (Ext1 φ) ≤ (2 ^ φ.size) ^ 6 := by
    rw [card_ext1_eq]
    calc 2 ^ Fintype.card (Pat φ) * 2 ^ (Fintype.card (QIdx φ) * 2)
        ≤ (2 ^ φ.size) ^ 4 * (2 ^ φ.size) ^ 2 := by
          apply Nat.mul_le_mul hpowP
          rw [pow_mul]
          exact Nat.pow_le_pow_left hpowm 2
      _ = (2 ^ φ.size) ^ 6 := by ring
  have hPT : Fintype.card (PType φ) ≤ 2 * (2 ^ φ.size) ^ 16 := by
    rw [card_ptype_eq]
    calc 2 ^ Fintype.card (Pat φ) * (Fintype.card (Ext1 φ) * (Fintype.card (Ext1 φ) * 2))
        ≤ (2 ^ φ.size) ^ 4 * ((2 ^ φ.size) ^ 6 * ((2 ^ φ.size) ^ 6 * 2)) := by gcongr
      _ = 2 * (2 ^ φ.size) ^ 16 := by ring
  have hF : Fintype.card (Finset (QIdx φ)) ≤ 2 ^ φ.size := by
    rw [Fintype.card_finset]
    exact hpowm
  have hU : (used φ I).card ≤ 4 * (2 ^ φ.size) ^ 23 := by
    calc (used φ I).card
        ≤ Fintype.card (Ext1 φ) + Fintype.card (Ext1 φ) * Fintype.card (Finset (QIdx φ)) +
            Fintype.card (Ext1 φ) * (Fintype.card (PType φ) * Fintype.card (Finset (QIdx φ))) :=
          card_used_le
      _ ≤ (2 ^ φ.size) ^ 6 + (2 ^ φ.size) ^ 6 * 2 ^ φ.size +
            (2 ^ φ.size) ^ 6 * (2 * (2 ^ φ.size) ^ 16 * 2 ^ φ.size) := by gcongr
      _ ≤ 4 * (2 ^ φ.size) ^ 23 := by
          have h1 : (2 ^ φ.size) ^ 6 ≤ (2 ^ φ.size) ^ 23 := Nat.pow_le_pow_right ht1 (by norm_num)
          have h2 : (2 ^ φ.size) ^ 7 ≤ (2 ^ φ.size) ^ 23 := Nat.pow_le_pow_right ht1 (by norm_num)
          have e1 : (2 ^ φ.size) ^ 6 * 2 ^ φ.size = (2 ^ φ.size) ^ 7 := by ring
          have e2 : (2 ^ φ.size) ^ 6 * (2 * (2 ^ φ.size) ^ 16 * 2 ^ φ.size) =
              2 * (2 ^ φ.size) ^ 23 := by ring
          rw [e1, e2]
          linarith
  have hQ1 : Fintype.card (QIdx φ) + 1 ≤ 2 ^ φ.size :=
    (Nat.succ_le_succ hm).trans Nat.lt_two_pow_self
  calc Fintype.card (Carrier φ I) ≤ (used φ I).card * 3 * (Fintype.card (QIdx φ) + 1) :=
        card_carrier_le
    _ ≤ 4 * (2 ^ φ.size) ^ 23 * 3 * 2 ^ φ.size := by gcongr
    _ = 12 * (2 ^ φ.size) ^ 24 := by ring
    _ ≤ 16 * (2 ^ φ.size) ^ 24 := by gcongr; norm_num
    _ = 2 ^ (24 * φ.size + 4) := by rw [pow_add, mul_comm 24, pow_mul]; ring
theorem carrier_nonempty (a : A) : Nonempty (Carrier φ I) :=
  ⟨⟨rep φ I (ext1 φ I a) ∅, 0, none, rep_mem_used _ _, fun _ => And.intro rfl rfl⟩⟩

end ExLoop

end SCL

end Dissertation
