import OpenProblems.AlgFinite.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Lemma `alg:lem:bijections`: local bijections

001 (*Satisfiability of the ordered algebraic fragment*), Section "Undecidability of finite
satisfiability", Lemma `alg:lem:bijections`. For binary terms `R` and `S`, the condition

  `∀v₁ |{v₂ : R(v₁, v₂)}| = |{v₂ : S(v₁, v₂)}|`

holds iff the structure has an expansion satisfying an explicit sentence of
`GRA(s, E, ¬, C, ∩, ∃)` whose auxiliary predicates have arity at most four.

The sentence `bijSent R S b bp sbp` follows the proof in the manuscript. It uses a ternary `B`
(the symbol `b`) and the quaternary right lifts `B⁺` (`bp`) and `(sB)⁺` (`sbp`):

  `∃B = R`,  `∃sB = S`,  `∃B⁺ = B = ∀B⁺`,  `∃(sB)⁺ = sB = ∀(sB)⁺`,
  `B ∩ ∃s(B⁺ ∩ ¬E⊤₄) = ⊥₃`,  `sB ∩ ∃s((sB)⁺ ∩ ¬E⊤₄) = ⊥₃`,

conjoined with `∩`. Here `⊤₄` and `⊥₃` are `top` and `bot` of the terms `T⁺` and `T` at hand.

* `holds_bijSent_iff`: the sentence holds iff `B⁺` and `(sB)⁺` are the right lifts of `B` and
  `sB`, and for each `a` the relation `B(a, ·, ·)` is the graph of a bijection from
  `{b | R(a, b)}` onto `{c | S(a, c)}` (`IsBij`).
* `exists_isBij_iff`: such graphs exist iff all these pairs of sets are equinumerous.
* `bijections`: the lemma for arbitrary structures, with cardinalities `Cardinal.mk`;
  `bijections_finite` states it with `Nat.card` for finite structures.
* `uses_bijSent`, `arity_bijSent`, `size_bijSent`: the sentence is a sentence of the fragment, of
  size `2|R| + 2|S| + 265`.

The auxiliary symbols are any symbols `b`, `bp`, `sbp` of arities 3, 4 and 4 with `bp ≠ sbp`
that do not occur in `R` or `S`. An expansion may change only these three symbols.
-/

noncomputable section

namespace OpenProblems

open Dissertation

namespace AlgFinite

open GRA GRA.Term Alg

variable {τ : Vocab} {A : Type}

/-! ### The sentence -/

/-- `T ∩ ∃s(T⁺ ∩ ¬E⊤₄) = ⊥₃` for a ternary `T` with right lift `Tp = T⁺`. Together with the lift
equations it forbids `T(a, b, c)` and `T(a, b, d)` with `c ≠ d`. -/
def funEq (T Tp : Term τ) : Term τ :=
  eqn (inter T (proj (swap (inter Tp (neg (eq (top Tp))))))) (bot T)

/-- The sentence of Lemma `alg:lem:bijections` for binary terms `R` and `S`: `b` is the ternary
`B`, and `bp` and `sbp` are the quaternary right lifts `B⁺` and `(sB)⁺`. -/
def bijSent (R S : Term τ) (b bp sbp : τ.Sym) : Term τ :=
  inter (inter (eqn (proj (atom b)) R) (eqn (proj (swap (atom b))) S))
    (inter (inter (liftEqs (atom b) (atom bp)) (liftEqs (swap (atom b)) (atom sbp)))
      (inter (funEq (atom b) (atom bp)) (funEq (swap (atom b)) (atom sbp))))

theorem arity_funEq (T Tp : Term τ) : (funEq T Tp).arity = 0 := arity_eqn _ _

theorem arity_bijSent (R S : Term τ) (b bp sbp : τ.Sym) : (bijSent R S b bp sbp).arity = 0 :=
  arity_inter_of_zero (arity_inter_of_zero (arity_eqn _ _))

/-- For each `x`, `B x` is the graph of a bijection from `{y | r x y}` onto `{z | s x z}`. -/
structure IsBij (r s : A → A → Prop) (B : A → A → A → Prop) : Prop where
  dom : ∀ x y, r x y ↔ ∃ z, B x y z
  cod : ∀ x z, s x z ↔ ∃ y, B x y z
  func : ∀ x y z z', B x y z → B x y z' → z = z'
  inj : ∀ x y y' z, B x y z → B x y' z → y = y'

/-! ### What the sentence says -/

theorem arity_funEq_left {T Tp : Term τ} (hT : T.arity = 3) (hTp : Tp.arity = 4) :
    (inter T (proj (swap (inter Tp (neg (eq (top Tp))))))).arity = 3 := by
  have hn : (neg (eq (top Tp))).arity = 4 := by
    show (top Tp).arity = 4
    rw [arity_top, hTp]
  have hp : (proj (swap (inter Tp (neg (eq (top Tp)))))).arity = 3 := by
    show (inter Tp (neg (eq (top Tp)))).arity - 1 = 3
    rw [arity_inter_of_eq (hTp.trans hn.symm), hTp]
  rw [arity_inter_of_eq (hT.trans hp.symm), hT]

theorem holds_funEq {I : τ.Interp A} {T Tp : Term τ} (hT : T.arity = 3) (hTp : Tp.arity = 4) :
    Holds I (funEq T Tp) [] ↔
      ∀ x y z, ¬ (Holds I T [x, y, z] ∧ ∃ d, Holds I Tp [x, y, d, z] ∧ d ≠ z) := by
  have h4 : (top Tp).arity = 4 := by rw [arity_top, hTp]
  have hn : (neg (eq (top Tp))).arity = 4 := h4
  have hi : (inter Tp (neg (eq (top Tp)))).arity = 4 := by
    rw [arity_inter_of_eq (hTp.trans hn.symm), hTp]
  have hp : (proj (swap (inter Tp (neg (eq (top Tp)))))).arity = 3 := by
    show (inter Tp (neg (eq (top Tp)))).arity - 1 = 3
    rw [hi]
  have hL := arity_funEq_left hT hTp
  have hB : (bot T).arity = 3 := by rw [arity_bot, hT]
  rw [funEq, holds_eqn (hL.trans hB.symm), hL, forall_length_three]
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => ?_
  have hbot : ¬ Holds I (bot T) [x, y, z] := not_holds_bot T _
  simp only [hbot, iff_false]
  rw [holds_inter_of_eq (hT.trans hp.symm),
    holds_proj_of_pos (show 1 ≤ (swap (inter Tp (neg (eq (top Tp))))).arity by
      show 1 ≤ (inter Tp (neg (eq (top Tp)))).arity
      rw [hi]; omega)]
  refine not_congr (and_congr_right fun _ => exists_congr fun d => ?_)
  simp only [List.cons_append, List.nil_append]
  have htop : Holds I (top Tp) [x, y, d, z] := holds_top Tp (by rw [hTp]; rfl)
  rw [holds_swap_four (show 2 ≤ (inter Tp (neg (eq (top Tp)))).arity by rw [hi]; omega),
    holds_inter_of_eq (hTp.trans hn.symm), holds_neg_iff (by rw [show (eq (top Tp)).arity = 4 from h4]; rfl),
    holds_eq_four (by rw [h4]; omega)]
  simp only [htop, true_and, ne_eq]

/-- **The content of the sentence.** `bijSent R S b bp sbp` holds iff `bp` and `sbp` are the right
lifts of `B` and `sB`, and the sections `B(x, ·, ·)` are graphs of bijections from the rows of `R`
onto the rows of `S`. -/
theorem holds_bijSent_iff {R S : Term τ} {b bp sbp : τ.Sym} (hR : R.arity = 2) (hS : S.arity = 2)
    (hb : τ.arity b = 3) (hbp : τ.arity bp = 4) (hsbp : τ.arity sbp = 4) {I : τ.Interp A} :
    Holds I (bijSent R S b bp sbp) [] ↔
      (∀ x y z w, Holds I (atom bp) [x, y, z, w] ↔ Holds I (atom b) [x, y, z]) ∧
      (∀ x y z w, Holds I (atom sbp) [x, y, z, w] ↔ Holds I (atom b) [x, z, y]) ∧
      IsBij (fun x y => Holds I R [x, y]) (fun x z => Holds I S [x, z])
        (fun x y z => Holds I (atom b) [x, y, z]) := by
  have hB : (atom b : Term τ).arity = 3 := hb
  have hsB : (swap (atom b) : Term τ).arity = 3 := hb
  have hBp : (atom bp : Term τ).arity = 4 := hbp
  have hsBp : (atom sbp : Term τ).arity = 4 := hsbp
  have hpB : (proj (atom b) : Term τ).arity = 2 := by
    show τ.arity b - 1 = 2
    omega
  have hpsB : (proj (swap (atom b)) : Term τ).arity = 2 := by
    show τ.arity b - 1 = 2
    omega
  have hsw : ∀ x y z, Holds I (swap (atom b)) [x, y, z] ↔ Holds I (atom b) [x, z, y] :=
    fun x y z => holds_swap_three (by rw [hB]; omega)
  have e1 : Holds I (eqn (proj (atom b)) R) [] ↔
      ∀ x y, (∃ z, Holds I (atom b) [x, y, z]) ↔ Holds I R [x, y] := by
    rw [holds_eqn (hpB.trans hR.symm), hpB, forall_length_two]
    simp only [holds_proj_of_pos (show 1 ≤ (atom b : Term τ).arity by omega), List.cons_append,
      List.nil_append]
  have e2 : Holds I (eqn (proj (swap (atom b))) S) [] ↔
      ∀ x y, (∃ z, Holds I (atom b) [x, z, y]) ↔ Holds I S [x, y] := by
    rw [holds_eqn (hpsB.trans hS.symm), hpsB, forall_length_two]
    simp only [holds_proj_of_pos (show 1 ≤ (swap (atom b) : Term τ).arity by omega),
      List.cons_append, List.nil_append, hsw]
  have e3 : Holds I (liftEqs (atom b) (atom bp)) [] ↔
      ∀ x y z w, Holds I (atom bp) [x, y, z, w] ↔ Holds I (atom b) [x, y, z] := by
    rw [holds_liftEqs (by omega) (by omega), hB, forall_length_three]
    simp only [List.cons_append, List.nil_append]
  have e4 : Holds I (liftEqs (swap (atom b)) (atom sbp)) [] ↔
      ∀ x y z w, Holds I (atom sbp) [x, y, z, w] ↔ Holds I (atom b) [x, z, y] := by
    rw [holds_liftEqs (by omega) (by omega), hsB, forall_length_three]
    simp only [List.cons_append, List.nil_append, hsw]
  have e5 := holds_funEq (I := I) hB hBp
  have e6 := holds_funEq (I := I) hsB hsBp
  simp only [hsw] at e6
  rw [bijSent,
    holds_inter_nil (arity_inter_of_zero (arity_eqn _ _))
      (arity_inter_of_zero (arity_inter_of_zero (arity_liftEqs _ _))),
    holds_inter_nil (arity_eqn _ _) (arity_eqn _ _),
    holds_inter_nil (arity_inter_of_zero (arity_liftEqs _ _)) (arity_inter_of_zero (arity_funEq _ _)),
    holds_inter_nil (arity_liftEqs _ _) (arity_liftEqs _ _),
    holds_inter_nil (arity_funEq _ _) (arity_funEq _ _), e1, e2, e3, e4, e5, e6]
  constructor
  · rintro ⟨⟨c1, c2⟩, ⟨l1, l2⟩, f1, f2⟩
    refine ⟨l1, l2, ⟨fun x y => (c1 x y).symm, fun x z => (c2 x z).symm, ?_, ?_⟩⟩
    · intro x y z z' h h'
      by_contra hne
      exact f1 x y z' ⟨h', z, (l1 x y z z').mpr h, hne⟩
    · intro x y y' z h h'
      by_contra hne
      exact f2 x z y' ⟨h', y, (l2 x z y y').mpr h, hne⟩
  · rintro ⟨l1, l2, hbij⟩
    refine ⟨⟨fun x y => (hbij.dom x y).symm, fun x z => (hbij.cod x z).symm⟩, ⟨l1, l2⟩, ?_, ?_⟩
    · rintro x y z ⟨h, d, hd, hne⟩
      exact hne (hbij.func x y d z ((l1 x y d z).mp hd) h)
    · rintro x y z ⟨h, d, hd, hne⟩
      exact hne (hbij.inj x d z y ((l2 x y d z).mp hd) h)

/-! ### Bijection graphs and equinumerous rows -/

/-- A bijection graph between the rows of `r` and `s`, when all rows are equinumerous: the graph of
a chosen bijection. If some rows are not equinumerous, it is empty. -/
def bijRel (r s : A → A → Prop) : A → A → A → Prop := fun x y z =>
  ∃ h : (∀ x, Nonempty ({y // r x y} ≃ {z // s x z})), ∃ hy : r x y, ((h x).some ⟨y, hy⟩).1 = z

theorem isBij_bijRel {r s : A → A → Prop} (h : ∀ x, Nonempty ({y // r x y} ≃ {z // s x z})) :
    IsBij r s (bijRel r s) where
  dom x y := ⟨fun hy => ⟨_, h, hy, rfl⟩, fun ⟨_, _, hy, _⟩ => hy⟩
  cod x z := by
    constructor
    · intro hz
      refine ⟨((h x).some.symm ⟨z, hz⟩).1, h, ((h x).some.symm ⟨z, hz⟩).2, ?_⟩
      simp
    · rintro ⟨y, h', hy, rfl⟩
      exact ((h' x).some ⟨y, hy⟩).2
  func x y z z' := by
    rintro ⟨h1, hy1, rfl⟩ ⟨h2, hy2, rfl⟩
    rfl
  inj x y y' z := by
    rintro ⟨h1, hy1, rfl⟩ ⟨h2, hy2, he⟩
    have he' : (h1 x).some ⟨y', hy2⟩ = (h1 x).some ⟨y, hy1⟩ := Subtype.ext he
    have := (h1 x).some.injective he'
    exact (congrArg Subtype.val this).symm

theorem nonempty_equiv_of_isBij {r s : A → A → Prop} {B : A → A → A → Prop} (hB : IsBij r s B)
    (x : A) : Nonempty ({y // r x y} ≃ {z // s x z}) := by
  let f : {y // r x y} → {z // s x z} := fun y =>
    ⟨Classical.choose ((hB.dom x y.1).mp y.2),
      (hB.cod x _).mpr ⟨y.1, Classical.choose_spec ((hB.dom x y.1).mp y.2)⟩⟩
  refine ⟨Equiv.ofBijective f ⟨fun y₁ y₂ he => ?_, fun z => ?_⟩⟩
  · have h1 := Classical.choose_spec ((hB.dom x y₁.1).mp y₁.2)
    have h2 := Classical.choose_spec ((hB.dom x y₂.1).mp y₂.2)
    have he' : Classical.choose ((hB.dom x y₁.1).mp y₁.2) =
        Classical.choose ((hB.dom x y₂.1).mp y₂.2) := congrArg Subtype.val he
    rw [he'] at h1
    exact Subtype.ext (hB.inj x _ _ _ h1 h2)
  · obtain ⟨y, hy⟩ := (hB.cod x z.1).mp z.2
    refine ⟨⟨y, (hB.dom x y).mpr ⟨z.1, hy⟩⟩, Subtype.ext ?_⟩
    exact hB.func x y _ _ (Classical.choose_spec ((hB.dom x y).mp ((hB.dom x y).mpr ⟨z.1, hy⟩))) hy

/-- Bijection graphs between the rows of `r` and `s` exist iff all rows are equinumerous. -/
theorem exists_isBij_iff (r s : A → A → Prop) :
    (∃ B, IsBij r s B) ↔ ∀ x, Nonempty ({y // r x y} ≃ {z // s x z}) :=
  ⟨fun ⟨_, hB⟩ x => nonempty_equiv_of_isBij hB x, fun h => ⟨bijRel r s, isBij_bijRel h⟩⟩

/-! ### The lemma -/

/-- The expansion of `I` by the ternary relation `B` (on `b`) and its right lifts `B⁺` (on `bp`)
and `(sB)⁺` (on `sbp`). -/
def expandBij (I : τ.Interp A) (b bp sbp : τ.Sym) (B : A → A → A → Prop) : τ.Interp A :=
  setSym (setSym (setSym I b (fun l => ∃ x y z, l = [x, y, z] ∧ B x y z)) bp
    (fun l => ∃ x y z w, l = [x, y, z, w] ∧ B x y z)) sbp
    (fun l => ∃ x y z w, l = [x, y, z, w] ∧ B x z y)

theorem expandBij_of_ne {I : τ.Interp A} {b bp sbp c : τ.Sym} {B : A → A → A → Prop}
    (h1 : c ≠ b) (h2 : c ≠ bp) (h3 : c ≠ sbp) : expandBij I b bp sbp B c = I c := by
  rw [expandBij, setSym_of_ne h3, setSym_of_ne h2, setSym_of_ne h1]

theorem holds_expandBij_b {I : τ.Interp A} {b bp sbp : τ.Sym} {B : A → A → A → Prop}
    (hb : τ.arity b = 3) (h1 : b ≠ bp) (h2 : b ≠ sbp) (x y z : A) :
    Holds (expandBij I b bp sbp B) (atom b) [x, y, z] ↔ B x y z := by
  have e : expandBij I b bp sbp B b =
      setSym I b (fun l => ∃ x y z, l = [x, y, z] ∧ B x y z) b := by
    rw [expandBij, setSym_of_ne h2, setSym_of_ne h1]
  rw [holds_atom_congr e, holds_setSym_self]
  simp [hb]

theorem holds_expandBij_bp {I : τ.Interp A} {b bp sbp : τ.Sym} {B : A → A → A → Prop}
    (hbp : τ.arity bp = 4) (h : bp ≠ sbp) (x y z w : A) :
    Holds (expandBij I b bp sbp B) (atom bp) [x, y, z, w] ↔ B x y z := by
  have e : expandBij I b bp sbp B bp =
      setSym (setSym I b (fun l => ∃ x y z, l = [x, y, z] ∧ B x y z)) bp
        (fun l => ∃ x y z w, l = [x, y, z, w] ∧ B x y z) bp := by
    rw [expandBij, setSym_of_ne h]
  rw [holds_atom_congr e, holds_setSym_self]
  simp [hbp]

theorem holds_expandBij_sbp {I : τ.Interp A} {b bp sbp : τ.Sym} {B : A → A → A → Prop}
    (hsbp : τ.arity sbp = 4) (x y z w : A) :
    Holds (expandBij I b bp sbp B) (atom sbp) [x, y, z, w] ↔ B x z y := by
  rw [expandBij, holds_setSym_self]
  simp [hsbp]

/-- **Lemma `alg:lem:bijections` (local bijections).** Let `R` and `S` be binary terms, and let
`b`, `bp`, `sbp` be symbols of arities 3, 4 and 4, with `bp ≠ sbp`, none of which occurs in `R` or
`S`. A structure `I` satisfies `∀v₁ |{v₂ : R(v₁, v₂)}| = |{v₂ : S(v₁, v₂)}|` iff it has an
expansion `J`, changing only `b`, `bp` and `sbp`, that satisfies `bijSent R S b bp sbp`. The
cardinalities are cardinal numbers; the structure may be infinite. -/
theorem bijections {R S : Term τ} {b bp sbp : τ.Sym} (hR : R.arity = 2) (hS : S.arity = 2)
    (hb : τ.arity b = 3) (hbp : τ.arity bp = 4) (hsbp : τ.arity sbp = 4) (hne : bp ≠ sbp)
    (hRf : SymsIn (fun c => c ≠ b ∧ c ≠ bp ∧ c ≠ sbp) R)
    (hSf : SymsIn (fun c => c ≠ b ∧ c ≠ bp ∧ c ≠ sbp) S) (I : τ.Interp A) :
    (∀ x, Cardinal.mk {y // Holds I R [x, y]} = Cardinal.mk {z // Holds I S [x, z]}) ↔
      ∃ J : τ.Interp A, (∀ c, c ≠ b → c ≠ bp → c ≠ sbp → J c = I c) ∧
        Holds J (bijSent R S b bp sbp) [] := by
  have hb1 : b ≠ bp := fun h => by rw [h] at hb; omega
  have hb2 : b ≠ sbp := fun h => by rw [h] at hb; omega
  have frame : ∀ J : τ.Interp A, (∀ c, c ≠ b → c ≠ bp → c ≠ sbp → J c = I c) →
      (∀ x y, Holds J R [x, y] ↔ Holds I R [x, y]) ∧
        (∀ x y, Holds J S [x, y] ↔ Holds I S [x, y]) := by
    intro J hJ
    have h : ∀ c, (c ≠ b ∧ c ≠ bp ∧ c ≠ sbp) → J c = I c :=
      fun c hc => hJ c hc.1 hc.2.1 hc.2.2
    exact ⟨fun x y => holds_congr h R hRf [x, y], fun x y => holds_congr h S hSf [x, y]⟩
  constructor
  · intro hcard
    obtain ⟨B, hB⟩ := (exists_isBij_iff _ _).mpr fun x => Cardinal.eq.mp (hcard x)
    have hJ : ∀ c, c ≠ b → c ≠ bp → c ≠ sbp → expandBij I b bp sbp B c = I c :=
      fun c h1 h2 h3 => expandBij_of_ne h1 h2 h3
    obtain ⟨fR, fS⟩ := frame _ hJ
    refine ⟨expandBij I b bp sbp B, hJ, ?_⟩
    rw [holds_bijSent_iff hR hS hb hbp hsbp]
    refine ⟨fun x y z w => by rw [holds_expandBij_bp hbp hne, holds_expandBij_b hb hb1 hb2],
      fun x y z w => by rw [holds_expandBij_sbp hsbp, holds_expandBij_b hb hb1 hb2], ?_⟩
    simp only [fR, fS, holds_expandBij_b hb hb1 hb2]
    exact hB
  · rintro ⟨J, hJ, hsent⟩
    obtain ⟨fR, fS⟩ := frame J hJ
    rw [holds_bijSent_iff hR hS hb hbp hsbp] at hsent
    have heq := (exists_isBij_iff _ _).mp ⟨_, hsent.2.2⟩
    intro x
    obtain ⟨e⟩ := heq x
    exact Cardinal.eq.mpr ⟨((Equiv.subtypeEquivRight fun y => (fR x y).symm).trans e).trans
      (Equiv.subtypeEquivRight fun z => fS x z)⟩

/-- Lemma `alg:lem:bijections` for finite structures, with `Nat.card`. -/
theorem bijections_finite [Finite A] {R S : Term τ} {b bp sbp : τ.Sym} (hR : R.arity = 2)
    (hS : S.arity = 2) (hb : τ.arity b = 3) (hbp : τ.arity bp = 4) (hsbp : τ.arity sbp = 4)
    (hne : bp ≠ sbp) (hRf : SymsIn (fun c => c ≠ b ∧ c ≠ bp ∧ c ≠ sbp) R)
    (hSf : SymsIn (fun c => c ≠ b ∧ c ≠ bp ∧ c ≠ sbp) S) (I : τ.Interp A) :
    (∀ x, Nat.card {y // Holds I R [x, y]} = Nat.card {z // Holds I S [x, z]}) ↔
      ∃ J : τ.Interp A, (∀ c, c ≠ b → c ≠ bp → c ≠ sbp → J c = I c) ∧
        Holds J (bijSent R S b bp sbp) [] := by
  rw [← bijections hR hS hb hbp hsbp hne hRf hSf I]
  exact forall_congr' fun x => Finite.card_eq.trans Cardinal.eq.symm

/-! ### The fragment and the size -/

theorem algOps_s : algOps .s := Or.inl rfl

theorem algOps_E : algOps .E := Or.inr (Or.inl rfl)

theorem algOps_neg : algOps .neg := Or.inr (Or.inr (Or.inl rfl))

theorem algOps_inter : algOps .inter := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem algOps_ex : algOps .ex := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem uses_top {X : Term τ} (h : X.Uses algOps) : (top X).Uses algOps :=
  uses_union algOps_neg algOps_inter h ⟨algOps_neg, h⟩

theorem uses_bot {X : Term τ} (h : X.Uses algOps) : (bot X).Uses algOps :=
  ⟨algOps_inter, h, algOps_neg, h⟩

theorem uses_all {X : Term τ} (h : X.Uses algOps) : (Term.all X).Uses algOps :=
  ⟨algOps_neg, algOps_ex, algOps_neg, h⟩

theorem uses_eqn' {T S : Term τ} (hT : T.Uses algOps) (hS : S.Uses algOps) :
    (eqn T S).Uses algOps :=
  uses_eqn algOps_neg algOps_inter algOps_ex hT hS

theorem uses_liftEqs {T Tp : Term τ} (hT : T.Uses algOps) (hTp : Tp.Uses algOps) :
    (liftEqs T Tp).Uses algOps :=
  ⟨algOps_inter, uses_eqn' ⟨algOps_ex, hTp⟩ hT, uses_eqn' hT (uses_all hTp)⟩

theorem uses_funEq {T Tp : Term τ} (hT : T.Uses algOps) (hTp : Tp.Uses algOps) :
    (funEq T Tp).Uses algOps :=
  uses_eqn' ⟨algOps_inter, hT, algOps_ex, algOps_s, algOps_inter, hTp, algOps_neg, algOps_E,
    uses_top hTp⟩ (uses_bot hT)

/-- The sentence of Lemma `alg:lem:bijections` is a sentence of `GRA(s, E, ¬, C, ∩, ∃)`. -/
theorem uses_bijSent {R S : Term τ} (hR : R.Uses algOps) (hS : S.Uses algOps)
    (b bp sbp : τ.Sym) : (bijSent R S b bp sbp).Uses algOps :=
  ⟨algOps_inter,
    ⟨algOps_inter, uses_eqn' ⟨algOps_ex, trivial⟩ hR, uses_eqn' ⟨algOps_ex, algOps_s, trivial⟩ hS⟩,
    ⟨algOps_inter,
      ⟨algOps_inter, uses_liftEqs trivial trivial, uses_liftEqs ⟨algOps_s, trivial⟩ trivial⟩,
      ⟨algOps_inter, uses_funEq trivial trivial, uses_funEq ⟨algOps_s, trivial⟩ trivial⟩⟩⟩

theorem size_liftEqs (T Tp : Term τ) :
    (liftEqs T Tp).size = 4 * T.size + 4 * Tp.size + 3 * (Tp.arity - 1) + 3 * T.arity + 25 := by
  rw [liftEqs]
  simp only [size, size_eqn, Term.all]
  show _ + 3 * (Tp.arity - 1) + _ + _ + 1 = _
  omega

theorem size_funEq {T Tp : Term τ} (hT : T.arity = 3) (hTp : Tp.arity = 4) :
    (funEq T Tp).size = 6 * T.size + 6 * Tp.size + 43 := by
  rw [funEq, size_eqn, arity_funEq_left hT hTp, size_bot]
  simp only [size, size_top]
  omega

/-- The size of the sentence of Lemma `alg:lem:bijections`. -/
theorem size_bijSent (R S : Term τ) {b bp sbp : τ.Sym} (hb : τ.arity b = 3)
    (hbp : τ.arity bp = 4) (hsbp : τ.arity sbp = 4) :
    (bijSent R S b bp sbp).size = 2 * R.size + 2 * S.size + 265 := by
  have hB : (atom b : Term τ).arity = 3 := hb
  have hsB : (swap (atom b) : Term τ).arity = 3 := hb
  have hBp : (atom bp : Term τ).arity = 4 := hbp
  have hsBp : (atom sbp : Term τ).arity = 4 := hsbp
  have hpB : (proj (atom b) : Term τ).arity = 2 := by
    show τ.arity b - 1 = 2
    omega
  have hpsB : (proj (swap (atom b)) : Term τ).arity = 2 := by
    show τ.arity b - 1 = 2
    omega
  rw [bijSent]
  simp only [size]
  rw [size_eqn, size_eqn, size_liftEqs, size_liftEqs, size_funEq hB hBp, size_funEq hsB hsBp,
    hpB, hpsB, hB, hsB, hBp, hsBp]
  simp only [size]
  omega

end AlgFinite

end OpenProblems
