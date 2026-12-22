import OpenProblems.NoCyclic.Translate
import OpenProblems.NoCyclic.Monadic
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# 002: Lemma `rot:lem:eq`, models of the translation

002 (`GRA-Without-Cyclic-Permutation`), Section "The upper bound", Lemma `rot:lem:eq`: the chain
definitions and the assertion of the final bit are equisatisfiable with the translation
`transl d`, and a model of the translation yields a model of the definitions on a subset of its
domain.

* `forward_model`: from a model of the definitions, a model of the translation on the same domain.
  Each type of multiplicity `h` gets exactly `min(h, q)` colours (`exists_colouring`: per type the
  colouring is injective or onto all `q` colours). A type missing a colour has at most one element
  of each colour, so the witness condition holds.
* `backward_model`: from a model of the translation, a model of the definitions on the subset that
  keeps every element of a full type and one element of each realized colour of every other type.
  The chains without `e` survive the restriction (`relAt_restrict`); a projection that loses its
  witness finds a replacement by the witness condition.
* Both directions treat the chains starting at `e` by `chain_sim_transfer`: with `e` read as `∼` the
  chain is the pullback of the chain on the set `D` of realized pairs (type, colour)
  (`chain_pullback`), and on `D` it agrees with the chain on the target domain with `e` read as
  equality, since the counts of each type agree up to `q` (`chain_ef`, `count_agree`).
-/

namespace OpenProblems

open Dissertation GRA

namespace NoCyclic

open Term

variable {τ : Vocab}

/-! ### General facts -/

theorem Chain.rel_start_ne {A : Type} (c : Chain τ) (hc : c.start ≠ .diag) (I : τ.Interp A)
    (E E' : A → A → Prop) (ν : ℕ → List A → Prop) : c.rel I E ν = c.rel I E' ν := by
  unfold Chain.rel
  have : c.start.rel I E = c.start.rel I E' := by
    cases h : c.start with
    | diag => exact absurd h hc
    | sym R => rfl
    | empty k => rfl
    | full k => rfl
  rw [this]

theorem Sats.isRel {A : Type} {I : τ.Interp A} {E : A → A → Prop} {ν : ℕ → List A → Prop}
    {d : List (Chain τ)} (h : Sats I E ν d) {u : ℕ} (hu : u < d.length) :
    IsRel (outAr d u) (ν u) := by
  rw [h u hu, outAr, List.getD_eq_getElem _ _ hu]
  exact Chain.isRel_rel I E ν _

theorem iff_of_small {X : Type} {k : ℕ} (hk : k ≤ 1) {H H' : List X → Prop} (hH : IsRel k H)
    (hH' : IsRel k H') (h1 : ∀ x, H [x] ↔ H' [x]) (h0 : H [] ↔ H' []) : ∀ l, H l ↔ H' l := by
  intro l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact h0
  · exact h1 x
  · constructor
    · intro h
      have := hH _ h
      simp only [List.length_cons] at this
      omega
    · intro h
      have := hH' _ h
      simp only [List.length_cons] at this
      omega

theorem holds_atom_comp {X Y : Type} {σ : Vocab} (f : X → Y) (IY : σ.Interp Y) (R : σ.Sym)
    (l : List X) :
    Holds (fun R v => IY R (f ∘ v)) (atom R) l ↔ Holds IY (atom R) (l.map f) := by
  simp only [Holds]
  constructor
  · rintro ⟨h, hR⟩
    refine ⟨by simpa using h, ?_⟩
    convert hR using 1
    funext i
    simp [List.get_eq_getElem]
  · rintro ⟨h, hR⟩
    refine ⟨by simpa using h, ?_⟩
    convert hR using 1
    funext i
    simp [List.get_eq_getElem]

/-- A step commutes with a map `f` on the elements, provided the named tests are pulled back and a
projection finds its witnesses in the image. -/
theorem Step.rel_map_gen {X Y : Type} (f : X → Y) (νX : ℕ → List X → Prop)
    (νY : ℕ → List Y → Prop) (st : Step)
    (hst : ∀ u ∈ st.names, (∀ x, νX u [x] ↔ νY u [f x]) ∧ (νX u [] ↔ νY u []))
    (k : ℕ) {HX : List X → Prop} {HY : List Y → Prop} (hH : ∀ l, HX l ↔ HY (l.map f))
    (hex : st = .ex → 1 ≤ k → ∀ l : List X, (∃ b, HY (l.map f ++ [b])) →
      ∃ a, HY (l.map f ++ [f a])) :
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
    split_ifs with hk
    · constructor
      · rintro ⟨a, ha⟩
        exact ⟨f a, by simpa using (hH _).mp ha⟩
      · intro hb
        obtain ⟨a, ha⟩ := hex rfl hk l hb
        exact ⟨a, (hH _).mpr (by simpa using ha)⟩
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

/-- **Restriction.** A chain not starting at `e`, restricted along `g`, provided the named tests
are pulled back and every projection finds its witnesses in the image of `g`. -/
theorem relAt_restrict {X Z : Type} (c : Chain τ) (hc : c.start ≠ .diag) (IX : τ.Interp X)
    (EX : X → X → Prop) (νX : ℕ → List X → Prop) (νZ : ℕ → List Z → Prop) (g : Z → X)
    (hν : ∀ st ∈ c.steps, ∀ u ∈ st.names, (∀ z, νZ u [z] ↔ νX u [g z]) ∧ (νZ u [] ↔ νX u []))
    (hex : ∀ j (hj : j < c.steps.length), c.steps[j] = .ex → 1 ≤ c.arAt j → ∀ l : List Z,
      (∃ b, c.relAt IX EX νX j (l.map g ++ [b])) → ∃ a, c.relAt IX EX νX j (l.map g ++ [g a])) :
    ∀ j ≤ c.steps.length, ∀ l : List Z,
      c.relAt (fun R v => IX R (g ∘ v)) Eq νZ j l ↔ c.relAt IX EX νX j (l.map g) := by
  intro j
  induction j with
  | zero =>
    intro _ l
    rw [Chain.relAt_zero, Chain.relAt_zero]
    cases h : c.start with
    | diag => exact absurd h hc
    | sym R => exact holds_atom_comp g IX R l
    | empty k => exact Iff.rfl
    | full k => simp only [Start.rel, List.length_map]
  | succ j ih =>
    intro hj l
    have hj' : j < c.steps.length := by omega
    rw [Chain.relAt_succ _ _ _ _ hj', Chain.relAt_succ _ _ _ _ hj']
    exact Step.rel_map_gen g νZ νX _ (hν _ (List.getElem_mem hj')) _ (ih (by omega))
      (fun he hk l' hb => hex j hj' he hk l' hb) l

/-! ### Counting and colouring -/

/-- The counts of each type agree up to `q` along a type-preserving surjection which, on every
type, is injective or reaches at least `q` elements. -/
theorem count_agree {X D T : Type} (κ : X → D) (hκ : Function.Surjective κ) (tX : X → T)
    (tD : D → T) (ht : ∀ x, tD (κ x) = tX x) (q : ℕ)
    (hcase : ∀ t, Set.InjOn κ {x | tX x = t} ∨ (q : ℕ∞) ≤ {p | tD p = t}.encard) :
    ∀ t, ∀ j ≤ q, ((j : ℕ∞) ≤ {x | tX x = t}.encard ↔ (j : ℕ∞) ≤ {p | tD p = t}.encard) := by
  intro t j hj
  have himg : {p | tD p = t} = κ '' {x | tX x = t} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hp
      obtain ⟨x, rfl⟩ := hκ p
      exact ⟨x, by rw [← ht x]; exact hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [ht x]
      exact hx
  rcases hcase t with hinj | hq
  · rw [himg, hinj.encard_image]
  · have hle : {p | tD p = t}.encard ≤ {x | tX x = t}.encard := by
      rw [himg]
      exact Set.encard_image_le _ _
    have hjq : (j : ℕ∞) ≤ q := by exact_mod_cast hj
    constructor
    · intro _
      exact le_trans hjq hq
    · intro _
      exact le_trans hjq (le_trans hq hle)

theorem exists_colour_one {X T : Type} (tX : X → T) (q : ℕ) (hq : 1 ≤ q) (t : T) :
    ∃ g : X → ℕ, (∀ x, g x < q) ∧
      (Set.InjOn g {x | tX x = t} ∨ ∀ c < q, ∃ x, tX x = t ∧ g x = c) := by
  classical
  have hlt : ∀ (f : {x // tX x = t} → Fin q) x,
      (if h : tX x = t then (f ⟨x, h⟩ : ℕ) else 0) < q := by
    intro f x
    by_cases h : tX x = t
    · rw [dite_eq_left h]
      exact (f ⟨x, h⟩).isLt
    · rw [dite_eq_right h]
      omega
  rcases Function.Embedding.total {x // tX x = t} (Fin q) with he | he
  · obtain ⟨e⟩ := he
    obtain ⟨f, hf⟩ : ∃ f : {x // tX x = t} → Fin q, Function.Injective f := ⟨e, e.injective⟩
    refine ⟨fun x => if h : tX x = t then (f ⟨x, h⟩ : ℕ) else 0, hlt f, Or.inl ?_⟩
    intro x hx x' hx' he
    simp only [Set.mem_ofPred_eq] at hx hx'
    simp only at he
    rw [dite_eq_left hx, dite_eq_left hx'] at he
    have := hf (Fin.ext he)
    exact congrArg Subtype.val this
  · obtain ⟨e⟩ := he
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    obtain ⟨f, hf⟩ : ∃ f : {x // tX x = t} → Fin q, Function.Surjective f :=
      ⟨Function.invFun e, Function.invFun_surjective e.injective⟩
    refine ⟨fun x => if h : tX x = t then (f ⟨x, h⟩ : ℕ) else 0, hlt f, Or.inr ?_⟩
    intro c hc
    obtain ⟨s, hs'⟩ := hf ⟨c, hc⟩
    refine ⟨s.1, s.2, ?_⟩
    simp only
    rw [dite_eq_left s.2]
    rw [show (⟨s.1, s.2⟩ : {x // tX x = t}) = s from rfl, hs']

/-- **Colouring.** Every element gets one of `q` colours; on each type the colouring is injective
or uses all `q` colours. Thus a type of multiplicity `h` gets exactly `min(h, q)` colours. -/
theorem exists_colouring {X T : Type} (tX : X → T) (q : ℕ) (hq : 1 ≤ q) :
    ∃ col : X → ℕ, (∀ x, col x < q) ∧
      ∀ t, Set.InjOn col {x | tX x = t} ∨ ∀ c < q, ∃ x, tX x = t ∧ col x = c := by
  choose g hg using exists_colour_one tX q hq
  refine ⟨fun x => g (tX x) x, fun x => (hg (tX x)).1 x, fun t => ?_⟩
  rcases (hg t).2 with hinj | hsurj
  · left
    intro x hx x' hx' he
    have hx1 : tX x = t := hx
    have hx2 : tX x' = t := hx'
    simp only at he
    rw [hx1, hx2] at he
    exact hinj hx hx' he
  · right
    intro c hc
    obtain ⟨x, hx, hgx⟩ := hsurj c hc
    refine ⟨x, hx, ?_⟩
    simp only
    rw [hx]
    exact hgx

/-! ### The chains starting at `e` -/

/-- The type of an element: the names in `U` it satisfies. -/
def tpOf (U : List ℕ) {X : Type} (ν : ℕ → List X → Prop) (x : X) : ℕ → Prop :=
  fun u => u ∈ U ∧ ν u [x]

/-- `x ∼ x'`: the same type and the same colour. -/
def simOf (U : List ℕ) {X : Type} (ν : ℕ → List X → Prop) (col : X → ℕ) (x x' : X) : Prop :=
  tpOf U ν x = tpOf U ν x' ∧ col x = col x'

theorem encard_ge_of_colours {X D : Type} (q : ℕ) (κ : X → D) (tD : D → ℕ → Prop)
    (colX : X → ℕ) (tpX : X → ℕ → Prop) (hκ : ∀ x x', κ x = κ x' → colX x = colX x')
    (ht : ∀ x, tD (κ x) = tpX x) (t : ℕ → Prop) (hs : ∀ c < q, ∃ x, tpX x = t ∧ colX x = c) :
    (q : ℕ∞) ≤ {p | tD p = t}.encard := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp
  classical
  let x : ℕ → X := fun c => if h : c < q then (hs c h).choose else (hs 0 hq0).choose
  have hx : ∀ c < q, tpX (x c) = t ∧ colX (x c) = c := by
    intro c hc
    simp only [x, dite_eq_left hc]
    exact (hs c hc).choose_spec
  have hset : {c : ℕ | c < q} = ↑(Finset.range q) := by
    ext c
    simp
  have h1 : ({c : ℕ | c < q}).encard = q := by
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  rw [← h1]
  apply Set.encard_le_encard_of_injOn (f := fun c => κ (x c))
  · intro c hc
    simp only [Set.mem_ofPred_eq]
    rw [ht]
    exact (hx c hc).1
  · intro c hc c' hc' he
    have := hκ _ _ he
    rw [(hx c hc).2, (hx c' hc').2] at this
    exact this

/-- **Chains starting at `e`.** Read `e` as `∼` on `X` and as equality on `Z`, and let `g : Z → X`
pull back the named tests, reach every pair (type, colour) realized in `X`, and on every type be
injective on pairs unless the type has all `q` colours. Then a chain starting at `e` with fewer
than `q` projections gives the same values on `Z` as on `X` along `g`. -/
theorem chain_sim_transfer {X Z : Type} (c : Chain τ) (hc : c.start = .diag) {q : ℕ}
    (hq : numEx c.steps < q) (U : List ℕ) (IX : τ.Interp X) (νX : ℕ → List X → Prop)
    (colX : X → ℕ) (IZ : τ.Interp Z) (νZ : ℕ → List Z → Prop) (g : Z → X)
    (hU : ∀ st ∈ c.steps, ∀ u ∈ st.names, ∀ x, νX u [x] → u ∈ U)
    (hν : ∀ st ∈ c.steps, ∀ u ∈ st.names, (∀ z, νZ u [z] ↔ νX u [g z]) ∧ (νZ u [] ↔ νX u []))
    (hsurj : ∀ x, ∃ z, tpOf U νX (g z) = tpOf U νX x ∧ colX (g z) = colX x)
    (hcase : ∀ t, Set.InjOn (fun z => (tpOf U νX (g z), colX (g z))) {z | tpOf U νX (g z) = t} ∨
      ∀ c < q, ∃ x, tpOf U νX x = t ∧ colX x = c) :
    (∀ z, c.rel IZ Eq νZ [z] ↔ c.rel IX (simOf U νX colX) νX [g z]) ∧
      (c.rel IZ Eq νZ [] ↔ c.rel IX (simOf U νX colX) νX []) := by
  classical
  let key : X → (ℕ → Prop) × ℕ := fun x => (tpOf U νX x, colX x)
  let D := {p : (ℕ → Prop) × ℕ // ∃ x, key x = p}
  let κ : X → D := fun x => ⟨key x, x, rfl⟩
  have hκ : Function.Surjective κ := by
    rintro ⟨p, x, rfl⟩
    exact ⟨x, rfl⟩
  let νD : ℕ → List D → Prop := fun u l => (∃ p : D, l = [p] ∧ p.1.1 u) ∨ (l = [] ∧ νX u [])
  have hνD1 : ∀ u (p : D), νD u [p] ↔ p.1.1 u := by
    intro u p
    simp only [νD, List.cons.injEq, and_true, List.cons_ne_nil, false_and, or_false]
    constructor
    · rintro ⟨p', rfl, h⟩
      exact h
    · intro h
      exact ⟨p, rfl, h⟩
  have hνD0 : ∀ u, νD u [] ↔ νX u [] := by
    intro u
    simp [νD]
  have htype : ∀ st ∈ c.steps, ∀ u ∈ st.names, ∀ x, νX u [x] ↔ tpOf U νX x u := by
    intro st hst u hu x
    constructor
    · intro h
      exact ⟨hU st hst u hu x h, h⟩
    · intro h
      exact h.2
  let ID : τ.Interp D := fun _ _ => True
  have hpb := chain_pullback κ νX νD hκ IX ID (simOf U νX colX) (by
      intro x x'
      show (tpOf U νX x = tpOf U νX x' ∧ colX x = colX x') ↔ κ x = κ x'
      constructor
      · rintro ⟨h1, h2⟩
        apply Subtype.ext
        show key x = key x'
        simp only [key, h1, h2]
      · intro h
        have h' : key x = key x' := congrArg Subtype.val h
        simp only [key, Prod.mk.injEq] at h'
        exact h') c hc (by
      intro st hst u hu
      refine ⟨fun x => ?_, (hνD0 u).symm⟩
      rw [hνD1]
      exact htype st hst u hu x)
  have hef := chain_ef (tX := fun z => tpOf U νX (g z)) (tY := fun p : D => p.1.1) IZ ID νZ νD c
    hc (by
      intro st hst u hu
      refine ⟨fun z p hzp => ?_, ?_⟩
      · rw [(hν st hst u hu).1 z, hνD1, htype st hst u hu (g z)]
        exact Iff.of_eq (congrFun hzp u)
      · rw [(hν st hst u hu).2, hνD0]) hq (by
      apply count_agree (fun z => κ (g z)) _ (fun z => tpOf U νX (g z)) (fun p : D => p.1.1)
        (fun z => rfl) q
      · intro t
        rcases hcase t with hinj | hs
        · left
          intro z hz z' hz' he
          exact hinj hz hz' (congrArg Subtype.val he)
        · right
          exact encard_ge_of_colours q κ (fun p : D => p.1.1) colX (tpOf U νX)
            (fun x x' he => congrArg Prod.snd (congrArg Subtype.val he)) (fun x => rfl) t hs
      · rintro ⟨p, x, rfl⟩
        obtain ⟨z, hz1, hz2⟩ := hsurj x
        refine ⟨z, ?_⟩
        apply Subtype.ext
        show key (g z) = key x
        simp only [key, hz1, hz2])
  refine ⟨fun z => ?_, ?_⟩
  · rw [hef.1 z (κ (g z)) rfl]
    exact (hpb [g z]).symm
  · rw [hef.2]
    exact (hpb []).symm

/-! ### From a model of the definitions to a model of the translation -/

section Forward

variable (d : List (Chain τ)) {A : Type}

/-- The interpretation of the extended vocabulary given by relations on lists. -/
def ofRel (P : XSym τ → List A → Prop) : (xvoc τ).Interp A := fun S v => P S (List.ofFn v)

theorem holds_ofRel (P : XSym τ → List A → Prop) (S : XSym τ) (l : List A) :
    Holds (ofRel P) (atom S) l ↔ l.length = S.ar ∧ P S l := by
  constructor
  · rintro ⟨h, hP⟩
    refine ⟨h, ?_⟩
    have e := GRA.ofFn_get_cast h
    unfold ofRel at hP
    rwa [e] at hP
  · rintro ⟨h, hP⟩
    refine ⟨h, ?_⟩
    have e := GRA.ofFn_get_cast h
    exact (congrArg (P S) e).mpr hP

/-- The relations of the model of the translation built from a model of the definitions. -/
def fwdRel (I : τ.Interp A) (E : A → A → Prop) (ν : ℕ → List A → Prop) (col : A → ℕ) :
    XSym τ → List A → Prop
  | .inp R, l => Holds I (atom R) l
  | .nm i j _, l => (ch d i).relAt I E ν j l
  | .pl i j _, l => ∃ x a, l = x ++ [a] ∧ (ch d i).relAt I E ν j x
  | .lab c, l => ∃ a, l = [a] ∧ col a = c
  | .top _, _ => True

variable (I : τ.Interp A) (E : A → A → Prop) (ν : ℕ → List A → Prop) (col : A → ℕ)

theorem fwd_nmT (i j : ℕ) :
    Holds (ofRel (fwdRel d I E ν col)) (nmT d i j) = (ch d i).relAt I E ν j := by
  funext l
  apply propext
  rw [nmT, holds_ofRel]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨Chain.isRel_relAt I E ν _ j l h, h⟩

theorem fwd_plT (i j : ℕ) (l : List A) :
    Holds (ofRel (fwdRel d I E ν col)) (plT d i j) l ↔
      ∃ x a, l = x ++ [a] ∧ Holds (ofRel (fwdRel d I E ν col)) (nmT d i j) x := by
  rw [plT, holds_ofRel, fwd_nmT]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨x, a, rfl, hx⟩
    refine ⟨?_, x, a, rfl, hx⟩
    have := Chain.isRel_relAt I E ν _ j x hx
    simp only [List.length_append, List.length_singleton, this]
    rfl

theorem fwd_labJ (c : ℕ) (a : A) : labJ (ofRel (fwdRel d I E ν col)) c a ↔ col a = c := by
  rw [labJ, labT, holds_ofRel]
  constructor
  · rintro ⟨-, a', he, h⟩
    simp only [List.cons.injEq, and_true] at he
    rw [he]
    exact h
  · intro h
    exact ⟨rfl, a, rfl, h⟩

theorem fwd_inp (R : τ.Sym) :
    Holds (inpJ (ofRel (fwdRel d I E ν col))) (atom R) = Holds I (atom R) := by
  funext l
  apply propext
  show Holds (ofRel (fwdRel d I E ν col)) (atom (XSym.inp R)) l ↔ _
  rw [holds_ofRel]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨holds_length _ h, h⟩

theorem fwd_nuJ (u : ℕ) : nuJ d (ofRel (fwdRel d I E ν col)) u = (ch d u).rel I E ν := by
  funext l
  rw [nuJ, outT, fwd_nmT, len, Chain.relAt_length]

end Forward

/-- **Lemma `rot:lem:eq`, forward direction.** A model of the chain definitions in which the
final bit is true expands, on the same domain, to a model of the translation. -/
theorem forward_model (d : List (Chain τ)) (hwf : WF d) (hne : d ≠ [])
    (h0 : outAr d (d.length - 1) = 0) {A : Type} (I : τ.Interp A) (ν : ℕ → List A → Prop) (hs : Sats I Eq ν d)
    (hfin : ν (d.length - 1) []) : ∃ J : (xvoc τ).Interp A, Holds J (transl d) [] := by
  have hq : 1 ≤ qOf d := Nat.le_add_left 1 _
  obtain ⟨col, hlt, hcol⟩ := exists_colouring (tpOf (unames d) ν) (qOf d) hq
  have hnames : ∀ u < d.length, ∀ st ∈ (ch d u).steps, ∀ u' ∈ st.names, u' < u := by
    intro u hu st hst u' hu'
    rw [ch_eq d hu] at hst
    exact WF.names_lt hwf u hu st hst u' hu'
  have hUn : ∀ u' < d.length, ∀ x, ν u' [x] → u' ∈ unames d := by
    intro u' hu' x hx
    have := hs.isRel hu' _ hx
    exact (mem_unames d).mpr ⟨hu', by simpa using this.symm⟩
  -- the chains, with `e` read as `∼`, give the true values
  have hrel : ∀ u < d.length, (ch d u).rel I (simOf (unames d) ν col) ν = ν u := by
    intro u hu
    by_cases hc : (ch d u).start = .diag
    · have hlen : numEx (ch d u).steps < qOf d := by
        have h1 := numEx_le_length (ch d u).steps
        have h2 : (ch d u).steps.length ≤ maxLen d := by
          rw [ch_eq d hu, maxLen]
          exact Ord.le_foldr_max (List.mem_map.mpr ⟨d[u], List.getElem_mem hu, rfl⟩)
        simp only [qOf]
        omega
      have ht := chain_sim_transfer (ch d u) hc hlen (unames d) I ν col I ν id
        (fun st hst u' hu' x hx => hUn u' (by have := hnames u hu st hst u' hu'; omega) x hx)
        (fun _ _ _ _ => ⟨fun _ => Iff.rfl, Iff.rfl⟩)
        (fun x => ⟨x, rfl, rfl⟩)
        (by
          intro t
          rcases hcol t with hinj | hs'
          · left
            intro z hz z' hz' he
            exact hinj hz hz' (congrArg Prod.snd he)
          · right
            exact hs')
      have hsu : ν u = (ch d u).rel I Eq ν := by rw [hs u hu, ch_eq d hu]
      have hk : (ch d u).ar ≤ 1 := by
        obtain ⟨_, h1, _⟩ := hwf u hu
        rw [ch_eq d hu]
        exact h1
      funext l
      apply propext
      refine iff_of_small hk (Chain.isRel_rel I _ ν _) ?_ ?_ ?_ l
      · rw [hsu]; exact Chain.isRel_rel I Eq ν _
      · intro x
        rw [hsu]
        exact (ht.1 x).symm
      · rw [hsu]
        exact ht.2.symm
    · rw [Chain.rel_start_ne _ hc I _ Eq ν, ch_eq d hu, ← hs u hu]
  obtain ⟨J, hJ⟩ : ∃ J, J = ofRel (fwdRel d I (simOf (unames d) ν col) ν col) := ⟨_, rfl⟩
  have hlab : ∀ c a, labJ J c a ↔ col a = c := by
    intro c a
    rw [hJ]
    exact fwd_labJ d I _ ν col c a
  have hnm : ∀ i j, Holds J (nmT d i j) = (ch d i).relAt I (simOf (unames d) ν col) ν j := by
    intro i j
    rw [hJ]
    exact fwd_nmT d I _ ν col i j
  have hnu : ∀ u < d.length, nuJ d J u = ν u := by
    intro u hu
    rw [hJ, fwd_nuJ, hrel u hu]
  have htp : ∀ a, tpJ d J a = tpOf (unames d) ν a := by
    intro a
    funext u
    apply propext
    simp only [tpJ, tpOf]
    constructor
    · rintro ⟨hu, h⟩
      exact ⟨hu, by rw [← hnu u ((mem_unames d).mp hu).1]; exact h⟩
    · rintro ⟨hu, h⟩
      exact ⟨hu, by rw [hnu u ((mem_unames d).mp hu).1]; exact h⟩
  have hsim : simJ d (qOf d) J = simOf (unames d) ν col := by
    funext a b
    apply propext
    simp only [simJ, simOf, htp, hlab]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ((h2 (col a) (hlt a)).mp rfl).symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun c _ => by rw [h2]⟩
  refine ⟨J, (holds_transl d J hwf h0).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- the partition condition
    intro a
    refine ⟨col a, hlt a, (hlab _ a).mpr rfl, fun c' _ hc' => ?_⟩
    exact ((hlab _ a).mp hc').symm
  · -- the final bit
    have hpos : 0 < d.length := List.length_pos_iff.mpr hne
    rw [hnu _ (by omega)]
    exact hfin
  · -- the initial relations
    intro i hi
    rw [hnm, Chain.relAt_zero, hsim]
    cases (ch d i).start with
    | sym R =>
      rw [hJ]
      exact (fwd_inp d I _ ν col R).symm
    | diag => rfl
    | empty k => rfl
    | full k => rfl
  · -- the step equations
    intro i hi j hj
    rw [hnm, hnm, Chain.relAt_succ _ _ _ _ hj, ← stp_eq d hj]
    apply Step.rel_congr
    intro x hx
    have := hnames i hi _ (stp_mem d hj) x hx
    exact (hnu x (by omega)).symm
  · -- `H⁺`
    intro i hi j hj l
    rw [hJ]
    exact fwd_plT d I _ ν col i j l
  · -- the witness condition: `y ∼ z` and a non-full type force `y = z`
    intro i hi j hj _ _ x y z _ hyz hfy
    rw [hsim] at hyz
    have hyz' : y = z := by
      rcases hcol (tpOf (unames d) ν y) with hinj | hsurj
      · exact hinj rfl hyz.1.symm hyz.2
      · exfalso
        apply hfy
        intro c hc
        obtain ⟨b, hb1, hb2⟩ := hsurj c hc
        refine ⟨b, by rw [htp, htp]; exact hb1, ?_⟩
        exact (hlab c b).mpr hb2
    rw [hyz']

/-! ### From a model of the translation to a model of the definitions -/

section Backward

variable (d : List (Chain τ)) (q : ℕ) {A : Type} (J : (xvoc τ).Interp A)

theorem tpJ_eq_tpOf : tpJ d J = tpOf (unames d) (nuJ d J) := rfl

/-- In a model of the translation the names `nm i j` carry the relations of the chains, with `e`
read as `∼`. -/
theorem good_relAt (hG : Good d q J) {i : ℕ} (hi : i < d.length) :
    ∀ j ≤ len d i, Holds J (nmT d i j) = (ch d i).relAt (inpJ J) (simJ d q J) (nuJ d J) j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [hG.start i hi, Chain.relAt_zero]
  | succ j ih =>
    intro hj
    have hj' : j < len d i := by omega
    rw [hG.step i hi j hj', ih (by omega), Chain.relAt_succ _ _ _ _ hj', stp_eq d hj']
    rfl

theorem good_nuJ (hG : Good d q J) {u : ℕ} (hu : u < d.length) :
    nuJ d J u = (ch d u).rel (inpJ J) (simJ d q J) (nuJ d J) := by
  funext l
  rw [nuJ, outT, good_relAt d q J hG hu _ le_rfl, len, Chain.relAt_length]

theorem exists_colJ (hG : Good d q J) :
    ∃ col : A → ℕ, ∀ a, col a < q ∧ ∀ c < q, (labJ J c a ↔ col a = c) := by
  choose col hcol using hG.part
  refine ⟨col, fun a => ⟨(hcol a).1, fun c hc => ⟨fun h => ((hcol a).2.2 c hc h).symm, ?_⟩⟩⟩
  intro h
  rw [← h]
  exact (hcol a).2.1

variable {d q J}

theorem simJ_eq {col : A → ℕ} (hcol : ∀ a, col a < q ∧ ∀ c < q, (labJ J c a ↔ col a = c)) :
    simJ d q J = simOf (unames d) (nuJ d J) col := by
  funext a b
  apply propext
  simp only [simJ, simOf, tpJ_eq_tpOf]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := (h2 (col a) (hcol a).1).mp (((hcol a).2 (col a) (hcol a).1).mpr rfl)
    exact (((hcol b).2 (col a) (hcol a).1).mp this).symm
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    rw [(hcol a).2 c hc, (hcol b).2 c hc, h2]

theorem fullJ_iff {col : A → ℕ} (hcol : ∀ a, col a < q ∧ ∀ c < q, (labJ J c a ↔ col a = c))
    (a : A) : fullJ d q J a ↔
      ∀ c < q, ∃ b, tpOf (unames d) (nuJ d J) b = tpOf (unames d) (nuJ d J) a ∧ col b = c := by
  simp only [fullJ, tpJ_eq_tpOf]
  constructor
  · intro h c hc
    obtain ⟨b, hb1, hb2⟩ := h c hc
    exact ⟨b, hb1, ((hcol b).2 c hc).mp hb2⟩
  · intro h c hc
    obtain ⟨b, hb1, hb2⟩ := h c hc
    exact ⟨b, hb1, ((hcol b).2 c hc).mpr hb2⟩

/-- The restriction to the subset that keeps every element of a full type and the representatives
`rep a` of the pairs (type, colour): every name keeps its unary and nullary values. -/
theorem backward_sub (hwf : WF d) (hG : Good d q J) (hq : maxLen d < q) {col : A → ℕ}
    (hcol : ∀ a, col a < q ∧ ∀ c < q, (labJ J c a ↔ col a = c)) (rep : A → A)
    (hrep1 : ∀ a, tpOf (unames d) (nuJ d J) (rep a) = tpOf (unames d) (nuJ d J) a ∧
      col (rep a) = col a)
    (hrep2 : ∀ a b, tpOf (unames d) (nuJ d J) a = tpOf (unames d) (nuJ d J) b →
      col a = col b → rep a = rep b)
    (P : A → Prop) (hP : ∀ a, P a ↔ fullJ d q J a ∨ rep a = a)
    (ν' : ℕ → List {a // P a} → Prop)
    (hs : Sats (fun R v => inpJ J R (Subtype.val ∘ v)) Eq ν' d) :
    ∀ u < d.length,
      (∀ z : {a // P a}, ν' u [z] ↔ nuJ d J u [z.val]) ∧ (ν' u [] ↔ nuJ d J u []) := by
  have hrepP : ∀ a, P (rep a) := fun a => (hP _).mpr (Or.inr (hrep2 _ _ (hrep1 a).1 (hrep1 a).2))
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih => ?_
  intro hu
  have hnames : ∀ st ∈ (ch d u).steps, ∀ u' ∈ st.names, u' < u := by
    intro st hst u' hu'
    rw [ch_eq d hu] at hst
    exact WF.names_lt hwf u hu st hst u' hu'
  have hν : ∀ st ∈ (ch d u).steps, ∀ u' ∈ st.names,
      (∀ z : {a // P a}, ν' u' [z] ↔ nuJ d J u' [z.val]) ∧ (ν' u' [] ↔ nuJ d J u' []) := by
    intro st hst u' hu'
    have := hnames st hst u' hu'
    exact ih u' this (by omega)
  have hsu : ν' u = (ch d u).rel (fun R v => inpJ J R (Subtype.val ∘ v)) Eq ν' := by
    rw [hs u hu, ch_eq d hu]
  have hnu : nuJ d J u = (ch d u).rel (inpJ J) (simJ d q J) (nuJ d J) := good_nuJ d q J hG hu
  by_cases hc : (ch d u).start = .diag
  · -- a chain starting at `e`
    have hlen : numEx (ch d u).steps < q := by
      have h1 := numEx_le_length (ch d u).steps
      have h2 : (ch d u).steps.length ≤ maxLen d := by
        rw [ch_eq d hu, maxLen]
        exact Ord.le_foldr_max (List.mem_map.mpr ⟨d[u], List.getElem_mem hu, rfl⟩)
      omega
    have ht := chain_sim_transfer (ch d u) hc hlen (unames d) (inpJ J) (nuJ d J) col
      (fun R v => inpJ J R (Subtype.val ∘ v)) ν' Subtype.val
      (by
        intro st hst u' hu' x hx
        have h1 := hnames st hst u' hu'
        have h2 := nuJ_length d J hx
        exact (mem_unames d).mpr ⟨by omega, by simpa using h2.symm⟩)
      hν
      (fun x => ⟨⟨rep x, hrepP x⟩, (hrep1 x).1, (hrep1 x).2⟩)
      (by
        intro t
        by_cases hfull : ∀ c < q, ∃ x, tpOf (unames d) (nuJ d J) x = t ∧ col x = c
        · exact Or.inr hfull
        · left
          have hnf : ∀ w : {a // P a}, tpOf (unames d) (nuJ d J) w.val = t → rep w.val = w.val := by
            intro w hw
            rcases (hP w.val).mp w.property with hf | hr
            · exfalso
              apply hfull
              intro c hc
              obtain ⟨b, hb1, hb2⟩ := ((fullJ_iff hcol w.val).mp hf) c hc
              exact ⟨b, hb1.trans hw, hb2⟩
            · exact hr
          intro z hz z' hz' he
          simp only [Set.mem_ofPred_eq] at hz hz'
          simp only [Prod.mk.injEq] at he
          exact Subtype.ext ((hnf z hz).symm.trans ((hrep2 _ _ he.1 he.2).trans (hnf z' hz'))))
    rw [simJ_eq hcol] at hnu
    rw [hsu, hnu]
    exact ht
  · -- a chain not starting at `e`
    have hr := relAt_restrict (ch d u) hc (inpJ J) (simJ d q J) (nuJ d J) ν' Subtype.val hν
      (by
        intro j hj hex hk l hb
        obtain ⟨b, hb⟩ := hb
        have hgr := good_relAt d q J hG hu j (le_of_lt hj)
        rw [← hgr] at hb ⊢
        by_cases hfb : fullJ d q J b
        · exact ⟨⟨b, (hP b).mpr (Or.inl hfb)⟩, hb⟩
        · refine ⟨⟨rep b, hrepP b⟩, ?_⟩
          have hlen : (l.map Subtype.val).length + 1 = arr d u j := by
            have := holds_length _ hb
            rw [arity_nmT] at this
            simpa using this
          have hsim : simJ d q J b (rep b) := by
            rw [simJ_eq hcol]
            exact ⟨(hrep1 b).1.symm, (hrep1 b).2.symm⟩
          have hw := hG.wit u hu j hj (by rw [stp_eq d hj]; exact hex) hk (l.map Subtype.val) b
            (rep b) hlen hsim hfb
          exact hw.mp hb)
      (ch d u).steps.length le_rfl
    simp only [Chain.relAt_length] at hr
    rw [hsu, hnu]
    exact ⟨fun z => hr [z], hr []⟩

end Backward

/-- **Lemma `rot:lem:eq`, backward direction.** A model of the translation yields a model of the
chain definitions, with the final bit true, on a non-empty subset of its domain. -/
theorem backward_model (d : List (Chain τ)) (hwf : WF d) (hne : d ≠ [])
    (h0 : outAr d (d.length - 1) = 0) {A : Type} (hA : Nonempty A) (J : (xvoc τ).Interp A)
    (hJ : Holds J (transl d) []) :
    ∃ (P : A → Prop) (_ : Nonempty {a // P a}) (I : τ.Interp {a // P a})
      (ν : ℕ → List {a // P a} → Prop), Sats I Eq ν d ∧ ν (d.length - 1) [] := by
  have hG := (holds_transl d J hwf h0).mp hJ
  obtain ⟨col, hcol⟩ := exists_colJ d (qOf d) J hG
  obtain ⟨rep, hrep1, hrep2⟩ : ∃ rep : A → A,
      (∀ a, tpOf (unames d) (nuJ d J) (rep a) = tpOf (unames d) (nuJ d J) a ∧
        col (rep a) = col a) ∧
      (∀ a b, tpOf (unames d) (nuJ d J) a = tpOf (unames d) (nuJ d J) b →
        col a = col b → rep a = rep b) := by
    refine ⟨fun a => @Classical.epsilon A hA
      (fun b => tpOf (unames d) (nuJ d J) b = tpOf (unames d) (nuJ d J) a ∧ col b = col a),
      fun a => ?_, fun a b h1 h2 => ?_⟩
    · exact Classical.epsilon_spec
        (p := fun b => tpOf (unames d) (nuJ d J) b = tpOf (unames d) (nuJ d J) a ∧ col b = col a)
        ⟨a, rfl, rfl⟩
    · simp only [h1, h2]
  obtain ⟨P, hP⟩ : ∃ P : A → Prop, ∀ a, P a ↔ fullJ d (qOf d) J a ∨ rep a = a :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨a₀⟩ := hA
  have hne' : Nonempty {a // P a} :=
    ⟨⟨rep a₀, (hP _).mpr (Or.inr (hrep2 _ _ (hrep1 a₀).1 (hrep1 a₀).2))⟩⟩
  obtain ⟨ν', hs⟩ := exists_sats (fun R v => inpJ J R (Subtype.val ∘ v) : τ.Interp {a // P a})
    Eq d hwf.names_lt
  refine ⟨P, hne', _, ν', hs, ?_⟩
  have hpos : 0 < d.length := List.length_pos_iff.mpr hne
  have := (backward_sub hwf hG (Nat.lt_succ_self _) hcol rep hrep1 hrep2 P hP ν' hs
    (d.length - 1) (by omega)).2
  exact this.mpr hG.final

theorem arity_transl (d : List (Chain τ)) (h0 : outAr d (d.length - 1) = 0) :
    (transl d).arity = 0 := by
  rw [transl, arity_bigAnd (arity_conjs d h0)]

/-- **Lemma `rot:lem:eq`.** The chain definitions with the final bit true are satisfiable if and
only if the translation is; a model of the translation with at most `n` elements yields a model of
the definitions with at most `n` elements. -/
theorem lemma_eq (d : List (Chain τ)) (hwf : WF d) (hne : d ≠ [])
    (h0 : outAr d (d.length - 1) = 0) :
    ((∃ (A : Type) (_ : Nonempty A) (I : τ.Interp A) (ν : ℕ → List A → Prop),
        Sats I Eq ν d ∧ ν (d.length - 1) []) ↔ Sat (transl d)) ∧
    ∀ n, HasModelOfSize (transl d) n →
      ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (I : τ.Interp B) (ν : ℕ → List B → Prop),
        Fintype.card B ≤ n ∧ Sats I Eq ν d ∧ ν (d.length - 1) [] := by
  have hnil : ∀ {A : Type} (J : (xvoc τ).Interp A) (l : List A), Holds J (transl d) l → l = [] := by
    intro A J l hJ
    have := holds_length _ hJ
    rw [arity_transl d h0] at this
    exact List.length_eq_zero_iff.mp this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨A, hA, I, ν, hs, hfin⟩
    obtain ⟨J, hJ⟩ := forward_model d hwf hne h0 I ν hs hfin
    exact ⟨A, hA, J, [], hJ⟩
  · rintro ⟨A, hA, J, l, hJ⟩
    obtain rfl := hnil J l hJ
    obtain ⟨P, hP, I, ν, hs, hfin⟩ := backward_model d hwf hne h0 hA J hJ
    exact ⟨{a // P a}, hP, I, ν, hs, hfin⟩
  · rintro n ⟨m, hm, hmn, J, l, hJ⟩
    obtain rfl := hnil J l hJ
    obtain ⟨P, hP, I, ν, hs, hfin⟩ := backward_model d hwf hne h0 ⟨⟨0, hm⟩⟩ J hJ
    classical
    refine ⟨{a // P a}, inferInstance, hP, I, ν, ?_, hs, hfin⟩
    exact (Fintype.card_subtype_le P).trans (by simpa using hmn)

end NoCyclic

end OpenProblems
