import Dissertation.SCL.ExLoop.Model

/-!
# Manuscript 011, §4: the small model satisfies the sentence

Let `φ` be an existentially looping SCL² sentence true in `(A, I)`, and let `𝔅` be the small model
of `Model.lean`. A position of the evaluation game on `𝔅` is *marked* if some position of the game
on `A` with the same control state, whose assignment has the prescribed pair type, is winning.

**Claim.** Every marked position whose control state is reachable from the root is winning.

The manuscript proves this by induction over the strongly connected components of the control graph
in reverse topological order, and by induction on ranks inside a component. Here this is one
well-founded induction, at quantifier positions, on the pair

  `(number of control states reachable from the position, rank in A of the element in the surviving register)`.

The other positions follow by local transfer up to the next quantifier ("follow the same strategy
until the next quantifier").

* At an **existential** occurrence the Verifier answers with the witness `witB`. Its pair type with
  the surviving element is that of the original witness (`tpB_witB`). Targets in another component
  have fewer reachable control states. A target in the same component either keeps the surviving
  element, so the rank drops along the original winning move, or keeps the witness, so the rank
  drops by the choice of the representative (`rkq_witB_lt`).
* At a **universal** occurrence every answer of the Falsifier gives a prescribed, realized pair type,
  so it is winning in `A`. Universal occurrences lie on no cycle of the control graph
  (`not_reach_of_all`), which is where *existentially looping* is used.

Strong negation normal form is used once: quantifier positions reachable from the root have
polarity `+` (`pol_of_reach`).

**Not yet author-audited.**
-/

universe u v

namespace Dissertation

namespace SCL

namespace ExLoop

open Formula Classical

variable {τ : Vocab} {φ : Formula τ (Fin 2)} {A : Type u} {I : τ.Interp A} [Nonempty A]

variable (φ I) in
/-- The small model `𝔅`. -/
noncomputable def smallInterp : τ.Interp (Carrier φ I) := (model φ I).interp

/-- A position of `𝔅` is marked if a winning position of `A` has the same control state and the
prescribed pair type. -/
def Marked (d : Pos (Fin 2) (Carrier φ I)) : Prop :=
  ∃ σ : Fin 2 → A, ptype φ I σ = tpB (d.asg 0) (d.asg 1) ∧
    (⟨d.path, σ, d.pol⟩ : Pos (Fin 2) A) ∈ W φ I

theorem ext1_eq_model {σ : Fin 2 → A} {s : Fin 2 → Carrier φ I}
    (hσ : ptype φ I σ = tpB (s 0) (s 1)) (r : Fin 2) : ext1 φ I (σ r) = ext1 φ I (s r).a :=
  (model φ I).ext1_eq hσ r

theorem mem_W_quant_ext1 {q : List Bool} (hq : IsQuant φ q) {s s' : Fin 2 → A}
    (h : ext1 φ I (s (qvar φ q).rev) = ext1 φ I (s' (qvar φ q).rev)) (pol : Bool) :
    (⟨q, s, pol⟩ : Pos (Fin 2) A) ∈ W φ I ↔ (⟨q, s', pol⟩ : Pos (Fin 2) A) ∈ W φ I := by
  rw [mem_W_quant_iff_bit hq, mem_W_quant_iff_bit hq, h]

/-- Updating the register `x` of an assignment of `𝔅` with an element whose pair type with the
surviving element is prescribed. -/
theorem tpB_update {s : Fin 2 → Carrier φ I} {x : Fin 2} {v : Carrier φ I} {a b : A}
    (h : tpB (s x.rev) v = ptype φ I ![a, b]) :
    tpB (Function.update s x v 0) (Function.update s x v 1) =
      ptype φ I (Function.update (fun _ => a) x b) := by
  rcases fin2_cases x with rfl | rfl
  · rw [rev_zero] at h
    rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), tpB_swap, h,
      swapT_ptype_vec, update_const_zero]
  · rw [rev_one] at h
    rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self, h,
      update_const_one]

/-- **Local transfer.** Follow a winning strategy of `A` up to the next quantifier. -/
theorem local_step {σ : Fin 2 → A} {s : Fin 2 → Carrier φ I} {p : List Bool} {pol : Bool}
    (hty : ptype φ I σ = tpB (s 0) (s 1)) (hy : (⟨p, σ, pol⟩ : Pos (Fin 2) A) ∈ W φ I)
    (hT : ∀ w : Pos (Fin 2) A, IsQuant φ w.path → w ∈ W φ I →
      rk φ I w ≤ rk φ I ⟨p, σ, pol⟩ → w.asg = σ → Reach φ (p, pol) w.ctrl →
      (⟨w.path, s, w.pol⟩ : Pos (Fin 2) (Carrier φ I)) ∈ W φ (smallInterp φ I)) :
    (⟨p, s, pol⟩ : Pos (Fin 2) (Carrier φ I)) ∈ W φ (smallInterp φ I) := by
  have hx := (arena I φ).mem_attrUntil_of_mem_attr {c | IsQuant φ c.path} hy
  exact local_transfer ((model φ I).atomEquiv hty) hx
    (fun y ⟨hq, hW, hr⟩ hasg hreach => hT y hq hW hr hasg hreach)

/-- Quantifier positions reachable from the root have polarity `+`. -/
theorem pol_eq_true_of_quant (hφ : IsExLoopSCL φ) {c : Ctrl} (hr : Reach φ ([], true) c)
    (hq : IsQuant φ c.1) : c.2 = true := by
  rcases pol_of_reach hφ.2.1 hr with h | h
  · exact h
  · exfalso
    obtain ⟨x, χ, h1 | h1⟩ := hq <;> rcases h with ⟨R, ys, h2⟩ | ⟨y₁, y₂, h2⟩ <;>
      rw [h1] at h2 <;> exact absurd h2 (by simp)

/-- The second component of the measure: the rank in `A` of the element in the surviving
register. -/
noncomputable def mu2 (d : Pos (Fin 2) (Carrier φ I)) : Ordinal.{u} :=
  rk φ I ⟨d.path, fun _ => (d.asg (qvar φ d.path).rev).a, true⟩

/-- **The claim at quantifier positions**, by induction on `(numReach, mu2)`. -/
theorem quant_claim (hφ : IsExLoopSCL φ) (n : ℕ) :
    ∀ (o : Ordinal.{u}) (d : Pos (Fin 2) (Carrier φ I)), numReach φ d.ctrl = n → mu2 d = o →
      IsQuant φ d.path → d.pol = true → Reach φ ([], true) d.ctrl → Marked d →
      d ∈ W φ (smallInterp φ I) := by
  induction n using Nat.strong_induction_on with
  | _ n IHn =>
  intro o
  induction o using WellFoundedLT.induction with
  | ind o IHo =>
  rintro ⟨q, s, pol⟩ hn ho hq hpol hr ⟨σ, hσ, hW⟩
  change pol = true at hpol
  subst hpol
  change numReach φ (q, true) = n at hn
  change IsQuant φ q at hq
  change Reach φ ([], true) (q, true) at hr
  change ptype φ I σ = tpB (s 0) (s 1) at hσ
  change (⟨q, σ, true⟩ : Pos (Fin 2) A) ∈ W φ I at hW
  have hvalid : ValidCtrl φ (q, true) := by
    obtain ⟨x, χ, h | h⟩ := hq <;> simp [ValidCtrl, h]
  -- the induction hypothesis in usable form
  have IH : ∀ d : Pos (Fin 2) (Carrier φ I), IsQuant φ d.path → d.pol = true →
      Reach φ ([], true) d.ctrl → Marked d →
      (numReach φ d.ctrl < n ∨ (numReach φ d.ctrl = n ∧ mu2 d < o)) →
      d ∈ W φ (smallInterp φ I) := by
    intro d hq' hp' hr' hm' hlt
    rcases hlt with hlt | ⟨heq, hlt⟩
    · exact IHn _ hlt _ d rfl rfl hq' hp' hr' hm'
    · exact IHo _ hlt d heq rfl hq' hp' hr' hm'
  -- a target of the local game after the quantifier, as a position of `𝔅`
  have target : ∀ (s' : Fin 2 → Carrier φ I) (σ' : Fin 2 → A),
      ptype φ I σ' = tpB (s' 0) (s' 1) → CtrlMove φ (q, true) (q ++ [false], true) →
      ∀ w : Pos (Fin 2) A, IsQuant φ w.path → w ∈ W φ I → w.asg = σ' →
      Reach φ (q ++ [false], true) w.ctrl →
      (numReach φ w.ctrl < n ∨ (numReach φ w.ctrl = n ∧
        mu2 (⟨w.path, s', true⟩ : Pos (Fin 2) (Carrier φ I)) < o)) →
      (⟨w.path, s', w.pol⟩ : Pos (Fin 2) (Carrier φ I)) ∈ W φ (smallInterp φ I) := by
    rintro s' σ' hty hmv ⟨wp, wa, wpol⟩ hwq hwW hwa hwreach hlt
    change wa = σ' at hwa
    subst hwa
    have hreach' : Reach φ ([], true) (wp, wpol) :=
      hr.trans ((Relation.ReflTransGen.single hmv).trans hwreach)
    have hwpol : wpol = true := pol_eq_true_of_quant hφ hreach' hwq
    subst hwpol
    exact IH ⟨wp, s', true⟩ hwq rfl hreach' ⟨wa, hty, hwW⟩ hlt
  obtain ⟨x, χ, hex | hall⟩ := id hq
  · ------------------------------------------------------------------
    -- existential quantifier: the Verifier answers with the witness
    have hx : qvar φ q = x := qvar_of_ex hex
    let qi : QIdx φ := ⟨q, mem_qFinset.2 hq⟩
    have hbit : Bit φ I qi (s x.rev).a := by
      have h := (mem_W_quant_ext1 (s' := fun _ => (s (qvar φ q).rev).a) hq
        (ext1_eq_model hσ _) true).1 hW
      rw [hx] at h
      exact h
    obtain ⟨hyW, hylt⟩ := wit_spec (q := qi) hex hbit
    have hty := tpB_update (x := x) (s := s) (tpB_witB (s x.rev) qi)
    have hmvc : CtrlMove φ (q, true) (q ++ [false], true) := by simp [CtrlMove, hex]
    have hafter : after φ qi (s x.rev).a (wit φ I qi (s x.rev).a) =
        ⟨q ++ [false], Function.update (fun _ => (s x.rev).a) x (wit φ I qi (s x.rev).a), true⟩ := by
      simp only [after, qi, hx]
    rw [hafter] at hyW hylt
    refine (Arena.mem_attr_iff (G := arena (smallInterp φ I) φ) (i := .ver)
      (v := (⟨q, s, true⟩ : Pos (Fin 2) (Carrier φ I)))).2 (Or.inl ?_)
    refine ⟨by show owner (smallInterp φ I) φ _ = _; simp [owner, hex],
      ⟨q ++ [false], Function.update s x (witB (s x.rev) qi), true⟩,
      by show Move φ _ _; simp only [Move, hex]; exact ⟨_, rfl⟩, ?_⟩
    refine local_step hty.symm hyW ?_
    intro w hwq hwW hwr hwa hwreach
    refine target _ _ hty.symm hmvc w hwq hwW hwa hwreach ?_
    have hqw : Reach φ (q, true) w.ctrl := (Relation.ReflTransGen.single hmvc).trans hwreach
    by_cases hback : Reach φ w.ctrl (q, true)
    · right
      refine ⟨le_antisymm (hn ▸ numReach_le hvalid hqw)
        (hn ▸ numReach_le (reach_valid hvalid hqw) hback), ?_⟩
      -- the rank of the surviving element drops
      obtain ⟨wp, wa, wpol⟩ := w
      change wa = _ at hwa
      subst hwa
      change IsQuant φ wp at hwq
      have hwpol : wpol = true :=
        pol_eq_true_of_quant hφ (hr.trans ((Relation.ReflTransGen.single hmvc).trans hwreach)) hwq
      subst hwpol
      rw [← ho]
      change rk φ I ⟨wp, fun _ => (Function.update s x (witB (s x.rev) qi) (qvar φ wp).rev).a, true⟩ <
        rk φ I ⟨q, fun _ => (s (qvar φ q).rev).a, true⟩
      rw [hx]
      have hylt' : rk φ I ⟨q ++ [false], Function.update (fun _ => (s x.rev).a) x
          (wit φ I qi (s x.rev).a), true⟩ < rkq φ I qi (s x.rev).a := hylt
      rcases fin2_eq_or_eq_rev x (qvar φ wp) with hx' | hx'
      · -- the surviving register still holds the element of `u`
        rw [hx', Function.update_of_ne (fin2_rev_ne x)]
        calc rk φ I ⟨wp, fun _ => (s x.rev).a, true⟩
            = rk φ I ⟨wp, Function.update (fun _ => (s x.rev).a) x (wit φ I qi (s x.rev).a), true⟩ :=
              rk_quant_congr hwq (by rw [hx', Function.update_of_ne (fin2_rev_ne x)]) true
          _ ≤ _ := hwr
          _ < rkq φ I qi (s x.rev).a := hylt'
      · -- the surviving register holds the witness
        have hrev : (qvar φ wp).rev = x := by rw [hx', Fin.rev_rev]
        rw [hrev, Function.update_self]
        let qw : QIdx φ := ⟨wp, mem_qFinset.2 hwq⟩
        have hrk : rkq φ I qw (wit φ I qi (s x.rev).a) =
            rk φ I ⟨wp, Function.update (fun _ => (s x.rev).a) x (wit φ I qi (s x.rev).a), true⟩ :=
          rk_quant_congr hwq (by rw [hrev, Function.update_self]) true
        have hmem : qw ∈ needs φ I qi (s x.rev).a := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · show qvar φ wp ≠ qvar φ q
            rw [hx, hx']
            exact fin2_rev_ne x
          · show (⟨wp, fun _ => wit φ I qi (s x.rev).a, true⟩ : Pos (Fin 2) A) ∈ W φ I
            exact (mem_W_quant_congr hwq (by rw [hrev, Function.update_self]) true).2 hwW
          · rw [hrk]
            exact lt_of_le_of_lt hwr hylt'
        exact rkq_witB_lt hmem
    · left
      exact hn ▸ numReach_lt hvalid hqw hback
  · ------------------------------------------------------------------
    -- universal quantifier: every answer of the Falsifier is winning
    have hx : qvar φ q = x := qvar_of_all hall
    have hmvc : CtrlMove φ (q, true) (q ++ [false], true) := by simp [CtrlMove, hall]
    refine (Arena.mem_attr_iff (G := arena (smallInterp φ I) φ) (i := .ver)
      (v := (⟨q, s, true⟩ : Pos (Fin 2) (Carrier φ I)))).2 (Or.inr ?_)
    refine ⟨by show owner (smallInterp φ I) φ _ ≠ _; simp [owner, hall], fun d' hmv => ?_⟩
    change Move φ ⟨q, s, true⟩ d' at hmv
    simp only [Move, hall] at hmv
    obtain ⟨v, rfl⟩ := hmv
    obtain ⟨σ₀, hσ₀⟩ := (model φ I).real (Function.update s x v 0) (Function.update s x v 1)
    change ptype φ I σ₀ = tpB (Function.update s x v 0) (Function.update s x v 1) at hσ₀
    have hW0 : (⟨q, σ₀, true⟩ : Pos (Fin 2) A) ∈ W φ I := by
      refine (mem_W_quant_ext1 hq ?_ true).1 hW
      rw [ext1_eq_model hσ, ext1_eq_model hσ₀, hx, Function.update_of_ne (fin2_rev_ne x)]
    have hy : (⟨q ++ [false], σ₀, true⟩ : Pos (Fin 2) A) ∈ W φ I := by
      have hfal : (arena I φ).owner ⟨q, σ₀, true⟩ ≠ .ver := by
        show owner I φ _ ≠ _
        simp [owner, hall]
      have hmv0 : (arena I φ).Move ⟨q, σ₀, true⟩
          ⟨q ++ [false], Function.update σ₀ x (σ₀ x), true⟩ := by
        show Move φ _ _
        simp only [Move, hall]
        exact ⟨σ₀ x, rfl⟩
      have := ((arena I φ).descent_of_ne hW0 hfal _ hmv0).1
      rw [Function.update_eq_self] at this
      exact this
    refine local_step hσ₀ hy ?_
    intro w hwq hwW _ hwa hwreach
    refine target _ _ hσ₀ hmvc w hwq hwW hwa hwreach (Or.inl ?_)
    have hqw : Reach φ (q, true) w.ctrl := (Relation.ReflTransGen.single hmvc).trans hwreach
    exact hn ▸ numReach_lt hvalid hqw
      (fun hback => not_reach_of_all hφ.2.2 hall true true (hwreach.trans hback))

/-- **The claim**: every marked position reachable from the root is winning in `𝔅`. -/
theorem marked_wins (hφ : IsExLoopSCL φ) (d : Pos (Fin 2) (Carrier φ I))
    (hr : Reach φ ([], true) d.ctrl) (hm : Marked d) : d ∈ W φ (smallInterp φ I) := by
  obtain ⟨p, s, pol⟩ := d
  obtain ⟨σ, hσ, hW⟩ := hm
  refine local_step hσ hW ?_
  rintro ⟨wp, wa, wpol⟩ hwq hwW _ hwa hwreach
  change wa = σ at hwa
  subst hwa
  have hreach' : Reach φ ([], true) (wp, wpol) := hr.trans hwreach
  have hwpol : wpol = true := pol_eq_true_of_quant hφ hreach' hwq
  subst hwpol
  exact quant_claim hφ _ _ ⟨wp, s, true⟩ rfl rfl hwq rfl hreach' ⟨wa, hσ, hwW⟩

/-- **Manuscript 011, exponential model property.** A satisfiable existentially looping SCL²
sentence has a model with at most `2^(24·|φ| + 4)` elements (`|φ|` counts symbols, atoms and
claims as one). So satisfiability and finite satisfiability coincide; see Main.lean for the
reduction to structures on Fin n. Complexity bounds (layer 2) are not formalized. -/
theorem exists_small_model {τ : Vocab} {φ : Formula τ (Fin 2)} (hφ : IsExLoopSCL φ) {A : Type u}
    (I : τ.Interp A) (s₀ : Fin 2 → A) (h : Holds I φ s₀) :
    ∃ (B : Type u) (_ : Fintype B), Fintype.card B ≤ 2 ^ (24 * φ.size + 4) ∧
      ∃ (J : τ.Interp B) (s : Fin 2 → B), Holds J φ s := by
  have : Nonempty A := ⟨s₀ 0⟩
  obtain ⟨b₀⟩ := carrier_nonempty (φ := φ) (I := I) (s₀ 0)
  refine ⟨Carrier φ I, inferInstance, card_carrier_le_pow, smallInterp φ I, fun _ => b₀, ?_⟩
  rw [holds_iff_mem_attr]
  obtain ⟨σ, hσ⟩ := (model φ I).real b₀ b₀
  refine marked_wins hφ _ Relation.ReflTransGen.refl ⟨σ, hσ, ?_⟩
  exact (holds_iff_mem_attr I φ σ).1 ((holds_sentence hφ.1 s₀ σ).1 h)

end ExLoop

end SCL

end Dissertation
