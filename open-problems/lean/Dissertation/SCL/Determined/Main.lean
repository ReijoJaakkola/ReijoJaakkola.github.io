import Dissertation.SCL.Determined.Lift
import Dissertation.SCL.Determined.Small

/-!
# Manuscript 010: determined equivalents on finite structures (Question 4)

Dissertation, Chapter 5, Question 4 (p. 149): "Is every sentence of SCL equivalent over finite
structures to a sentence of SCL which is determined in every finite structure?"

Manuscript 010 answers yes. Its theorem, for sentences over a finite relational vocabulary
(variables `ℕ`): for every sentence `φ` there is a sentence `θ` such that on every finite
non-empty structure, `θ` holds iff `φ` holds, and one of the two players wins the evaluation game
of `θ`. This file proves it from closure under negation (`determined_equivalent_of`);
`SCL/Complement/Main.lean` proves closure under negation and states the theorem with no
hypothesis (`Determined.determined_equivalent`).

**Closure under negation.** The manuscript's first step ("Complementing verifiability") produces
a sentence `ψ` that holds on exactly those finite structures on which `φ` does not. That is
closure of SCL under negation on finite structures, the named statement `NegClosedFin` here (for
domains in `Type`; `NegClosedFin.ulift` gives every universe). The dissertation states it on
p. 101 as a consequence of Theorem 4.21 (`SCL ≡ LFP¹`) and Immerman's theorem that `LFP¹` is
closed under negation on finite structures [31]. `SCL/Complement` proves it without `LFP¹`, by a
stage comparison of the evaluation game played as a race (see that folder). The manuscript's own
sketch of that step is not checked. `negClosedFin_claimFree` checks the shape of the statement on
claim-free sentences, where `¬φ` is a witness.

This file has everything after that step: the race of the two evaluation games
(`Games/Race.lean`), its realization as one SCL sentence (`Construction.lean`, `Lift.lean`), and
the one-element structures (`Small.lean`).

* `theta_correct`: the construction on one structure, with no hypothesis. If `ψ` complements `φ`
  on a non-empty structure (finite or not), then `θ` is equivalent to `φ` there and determined.
* `determined_equivalent_of`: the manuscript's theorem, from `NegClosedFin`.
* `theta_label_claim`: an instance with no hypothesis. For the undetermined sentence `L C_L`, the
  sentence `θ` is won by the Falsifier on every non-empty structure.

**Not yet author-audited** (`NegClosedFin`, the statements of `theta_correct` and
`determined_equivalent_of`).
-/

universe u

namespace Dissertation

namespace SCL

namespace Determined

open Formula

/-- **Closure of SCL under negation on finite structures** (dissertation p. 101): for every SCL
sentence `φ` there is an SCL sentence `ψ` that holds on exactly those finite non-empty structures
on which `φ` does not hold. -/
def NegClosedFin (τ : Vocab) : Prop :=
  ∀ φ : Formula τ ℕ, φ.IsSentence → ∃ ψ : Formula τ ℕ, ψ.IsSentence ∧
    ∀ (A : Type u) [Finite A] [Nonempty A] (I : τ.Interp A) (s : ℕ → A),
      Holds I ψ s ↔ ¬ Holds I φ s

variable {τ : Vocab}

/-- Shape check of `NegClosedFin`: on claim-free sentences the negation is a witness. -/
theorem negClosedFin_claimFree (φ : Formula τ ℕ) (hφ : φ.IsSentence) (hcf : φ.ClaimFree) :
    ∃ ψ : Formula τ ℕ, ψ.IsSentence ∧
      ∀ (A : Type u) [Finite A] [Nonempty A] (I : τ.Interp A) (s : ℕ → A),
        Holds I ψ s ↔ ¬ Holds I φ s :=
  ⟨neg φ, hφ, fun _ _ _ I s =>
    (holds_iff_sat I (φ := neg φ) hcf s).trans (not_congr (holds_iff_sat I hcf s)).symm⟩

section Game

variable {A : Type u} (I : τ.Interp A)

/-- The race position at the label right after `init`, under the assignment `E`. -/
def r0 (φ ψ : Formula τ ℕ) (E : ℕ → A) : (Bool → Option (Pos ℕ A)) × Bool :=
  (fun k => some ⟨[], E ∘ reg (nK φ ψ) k, true⟩, false)

omit I in
theorem Z_r0 {φ ψ : Formula τ ℕ} (S : ℕ → A) (hzo : S zr ≠ S orr) :
    Z φ ψ (r0 φ ψ (enc φ ψ S q0)) (enc φ ψ S q0) := by
  refine ⟨by rw [enc_zr, enc_orr]; exact hzo, ?_, enc_spec S q0⟩
  intro k x hx
  simp only [r0, Option.some.injEq] at hx
  subst hx
  exact ⟨by simp [subAt_nil], rfl⟩

/-- From the `init` gadget the play reaches the label with the initial joint control state. -/
theorem init_attr (φ ψ δ : Formula τ ℕ) (S : ℕ → A) (i : Player) :
    (⟨pConj φ ψ ++ [true], S, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ δ)).attr i ↔
      (⟨pL φ ψ, enc φ ψ S q0, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ δ)).attr i := by
  rw [mem_attr_setBits I bit_ne_zr bit_ne_orr _ _ (theta_subAt_init δ) S i, List.length_range]
  rfl

/-- The race from its initial position is won by the player of the component that holds. -/
theorem r0_mem_attr [Nonempty A] {φ ψ : Formula τ ℕ} (E : ℕ → A) (k : Bool)
    (hk : ∀ s, Holds I (fam φ ψ k) s) (hnk : ∀ s, ¬ Holds I (fam φ ψ (!k)) s) :
    r0 φ ψ E ∈ (raceG I φ ψ).attr (Player.flipIf k .ver) := by
  have hx : (⟨[], E ∘ reg (nK φ ψ) k, true⟩ : Pos ℕ A) ∈
      (compArena (fun k => owner I (fam φ ψ k)) (fun k => Move (fam φ ψ k)) k).attr .ver :=
    (holds_iff_mem_attr I (fam φ ψ k) _).1 (hk _)
  refine race_wins (own := fun k => owner I (fam φ ψ k)) (mv := fun k => Move (fam φ ψ k)) k hx
    (r0 φ ψ E).1 false rfl ?_
  intro y hy
  simp only [r0, Option.some.injEq] at hy
  subst hy
  exact fun h => hnk _ ((holds_iff_mem_attr I (fam φ ψ (!k)) _).2 h)

/-- **The simulation is won by the Verifier** when `φ` holds and `ψ` does not, on a structure with
two distinct elements. -/
theorem big_ver [Nonempty A] {φ ψ : Formula τ ℕ} (δ : Formula τ ℕ)
    (hφv : ∀ s, Holds I φ s) (hψf : ∀ s, ¬ Holds I ψ s) {a b : A} (hab : a ≠ b) (S : ℕ → A) :
    (⟨[true], S, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ δ)).attr .ver := by
  have hzr : Function.update (Function.update S zr a) orr b zr = a := by
    rw [Function.update_of_ne (by decide : zr ≠ orr), Function.update_self]
  have hor : Function.update (Function.update S zr a) orr b orr = b :=
    Function.update_self _ _ _
  refine mem_attr_exList_ver I (zr :: orr :: regList φ ψ) [true] rfl S
    (Function.update (Function.update S zr a) orr b) (fun y hy => ?_) ?_
  · simp only [List.mem_cons, not_or] at hy
    rw [Function.update_of_ne hy.2.1, Function.update_of_ne hy.1]
  · have hzo : Function.update (Function.update S zr a) orr b zr ≠
        Function.update (Function.update S zr a) orr b orr := by
      rw [hzr, hor]; exact hab
    show (⟨pConj φ ψ, Function.update (Function.update S zr a) orr b, true⟩ : Pos ℕ A) ∈ _
    rw [mem_attr_conj I (theta_subAt_pConj δ) _ .ver]
    refine Or.inr ⟨by decide, fun c => ?_⟩
    cases c
    · rw [mem_attr_claimFree_pos I
        (subAt_child (b := false) (theta_subAt_pConj (φ := φ) (ψ := ψ) δ) rfl) trivial _ .ver]
      exact iff_of_true hzo rfl
    · rw [init_attr I φ ψ δ _ .ver]
      exact lift I (theta_subAt_pL δ) .ver _
        (r0_mem_attr I (enc φ ψ (Function.update (Function.update S zr a) orr b) q0) false
          hφv hψf) _ (Z_r0 _ hzo)

/-- **The simulation is won by the Falsifier** when `φ` fails and `ψ` holds, and on every
one-element structure (where the guard `z ≠ o` fails). -/
theorem big_fal [Nonempty A] {φ ψ : Formula τ ℕ} (δ : Formula τ ℕ)
    (h : ((∀ s, ¬ Holds I φ s) ∧ ∀ s, Holds I ψ s) ∨ ∀ a b : A, a = b) (S : ℕ → A) :
    (⟨[true], S, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ δ)).attr .fal := by
  refine mem_attr_exList_fal I (zr :: orr :: regList φ ψ) [true] rfl S fun S' _ => ?_
  show (⟨pConj φ ψ, S', true⟩ : Pos ℕ A) ∈ _
  rw [mem_attr_conj I (theta_subAt_pConj δ) S' .fal]
  refine Or.inl ⟨rfl, ?_⟩
  by_cases hzo : S' zr = S' orr
  · refine ⟨false, ?_⟩
    rw [mem_attr_claimFree_pos I
        (subAt_child (b := false) (theta_subAt_pConj (φ := φ) (ψ := ψ) δ) rfl) trivial S' .fal]
    exact iff_of_false (fun h' => h' hzo) (by decide)
  · refine ⟨true, ?_⟩
    rw [init_attr I φ ψ δ S' .fal]
    rcases h with ⟨hφf, hψv⟩ | hsub
    · exact lift I (theta_subAt_pL δ) .fal _
        (r0_mem_attr I (enc φ ψ S' q0) true hψv hφf) _ (Z_r0 S' hzo)
    · exact absurd (hsub _ _) hzo

/-- The root of `θ = δ ∨ big`, for the Verifier. -/
theorem root_ver {φ ψ δ : Formula τ ℕ} (S : ℕ → A) :
    (⟨[], S, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ δ)).attr .ver ↔
      (⟨[false], S, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ δ)).attr .ver ∨
      (⟨[true], S, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ δ)).attr .ver := by
  rw [mem_attr_disj I (θ := theta φ ψ δ) (p := []) rfl S .ver]
  constructor
  · rintro (⟨-, c, hc⟩ | ⟨h, -⟩)
    · cases c
      · exact Or.inl hc
      · exact Or.inr hc
    · exact absurd rfl h
  · rintro (h | h)
    · exact Or.inl ⟨rfl, false, h⟩
    · exact Or.inl ⟨rfl, true, h⟩

/-- The root of `θ = δ ∨ big`, for the Falsifier. -/
theorem root_fal {φ ψ δ : Formula τ ℕ} (S : ℕ → A) :
    (⟨[], S, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ δ)).attr .fal ↔
      (⟨[false], S, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ δ)).attr .fal ∧
      (⟨[true], S, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ δ)).attr .fal := by
  rw [mem_attr_disj I (θ := theta φ ψ δ) (p := []) rfl S .fal]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, hall⟩)
    · cases h
    · exact ⟨hall false, hall true⟩
  · rintro ⟨h1, h2⟩
    refine Or.inr ⟨by decide, fun c => ?_⟩
    cases c
    · exact h1
    · exact h2

end Game

/-- **The construction, one structure at a time.** Suppose that on a non-empty structure the
formula `ψ` holds, under every assignment, exactly when the sentence `φ` does not. Then
`θ = theta φ ψ (delta φ)` holds there iff `φ` holds, and one of the two players wins the evaluation
game of `θ`. No hypothesis and no finiteness: finiteness enters `determined_equivalent_of` only
through `NegClosedFin`. -/
theorem theta_correct [Fintype τ.Sym] {A : Type u} [Nonempty A] (I : τ.Interp A)
    {φ ψ : Formula τ ℕ} (hφ : φ.IsSentence) (hcs : ∀ s, Holds I ψ s ↔ ¬ Holds I φ s)
    (s : ℕ → A) :
    (Holds I (theta φ ψ (delta φ)) s ↔ Holds I φ s) ∧
      (Holds I (theta φ ψ (delta φ)) s ∨ FalsifierWins I (theta φ ψ (delta φ)) s) := by
  have hδ : ∀ i, (⟨[false], s, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ (delta φ))).attr i ↔
      ((delta φ).Sat I s ↔ i = .ver) :=
    fun i => mem_attr_claimFree_pos I (θ := theta φ ψ (delta φ)) (p := [false]) rfl
      (delta_claimFree φ) s i
  have hF : FalsifierWins I (theta φ ψ (delta φ)) s ↔
      (⟨[], s, true⟩ : Pos ℕ A) ∈ (arena I (theta φ ψ (delta φ))).attr .fal :=
    (arena I _).wins_iff_mem_attr
  -- if `φ` holds the Verifier wins `θ`; otherwise the Falsifier does
  have key : (Holds I φ s → Holds I (theta φ ψ (delta φ)) s) ∧
      (¬ Holds I φ s → FalsifierWins I (theta φ ψ (delta φ)) s) := by
    rw [holds_iff_mem_attr I (theta φ ψ (delta φ)) s, hF, root_ver I s, root_fal I s]
    by_cases h2 : ∃ a b : A, a ≠ b
    · obtain ⟨a, b, hab⟩ := h2
      have hδf : ¬ (delta φ).Sat I s := delta_not_sat I φ hab s
      refine ⟨fun hφs => Or.inr ?_, fun hφs => ⟨(hδ .fal).2 (iff_of_false hδf (by decide)), ?_⟩⟩
      · have hφv : ∀ s', Holds I φ s' := fun s' => (holds_sentence hφ s s').1 hφs
        exact big_ver I (delta φ) hφv (fun s' h => (hcs s').1 h (hφv s')) hab s
      · have hφf : ∀ s', ¬ Holds I φ s' := fun s' h => hφs ((holds_sentence hφ s' s).1 h)
        exact big_fal I (delta φ) (Or.inl ⟨hφf, fun s' => (hcs s').2 (hφf s')⟩) s
    · push Not at h2
      have hsat := delta_sat_iff I (φ := φ) h2 s s
      refine ⟨fun hφs => Or.inl ((hδ .ver).2 (iff_of_true (hsat.2 hφs) rfl)),
        fun hφs => ⟨(hδ .fal).2 (iff_of_false (fun h => hφs (hsat.1 h)) (by decide)),
          big_fal I (delta φ) (Or.inr h2) s⟩⟩
  refine ⟨⟨fun hθ => ?_, key.1⟩, ?_⟩
  · by_contra hφs
    have hfal := hF.1 (key.2 hφs)
    rw [holds_iff_mem_attr] at hθ
    exact Arena.not_mem_attr_opp _ hfal hθ
  · by_cases hφs : Holds I φ s
    · exact Or.inl (key.1 hφs)
    · exact Or.inr (key.2 hφs)

/-- The cited closure for domains in `Type` gives it for domains in every universe: a finite
domain is in bijection with some `Fin n`, and truth is invariant under bijections. -/
theorem NegClosedFin.ulift (hneg : NegClosedFin.{0} τ) : NegClosedFin.{u} τ := by
  intro φ hφ
  obtain ⟨ψ, hψ, hc⟩ := hneg φ hφ
  refine ⟨ψ, hψ, ?_⟩
  intro A _ _ I s
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨a⟩ := ‹Nonempty A›
  have : Nonempty (Fin n) := ⟨e a⟩
  rw [← holds_transport_iff e I ψ s, ← holds_transport_iff e I φ s]
  exact hc (Fin n) (transport e I) (e ∘ s)

/-- **Question 4 (p. 149), manuscript 010, from closure under negation.** Assume that SCL is
closed under negation on finite structures (p. 101; stated for domains in `Type`). Then every SCL
sentence over a finite relational vocabulary has an SCL sentence `θ` that is equivalent to it on
finite non-empty structures and whose evaluation game is won by one of the two players on every
finite non-empty structure. The hypothesis is proved in `SCL/Complement/Main.lean`
(`Complement.negClosedFin`), which also states the unconditional `determined_equivalent`. -/
theorem determined_equivalent_of [Fintype τ.Sym] (hneg : NegClosedFin.{0} τ) (φ : Formula τ ℕ)
    (hφ : φ.IsSentence) :
    ∃ θ : Formula τ ℕ, θ.IsSentence ∧
      ∀ (A : Type u) [Finite A] [Nonempty A] (I : τ.Interp A) (s : ℕ → A),
        (Holds I θ s ↔ Holds I φ s) ∧ (Holds I θ s ∨ FalsifierWins I θ s) := by
  obtain ⟨ψ, -, hc⟩ := NegClosedFin.ulift.{u} hneg φ hφ
  refine ⟨theta φ ψ (delta φ), theta_isSentence (delta_isSentence φ), ?_⟩
  intro A _ _ I s
  exact theta_correct I hφ (hc A I) s

/-- **An unconditional instance.** `L C_L` is neither true nor false on any structure
(`label_claim_undetermined`). The claim-free sentence `∀x₀ x₀ = x₀` complements it, with no
appeal to `NegClosedFin`, and the resulting `θ` is won by the Falsifier on every non-empty
structure. -/
theorem theta_label_claim [Fintype τ.Sym] {A : Type u} [Nonempty A] (I : τ.Interp A)
    (s : ℕ → A) :
    ¬ Holds I (theta (label 0 (claim 0)) (all 0 (eq 0 0)) (delta (label 0 (claim 0)))) s ∧
      FalsifierWins I (theta (label 0 (claim 0)) (all 0 (eq 0 0))
        (delta (label 0 (claim 0)))) s := by
  have hu : ∀ s' : ℕ → A, ¬ Holds I (label 0 (claim 0) : Formula τ ℕ) s' :=
    fun s' => (label_claim_undetermined I 0 s').1
  have hcs : ∀ s' : ℕ → A, Holds I (all 0 (eq 0 0) : Formula τ ℕ) s' ↔
      ¬ Holds I (label 0 (claim 0) : Formula τ ℕ) s' := fun s' =>
    iff_of_true ((holds_iff_sat I (φ := all 0 (eq 0 0)) trivial s').2 fun _ => rfl) (hu s')
  have h := theta_correct I (φ := label 0 (claim 0)) rfl hcs s
  exact ⟨fun hθ => hu s (h.1.1 hθ), h.2.resolve_left fun hθ => hu s (h.1.1 hθ)⟩

end Determined

end SCL

end Dissertation
