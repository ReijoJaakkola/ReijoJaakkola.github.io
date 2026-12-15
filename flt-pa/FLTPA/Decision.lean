module

public import FLTPA.Statement

/-!
# The logical reduction of §1.1 and §1.2

This is the part of the note formalized here: *given* the arithmetical inputs, the passage to
`(𝗣𝗔 ⊢ FLT) or (𝗣𝗔 ⊢ ¬FLT)`.

Three inputs are hypotheses.  None is proved here; each is carried in the statement of every
theorem that uses it.

* `ExponentThree` is §1.2, the internal descent in `ℤ[ω]`.  It uses only number induction, so the
  note claims it in *every* model of `𝗣𝗔`, not only the standard one.
* `UniformHeightBound` is Theorem 1.3, whose proof is §2–§18 and Appendices A–G: one standard `b`
  bounds the height `t` of every primitive solution of exponent at least four, in every model.
* `Normalization` is the elementary reduction in the third paragraph of §1.1 — divide by the gcd,
  cancel its `r`-th power, and read off `r ≤ h(zʳ)` and `bases ≤ 2^{h(zʳ)}`.  The note calls these
  "theorems of `𝗣𝗔` by induction and the Euclidean algorithm".

These are kept apart because they are of quite different weight: `Normalization` is routine
number theory that `𝗣𝗔` proves, while `UniformHeightBound` is the whole substance of the note.

Everything else is proved.  The key step needs no monotonicity of exponentiation: once the
height `t` is bounded by a standard numeral it *is* a standard numeral `n`, and then `2^t` is the
standard numeral `2^n`, so the whole solution is standard and descends to `ℕ`.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

section

variable (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

instance models_isigma1 : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
  ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ 𝗣𝗔 inferInstance

instance models_peanoMinus : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  ModelsTheory.of_provably_subtheory V 𝗣𝗔⁻ 𝗣𝗔 inferInstance

end

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- `h(c) = t`: the note's height, the least `t` with `c ≤ 2^t`. -/
def Height (c t : V) : Prop := c ≤ pow 2 t ∧ ∀ s, s < t → ¬ c ≤ pow 2 s

/-- The height is *unique*: `Height c t` pins `t` down, it does not merely bound it.

This matters for reading `UniformHeightBound` below.  Were `Height` an upward-closed condition
("`c ≤ 2^t` for some `t`"), `HeightOfSolution` would be upward closed in `t`, and a uniform
standard bound on `t` would be equivalent to there being no solution at all — i.e. the
hypothesis would be the conclusion.  Minimality is what rules that out. -/
lemma Height.unique {c t t' : V} (h : Height c t) (h' : Height c t') : t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 t hlt)
  · exact heq
  · exact absurd h'.1 (h.2 t' hgt)

/-- The note's `P(t)`: some primitive solution of exponent at least four has height `t`. -/
def HeightOfSolution (t : V) : Prop :=
  ∃ x y z r : V, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 ≤ r ∧
    (∀ d : V, d ∣ x → d ∣ y → d ∣ z → d = 1) ∧
    pow x r + pow y r = pow z r ∧ Height (pow z r) t

variable (V)

/-- **§1.2, the exponent three.** -/
def ExponentThreeIn : Prop :=
  ∀ x y z : V, 0 < x → 0 < y → 0 < z → pow x 3 + pow y 3 ≠ pow z 3

/-- **§1.1, normalization.**  A solution of exponent at least four yields a *primitive* one
whose height bounds all of its data. -/
def NormalizationIn : Prop :=
  ∀ x y z r : V, 0 < x → 0 < y → 0 < z → 4 ≤ r → pow x r + pow y r = pow z r →
    ∃ x' y' z' r' t : V, 0 < x' ∧ 0 < y' ∧ 0 < z' ∧ 4 ≤ r' ∧
      (∀ d : V, d ∣ x' → d ∣ y' → d ∣ z' → d = 1) ∧
      pow x' r' + pow y' r' = pow z' r' ∧ Height (pow z' r') t ∧
      x' ≤ pow 2 t ∧ y' ≤ pow 2 t ∧ z' ≤ pow 2 t ∧ r' ≤ t

end FLTPA

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- `ExponentThreeIn` in every model of `𝗣𝗔`. -/
def ExponentThree : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔], ExponentThreeIn V

/-- `NormalizationIn` in every model of `𝗣𝗔`. -/
def Normalization : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔], NormalizationIn V

/-- **Theorem 1.3 (uniform height bound).**  A standard `b` bounds every height, in every model.

The note states this syntactically, as `∃ b, 𝗣𝗔 ⊢ ∀t (P(t) → t ≤ b̄)`.  What is assumed here is
the *semantic* form.  By soundness the note's form implies it — that is the content of
`standard_of_provable_bound` in `Bound.lean` — so this is the weaker of the two assumptions, and
the theorems below are correspondingly stronger.

Two caveats a reader should not have to dig for.  First, `Bound.lean` is proved for an arbitrary
`P`; it is *not* instantiated at `HeightOfSolution` here, because that would need `P` written out
as an explicit formula of `ℒₒᵣ`, which this development does not do.  So the link between the two
forms is the general lemma, not a verified instance of it.  Second, the models quantified over
are in `Type`, not an arbitrary universe. -/
def UniformHeightBound : Prop :=
  ∃ b : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
    ∀ t : V, HeightOfSolution t → t ≤ (b : V)

/-- A standard solution is a solution of every model. -/
lemma hasSolution_of_nat (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    HasSolution ℕ → HasSolution V := by
  rintro ⟨x, y, z, r, hx, hy, hz, hr, h⟩
  simp only [pow_nat] at h
  rw [Arithmetic.le_def] at hr
  have hr3 : 3 ≤ r := by omega
  refine ⟨(x : V), (y : V), (z : V), (r : V), by exact_mod_cast hx, by exact_mod_cast hy,
    by exact_mod_cast hz, by exact_mod_cast hr3, ?_⟩
  simp only [pow_natCast]
  exact_mod_cast congrArg (Nat.cast : ℕ → V) h

/-- Under the three hypotheses, a solution in any model descends to a standard one. -/
lemma nat_hasSolution_of_models (h3 : ExponentThree) (hnorm : Normalization)
    (b : ℕ) (hb : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∀ t : V, HeightOfSolution t → t ≤ (b : V))
    (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    HasSolution V → HasSolution ℕ := by
  rintro ⟨x, y, z, r, hx, hy, hz, hr, hsol⟩
  rcases hr.lt_or_eq with hlt | rfl
  · -- exponent at least four
    have hr4 : (4 : V) ≤ r := by
      have h := lt_iff_succ_le.mp hlt
      norm_num at h
      exact h
    obtain ⟨x', y', z', r', t, hx', hy', hz', hr', hgcd, hsol', hht, hxb, hyb, hzb, hrb⟩ :=
      hnorm V x y z r hx hy hz hr4 hsol
    -- the height is bounded by a standard numeral, hence is one
    have htb : t ≤ (b : V) :=
      hb V t ⟨x', y', z', r', hx', hy', hz', hr', hgcd, hsol', hht⟩
    obtain ⟨n, rfl⟩ := eq_nat_of_le_nat htb
    rw [pow_two_natCast] at hxb hyb hzb
    obtain ⟨n₁, rfl⟩ := eq_nat_of_le_nat hxb
    obtain ⟨n₂, rfl⟩ := eq_nat_of_le_nat hyb
    obtain ⟨n₃, rfl⟩ := eq_nat_of_le_nat hzb
    obtain ⟨n₄, rfl⟩ := eq_nat_of_le_nat hrb
    rw [pow_natCast, pow_natCast, pow_natCast] at hsol'
    have heq : n₁ ^ n₄ + n₂ ^ n₄ = n₃ ^ n₄ := by exact_mod_cast hsol'
    have h4 : (4 : ℕ) ≤ n₄ := by exact_mod_cast hr'
    exact ⟨n₁, n₂, n₃, n₄, by exact_mod_cast hx', by exact_mod_cast hy', by exact_mod_cast hz',
      Arithmetic.le_def.mpr (by omega), by simpa using heq⟩
  · exact absurd hsol (h3 V x y z hx hy hz)

/-- **Theorem 1.1, conditionally.**  Peano arithmetic decides Fermat's Last Theorem. -/
theorem decides_of_uniformBound (h3 : ExponentThree) (hnorm : Normalization)
    (hbound : UniformHeightBound) :
    (𝗣𝗔 ⊢ flt) ∨ (𝗣𝗔 ⊢ ∼flt) := by
  obtain ⟨b, hb⟩ := hbound
  by_cases hN : HasSolution ℕ
  · -- the standard search finds a solution: then every model has one
    right
    refine Arithmetic.complete.{0} _ _ fun V _ _ ↦ ?_
    have h : HasSolution V := hasSolution_of_nat V hN
    simpa [models_flt_iff] using h
  · -- it finds none: then no model has one
    left
    refine Arithmetic.complete.{0} _ _ fun V _ _ ↦ ?_
    rw [models_flt_iff]
    exact fun h ↦ hN (nat_hasSolution_of_models h3 hnorm b hb V h)

end FLTPA
