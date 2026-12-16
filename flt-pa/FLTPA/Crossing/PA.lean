module

public import FLTPA.Crossing.TestFormula
public import FLTPA.Crossing.Obstruction

/-!
# PA derivations for §6.2

The digit reduction and the implication between the two obstruction
sentences have no mathematical hypotheses. Applying the implication
requires the still unproved finite obstruction at the prescribed scales.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing.Arith

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def widthDef : ArithmeticSemisentence 5 :=
  “k t j n r. ∃ e, !subDef.val e (1+12*r+(t+1)*n) j ∧ !expDef.val k e”

@[simp] lemma eval_widthDef {k t j T r : V} :
    widthDef.Evalb ![k,t,j,T,r] ↔ k = testWidth t j T r := by
  simp [widthDef, sub_defined.iff, exp_defined_deltaZero.iff, testWidth, numeral_eq_natCast]

def badScalesDef : ArithmeticSemisentence 5 :=
  “a d t i j. ∀ n, t ≤ n → ∃ r < n, ∃ x y,
    !widthDef x 100 i n r ∧ !widthDef y 10000 j n r ∧
    (¬!ternary a d x ∨ ¬!ternary a d y)”

@[simp] lemma eval_badScalesDef {A D T i j : V} :
    badScalesDef.Evalb ![A,D,T,i,j] ↔ BadScales A D T i j := by
  simp [badScalesDef, compose_vector, BadScales, numeral_eq_natCast]

def failureDef : ArithmeticSemisentence 2 :=
  “a d. ∀ c b, ∃ k, 0 < k ∧ b ≤ k ∧ ¬!integer a d c k”

@[simp] lemma eval_failureDef {A D : V} :
    failureDef.Evalb ![A,D] ↔ NoCrossingAt A D := by
  simp [failureDef, NoCrossingAt]

/-- The factor of two in the denominator of the count compensates
for the four digit choices. -/
theorem provable_digit_reduction :
    𝗣𝗔 ⊢ “∀ a d c k, 0 < d → 0 < k → 2*d*(64+4*c*d) ≤ k →
      !integer (a+1) (2*d) c k → !ternary a d k” := by
  refine Arithmetic.complete.{0} _ _ (fun V _ _ ↦ ?_)
  simp [models_iff, numeral_eq_natCast]
  intro A D C k hd hk hc hg
  exact G.to_F hd hk hc hg

/-- PA proves the universal implication from the two lists to the
arithmetic crossing obstruction with specified constants. -/
theorem provable_implication :
    𝗣𝗔 ⊢ “∀ a d t i j, 0 < d → !badScalesDef a d t i j → !failureDef (a+1) (2*d)” := by
  refine Arithmetic.complete.{0} _ _ (fun V _ _ ↦ ?_)
  simp [models_iff, compose_vector]
  intro A D T i j hd h
  exact BadScales.noCrossing hd h

theorem provable_ternary_mono :
    𝗣𝗔 ⊢ “∀ a b d e k, 0 < d → 0 < k → a ≤ b → d ≤ e →
        !ternary b e k → !ternary a d k” := by
  refine Arithmetic.complete.{0} _ _ (fun V _ _ ↦ ?_)
  simp [models_iff]
  intro A B D E k hd hk ha hD h
  exact F.mono hd hk ha hD h

theorem provable_ternary_to_integer :
    𝗣𝗔 ⊢ “∀ a d k, !ternary a d k → !integer a d (a+4) k” := by
  refine Arithmetic.complete.{0} _ _ (fun V _ _ ↦ ?_)
  simp [models_iff]
  intro A D k h
  exact h.to_G

/-- The arithmetic content of the missing two-list theorem. The five
natural-number witnesses are chosen outside the PA proof. -/
def FiniteObstruction : Prop :=
  ∃ A D T i j : ℕ, 0 < A ∧ 0 < D ∧ 0 < T ∧ 0 < i ∧ 0 < j ∧
    𝗣𝗔 ⊢ “!badScalesDef ↑A ↑D ↑T ↑i ↑j”

def noCrossing : ArithmeticSentence :=
  “∃ a d, 0 < a ∧ 0 < d ∧ !failureDef a d”

theorem models_noCrossing_iff :
    V↓[ℒₒᵣ] ⊧ noCrossing ↔ ∃ A D : V, 0 < A ∧ 0 < D ∧ NoCrossingAt A D := by
  simp [noCrossing, models_iff]

/-- Corollary 6.4 conditional on Theorem 6.3. -/
theorem provable_noCrossing_of_finite (h : FiniteObstruction) : 𝗣𝗔 ⊢ noCrossing := by
  obtain ⟨A,D,T,i,j,_,hd,_,_,_,hp⟩ := h
  refine Arithmetic.complete.{0} _ _ (fun V _ _ ↦ models_noCrossing_iff.mpr ?_)
  have hh := consequence_iff'.mp (Theory.Proof.sound hp) V
  have hb : BadScales (A:V) (D:V) (T:V) (i:V) (j:V) := by
    simpa [models_iff, compose_vector, numeral_eq_natCast] using hh
  have hd' : 0 < (D:V) := by exact_mod_cast hd
  exact ⟨_, _, by simp, mul_pos (by simp) hd', hb.noCrossing hd'⟩

end FLTPA.Crossing.Arith
