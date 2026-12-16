module

public import FLTPA.Crossing.PA
public import FLTPA.Crossing.Blocks

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing.Arith

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def fitsDef : ArithmeticSemisentence 3 :=
  “c q k. ∀ r < q, ∃ u v p, !rowDef u v p c r ∧ u+v ≤ k”

@[simp] lemma eval_fitsDef {c k : V} :
    fitsDef.Evalb ![c,(Code.decode c).n,k] ↔ (Code.decode c).Fits k := by
  simp [fitsDef, compose_vector, Trial.Fits]

def blockDef : ArithmeticSemisentence 4 :=
  “a h b n. ∃ l c q m, !lengthDef q c ∧ !expDef.val m n ∧ q ≤ m*m ∧
    !fitsDef c q (b*n) ∧ !boundDef c q (b*n) (h*n) ∧ !closeDef c (b*n) l (a*n)”

@[simp] theorem eval_blockDef {a C b n : V} :
    blockDef.Evalb ![a,C,b,n] ↔ BlockTest a C b n := by
  simp [blockDef, compose_vector, exp_defined_deltaZero.iff]
  constructor
  · rintro ⟨L,c,hs,hf,he,hc⟩
    exact ⟨L,Code.decode c,hs,hf,he,hc⟩
  · rintro ⟨L,s,hs,hf,he,hc⟩
    obtain ⟨c,h⟩ := Trial.exists_code hf
    exact ⟨L,c,h.length.trans_le hs,h.fits hf,h.bounded he,h.close hc⟩

def powerComparisonDef : ArithmeticSemisentence 1 :=
  “b. ∀ a, 0 < a → ∃ c t, ∀ m n, !expDef.val n m → t < n → !blockDef a c b n”

@[simp] theorem eval_powerComparisonDef {b : V} :
    powerComparisonDef.Evalb ![b] ↔ PowerComparison b := by
  simp [powerComparisonDef, exp_defined_deltaZero.iff, PowerComparison]

theorem provable_exact_blocks :
    𝗣𝗔 ⊢ “∀ a d t i j e b, 0 < d → !badScalesDef a d t i j →
      !expDef.val b e → 4*d ≤ b → ¬!powerComparisonDef b” := by
  refine Arithmetic.complete.{0} _ _ (fun V _ _ ↦ ?_)
  simp [models_iff, compose_vector, exp_defined_deltaZero.iff]
  intro A D T i j e b hd h hb he
  subst b
  exact h.not_powerComparison hd he

/-- A standard block size between `4D` and `8D` suffices. -/
lemma dyadic_block {D : ℕ} (hD : 0 < D) : ∃ e : ℕ, 4*D ≤ 2^e ∧ 2^e < 8*D := by
  have hex : ∃ e : ℕ, 4*D ≤ 2^e := ⟨4*D, Nat.lt_two_pow_self.le⟩
  obtain ⟨e,hlo,he⟩ : ∃ e : ℕ, 4*D ≤ 2^e ∧ ∀ i < e, ¬ 4*D ≤ 2^i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h ↦ Nat.find_min hex h⟩
  refine ⟨e, hlo, ?_⟩
  cases e with
  | zero => simp at hlo; omega
  | succ e =>
    have hh : 2^e < 4*D := Nat.lt_of_not_ge (he e (by simp))
    rw [_root_.pow_succ]
    omega

/-- A single standard choice of block size rules out comparisons
in every PA model, assuming the two-list obstruction. -/
theorem provable_noncomparison_of_finite (h : FiniteObstruction) :
    ∃ b : ℕ, 0 < b ∧ 𝗣𝗔 ⊢ “¬!powerComparisonDef ↑b” := by
  obtain ⟨A,D,T,i,j,_,hd,_,_,_,hp⟩ := h
  obtain ⟨e,he,_⟩ := dyadic_block hd
  refine ⟨2^e, by exact Nat.pow_pos (by decide), Arithmetic.complete.{0} _ _ (fun V _ _ ↦ ?_)⟩
  have hh := consequence_iff'.mp (Theory.Proof.sound hp) V
  have hb : BadScales (A:V) (D:V) (T:V) (i:V) (j:V) := by
    simpa [models_iff, compose_vector, numeral_eq_natCast] using hh
  have hp' : Exp.exp (e:V) = ((2^e : ℕ):V) := by rw [← pow_two_exp, pow_two_natCast]
  have he' : 4*(D:V) ≤ Exp.exp (e:V) := by rw [hp']; exact_mod_cast he
  have hn := hb.not_powerComparison (by exact_mod_cast hd) he'
  rw [hp'] at hn
  simpa [models_iff, numeral_eq_natCast] using hn

end FLTPA.Crossing.Arith
