module

public import FLTPA.Induction

/-!
# Internal summation

A width in a model of PA need not be a standard natural. We code an
initial segment of a definable function by a single element of the model.
The partial sums are computed by primitive recursion on that code.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Internal

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A numerical function with a Σ₁ graph, allowing parameters from the model. -/
abbrev Numeric (f : V → V) : Prop := 𝚺ᴬ₁-Function₁ f

/-- Tabulate a function up to a possibly nonstandard length. The correctness
lemma requires definability. -/
noncomputable def table (n : V) (f : V → V) : V :=
  Classical.epsilon (fun s : V ↦ ∀ i < n, znth s i = f i)

lemma table_spec {f : V → V} (hf : Numeric f) (n : V) :
    ∀ i < n, znth (table n f) i = f i := by
  refine Classical.epsilon_spec (p := fun s : V ↦ ∀ i < n, znth s i = f i) ?_
  obtain ⟨s, hs, hl, h⟩ := sigmaOne_skolem_seq (R := fun i y ↦ y = f i)
    (by definability) (l := n) (fun i _ ↦ ⟨f i, rfl⟩)
  exact ⟨s, fun i hi ↦ h i _ (hs.znth (hl.symm ▸ hi))⟩

def prefixBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y s. y = 0”
  succ := .mkSigma “u z i s. ∃ x, !znthDef x s i ∧ u = z + x”

noncomputable def prefixConstruction (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    PR.Construction V prefixBlueprint where
  zero _ := 0
  succ v i z := z + znth (v 0) i
  zero_defined := by constructor; intro v; simp [prefixBlueprint]
  succ_defined := by constructor; intro v; simp [prefixBlueprint, znth_defined.iff]

noncomputable def prefixSum (n s : V) : V :=
  (prefixConstruction V).result ![s] n

@[simp] lemma prefixSum_zero (s : V) : prefixSum 0 s = 0 := by
  simp [prefixSum, prefixConstruction]

@[simp] lemma prefixSum_succ (s i : V) :
    prefixSum (i+1) s = prefixSum i s + znth s i := by
  simp [prefixSum, prefixConstruction]

instance prefixSum_defined : 𝚺ᴬ₁-Function₂ (prefixSum : V → V → V)
    via prefixBlueprint.resultDef := by
  constructor
  intro v
  simpa [prefixSum, Matrix.constant_eq_singleton] using
    (prefixConstruction V).result_defined_iff (v := v)

instance prefixSum_definable : 𝚺ᴬ₁-Function₂ (prefixSum : V → V → V) :=
  prefixSum_defined.to_definable

/-- Bounded induction even when the endpoint is externally nonstandard. -/
@[elab_as_elim]
lemma initial_induction {P : V → Prop} (n : V) (hp : 𝚺ᴬ₁-Predicate P)
    (zero : P 0) (succ : ∀ i < n, P i → P (i+1)) : P n := by
  have hh : ∀ i, i ≤ n → P i := by
    refine pa_induction ?_ (fun _ ↦ zero) ?_
    · obtain ⟨φ,hφ⟩ := hp.definable
      have h : ∀ x, P x ↔ φ.val.Eval ![x] id := fun x ↦ (hφ ![x]).symm
      exact ⟨“x. x ≤ &n → !φ.val x”, fun x ↦ by simp [h]⟩
    · intro i ih h
      have hi := succ_le_iff_lt.mp h
      exact succ i hi (ih hi.le)
  exact hh n (le_refl n)

lemma prefixSum_congr {s t : V} (n : V) (h : ∀ i < n, znth s i = znth t i) :
    prefixSum n s = prefixSum n t := by
  refine initial_induction (P := fun i ↦ prefixSum i s = prefixSum i t) n ?_ ?_ ?_
  · definability
  · simp
  · intro i hi ih
    rw [prefixSum_succ, prefixSum_succ, h i hi, ih]

noncomputable def sum (n : V) (f : V → V) : V := prefixSum n (table n f)

@[simp] lemma sum_zero (f : V → V) : sum 0 f = 0 := by simp [sum]

lemma sum_eq {f : V → V} (hf : Numeric f) {n s : V} (hs : ∀ i < n, znth s i = f i) :
    sum n f = prefixSum n s :=
  prefixSum_congr n (fun i hi ↦ (table_spec hf n i hi).trans (hs i hi).symm)

lemma sum_succ {f : V → V} (hf : Numeric f) (n : V) : sum (n+1) f = sum n f + f n := by
  have h := table_spec hf (n+1)
  have he := sum_eq hf (n := n) (s := table (n+1) f) (fun i hi ↦ h i (lt_succ_iff_le.mpr hi.le))
  rw [he, sum, prefixSum_succ, h n (by simp)]

/-- Pair the external parameter and the index into a single argument. -/
abbrev Numeric₂ (f : V → V → V) : Prop :=
  Numeric (fun w : V ↦ f (π₁ w) (π₂ w))

lemma Numeric₂.apply {f : V → V → V} (hf : Numeric₂ f) {g h : V → V}
    (hg : Numeric g) (hh : Numeric h) : Numeric (fun i ↦ f (g i) (h i)) := by
  let d := fun w : V ↦ f (π₁ w) (π₂ w)
  have hd : Numeric d := hf
  have he (q : V → V) (hq : Numeric q) : Numeric (fun i ↦ q ⟪g i,h i⟫) := by definability
  simpa only [d, pi₁_pair, pi₂_pair] using he d hd

lemma Numeric₂.left {f : V → V → V} (hf : Numeric₂ f) (x : V) : Numeric (f x) :=
  hf.apply (g := fun _ ↦ x) (h := fun i ↦ i) (by definability) (by definability)

lemma Numeric₂.sum_family {f : V → V → V} (hf : Numeric₂ f) {n : V → V} (hn : Numeric n) :
    Numeric (fun x ↦ sum (n x) (f x)) := by
  let d := fun w : V ↦ f (π₁ w) (π₂ w)
  have hd : Numeric d := hf
  have h (q : V → V) (hq : Numeric q) : 𝚺ᴬ₁-Relation (fun y x ↦
      ∃ s, (∀ i < n x, znth s i = q ⟪x,i⟫) ∧
      y = prefixSum (n x) s) := by definability
  apply (h d hd).of_iff
  intro v
  change v 0 = sum (n (v 1)) (f (v 1)) ↔ ∃ s,
    (∀ i < n (v 1), znth s i = d ⟪v 1,i⟫) ∧ v 0 = prefixSum (n (v 1)) s
  simp only [d, pi₁_pair, pi₂_pair]
  constructor
  · intro he
    exact ⟨_, table_spec (hf.left _) _, he⟩
  · rintro ⟨s, hs, he⟩
    exact he.trans (sum_eq (hf.left _) hs).symm

lemma Numeric.prefixes {f : V → V} (hf : Numeric f) : Numeric (fun n ↦ sum n f) := by
  have hd : Numeric₂ (fun _ ↦ f) := by unfold Numeric₂; definability
  exact hd.sum_family (n := fun n ↦ n) (by definability)

lemma sum_congr {f g : V → V} (hf : Numeric f) (hg : Numeric g) {n : V}
    (h : ∀ i < n, f i = g i) : sum n f = sum n g :=
  sum_eq hf (fun i hi ↦ (table_spec hg n i hi).trans (h i hi).symm)

lemma sum_le {f g : V → V} (hf : Numeric f) (hg : Numeric g) {n : V}
    (h : ∀ i < n, f i ≤ g i) : sum n f ≤ sum n g := by
  refine initial_induction (P := fun i ↦ sum i f ≤ sum i g) n ?_ ?_ ?_
  · have aux {a b : V → V} (ha : Numeric a) (hb : Numeric b) :
        𝚺ᴬ₁-Predicate (fun i ↦ a i ≤ b i) := by definability
    exact aux hf.prefixes hg.prefixes
  · simp
  · intro i hi ih
    rw [sum_succ hf, sum_succ hg]
    exact add_le_add ih (h i hi)

lemma sum_add {f g : V → V} (hf : Numeric f) (hg : Numeric g) (n : V) :
    sum n (fun i ↦ f i + g i) = sum n f + sum n g := by
  have h : Numeric (fun i ↦ f i + g i) := by definability
  induction n using ISigma1.sigma1_succ_induction
  · have aux {a b c : V → V} (ha : Numeric a) (hb : Numeric b) (hc : Numeric c) :
        𝚺ᴬ₁-Predicate (fun i ↦ a i = b i + c i) := by definability
    exact aux h.prefixes hf.prefixes hg.prefixes
  case zero => simp
  case succ i ih => rw [sum_succ h, sum_succ hf, sum_succ hg, ih]; ring

end FLTPA.Internal
