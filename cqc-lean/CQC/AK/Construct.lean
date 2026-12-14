import CQC.AK.Cover
import Mathlib.Logic.Encodable.Pi

/-!
# Lemma 3, part 4: the extension for a rational law

For a family `X` with rational law `c / ∑ c`, the uniform law on the type class `T0 c m` gives a
family `akRV` whose old variables are the sequences of the old variables, together with a new
variable `a`: the first index, in a covering list `f` of `V`-sequences, of a sequence with the
correct joint type with the `U`-sequence. The entropy facts of the note:

* `akRV_old`: `H(T) = log₂ |Tm(X_T)|` for old `T` (uniform marginals);
* `akRV_UA`: `H(U a) = H(U)` (`a` is a function of `U`);
* `akRV_A_le`: `H(a | T) ≤ log₂ L`;
* `akRV_BA_le`: `H(B | a) ≤ log₂ (|Tm(X_B, X_V)| / |Tm(X_V)|)` for `B ⊆ U`;
* `akRV_UBA_le`: `H(U | B a) ≤ log₂ (|Tm(X_U, X_V)| / |Tm(X_B, X_V)|)` for `B ⊆ U`.
-/

open Finset Filter Topology

namespace CQC.AK

variable {α : Type} [DecidableEq α] (X : FinRV α) [DecidableEq X.Ω] (c : X.Ω → ℕ) (m : ℕ)
  (a : α) (S₀ U₀ V₀ : Finset α)

/-- The pair `ω ↦ (X_B(ω), X_V(ω))`. -/
def pairB (B : Finset α) (ω : X.Ω) : (B → ℕ) × (V₀ → ℕ) := (X.joint B ω, X.joint V₀ ω)

/-- Pairing two sequences. -/
def zipS {n : ℕ} {γ δ : Type} (u : Fin n → γ) (v : Fin n → δ) : Fin n → γ × δ :=
  fun i => (u i, v i)

/-- A `U`-sequence and a `V`-sequence have the correct joint type. -/
def Compat (u : Fin (m * ∑ ω, c ω) → (U₀ → ℕ)) (v : Fin (m * ∑ ω, c ω) → (V₀ → ℕ)) : Prop :=
  zipS u v ∈ Tm c m (pairB X V₀ U₀)

instance (u : Fin (m * ∑ ω, c ω) → (U₀ → ℕ)) : DecidablePred (Compat X c m U₀ V₀ u) := by
  unfold Compat; infer_instance

variable (L : ℕ) (f : Fin L → (Fin (m * ∑ ω, c ω) → (V₀ → ℕ)))

/-- **The new observation**: the first index in the list `f` compatible with the `U`-sequence. -/
noncomputable def idx (u : Fin (m * ∑ ω, c ω) → (U₀ → ℕ)) : ℕ := by
  classical
  exact if h : ∃ j, ∃ hj : j < L, Compat X c m U₀ V₀ u (f ⟨j, hj⟩) then Nat.find h else 0

theorem idx_spec {u : Fin (m * ∑ ω, c ω) → (U₀ → ℕ)} (h : ∃ i, Compat X c m U₀ V₀ u (f i)) :
    ∃ hj : idx X c m U₀ V₀ L f u < L, Compat X c m U₀ V₀ u (f ⟨idx X c m U₀ V₀ L f u, hj⟩) := by
  classical
  have h' : ∃ j, ∃ hj : j < L, Compat X c m U₀ V₀ u (f ⟨j, hj⟩) := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i.1, i.2, hi⟩
  unfold idx
  rw [dite_eq_left h']
  exact Nat.find_spec h'

/-- **The extended family**: uniform on the type class; old variables are the sequences of the old
variables (coded in `ℕ`); the new variable `a` is the first compatible index. -/
noncomputable def akRV : FinRV α where
  Ω := {s // s ∈ T0 c m}
  fin := inferInstance
  p := fun _ => 1 / ((T0 c m).card : ℝ)
  p_nonneg := fun _ => by positivity
  p_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have : ((T0 c m).card : ℝ) ≠ 0 := by exact_mod_cast (T0_card_pos c m).ne'
    field_simp
  val := fun ℓ s => if ℓ = a then idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i))
    else if ℓ ∈ S₀ then Encodable.encode (fun i => X.val ℓ (s.1 i)) else 0
  support := insert a S₀
  const := by
    intro ℓ hℓ ω ω'
    have h1 : ℓ ≠ a := fun h => hℓ (h ▸ mem_insert_self _ _)
    have h2 : ℓ ∉ S₀ := fun h => hℓ (mem_insert_of_mem h)
    simp [h1, h2]

variable {X c m a S₀ U₀ V₀ L f}

theorem akRV_val_old (haS : a ∉ S₀) {ℓ : α} (hℓ : ℓ ∈ S₀) (s : (akRV X c m a S₀ U₀ V₀ L f).Ω) :
    (akRV X c m a S₀ U₀ V₀ L f).val ℓ s = Encodable.encode (fun i => X.val ℓ (s.1 i)) := by
  have h1 : ℓ ≠ a := fun h => haS (h ▸ hℓ)
  show (if ℓ = a then _ else if ℓ ∈ S₀ then _ else 0) = _
  rw [ite_eq_right h1, ite_eq_left hℓ]

theorem akRV_val_a (s : (akRV X c m a S₀ U₀ V₀ L f).Ω) :
    (akRV X c m a S₀ U₀ V₀ L f).val a s = idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)) := by
  show (if a = a then _ else _) = _
  rw [ite_eq_left rfl]

/-- Old joint values of the extension are the sequences of old joint values. -/
theorem akRV_joint_old_iff (haS : a ∉ S₀) {T : Finset α} (hT : T ⊆ S₀)
    (s s' : (akRV X c m a S₀ U₀ V₀ L f).Ω) :
    (akRV X c m a S₀ U₀ V₀ L f).joint T s' = (akRV X c m a S₀ U₀ V₀ L f).joint T s ↔
      (fun i => X.joint T (s'.1 i)) = (fun i => X.joint T (s.1 i)) := by
  constructor
  · intro h
    funext i ℓ
    have := congrFun h ℓ
    simp only [FinRV.joint] at this
    rw [akRV_val_old haS (hT ℓ.2), akRV_val_old haS (hT ℓ.2)] at this
    exact congrFun (Encodable.encode_injective this) i
  · intro h
    funext ℓ
    simp only [FinRV.joint]
    rw [akRV_val_old haS (hT ℓ.2), akRV_val_old haS (hT ℓ.2)]
    congr 1
    funext i
    exact congrFun (congrFun h i) ℓ

/-- Filters over the subtype of a finset. -/
theorem card_filter_subtype {γ : Type} (A : Finset γ) (P : γ → Prop) [DecidablePred P] :
    (univ.filter fun s : {x // x ∈ A} => P s.1).card = (A.filter P).card := by
  apply Finset.card_bij (fun s _ => s.1)
  · intro s hs
    exact mem_filter.mpr ⟨s.2, (mem_filter.mp hs).2⟩
  · intro s _ s' _ h
    exact Subtype.ext h
  · intro x hx
    exact ⟨⟨x, (mem_filter.mp hx).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩

/-- **Old coordinates**: the entropy of an old joint variable is `log₂` of the size of its
marginal type class (the marginal sequence is uniform on it). -/
theorem akRV_old (haS : a ∉ S₀) {T : Finset α} (hT : T ⊆ S₀) :
    (akRV X c m a S₀ U₀ V₀ L f).entropy T = Real.logb 2 (Tm c m (X.joint T)).card := by
  rw [FinRV.entropy_eq_Hc]
  rw [Hc_congr _ _ (fun s : (akRV X c m a S₀ U₀ V₀ L f).Ω => fun i => X.joint T (s.1 i))
    (fun s s' => akRV_joint_old_iff haS hT s s')]
  have hT0 := T0_card_pos c m
  -- all fibres have `|T0| / |Tm|` elements
  have hfib : ∀ s : (akRV X c m a S₀ U₀ V₀ L f).Ω,
      (univ.filter fun s' : (akRV X c m a S₀ U₀ V₀ L f).Ω =>
        (fun i => X.joint T (s'.1 i)) = (fun i => X.joint T (s.1 i))).card *
        (Tm c m (X.joint T)).card = (T0 c m).card := by
    intro s
    have h1 := card_filter_subtype (T0 c m)
      (fun t => (fun i => X.joint T (t i)) = (fun i => X.joint T (s.1 i)))
    have h2 := fiber_card_mul (c := c) (m := m) (id : X.Ω → X.Ω) (X.joint T)
      (t₂ := fun i => X.joint T (s.1 i)) (by
        rw [show X.joint T ∘ id = X.joint T from rfl]
        exact mem_image.mpr ⟨s.1, s.2, rfl⟩)
    rw [Tm_id] at h2
    rw [show X.joint T ∘ id = X.joint T from rfl] at h2
    have h3 : (univ.filter fun s' : (akRV X c m a S₀ U₀ V₀ L f).Ω =>
        (fun i => X.joint T (s'.1 i)) = (fun i => X.joint T (s.1 i))).card =
        ((T0 c m).filter fun t => X.joint T ∘ t = fun i => X.joint T (s.1 i)).card := h1
    rw [h3]
    exact h2
  have hTm : 0 < (Tm c m (X.joint T)).card := by
    rcases Nat.eq_zero_or_pos (Tm c m (X.joint T)).card with h0 | h0
    · obtain ⟨s₀, hs₀⟩ := T0_nonempty c m
      have := hfib ⟨s₀, hs₀⟩
      rw [h0, mul_zero] at this
      omega
    · exact h0
  set F := (T0 c m).card / (Tm c m (X.joint T)).card with hF
  have hF' : ∀ s : (akRV X c m a S₀ U₀ V₀ L f).Ω,
      (univ.filter fun s' : (akRV X c m a S₀ U₀ V₀ L f).Ω =>
        (fun i => X.joint T (s'.1 i)) = (fun i => X.joint T (s.1 i))).card = F := by
    intro s
    rw [hF]
    exact (Nat.div_eq_of_eq_mul_left hTm (hfib s).symm).symm
  have hcardΩ : Fintype.card (akRV X c m a S₀ U₀ V₀ L f).Ω = (T0 c m).card := Fintype.card_coe _
  have hp : (akRV X c m a S₀ U₀ V₀ L f).p =
      fun _ => 1 / (Fintype.card (akRV X c m a S₀ U₀ V₀ L f).Ω : ℝ) := by
    rw [hcardΩ]; rfl
  rw [hp, Hc_uniform _ F hF' (by rw [hcardΩ]; exact hT0), hcardΩ]
  congr 1
  have hFm : (F : ℝ) * (Tm c m (X.joint T)).card = (T0 c m).card := by
    obtain ⟨s₀, hs₀⟩ := T0_nonempty c m
    have := hfib ⟨s₀, hs₀⟩
    rw [hF' ⟨s₀, hs₀⟩] at this
    exact_mod_cast this
  have hFpos : (F : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hFm
    have : (0 : ℝ) < (T0 c m).card := by exact_mod_cast hT0
    linarith
  field_simp
  linarith

/-- The joint value of `a` is the first compatible index. -/
theorem akRV_joint_a_eq {s s' : (akRV X c m a S₀ U₀ V₀ L f).Ω} {T : Finset α} (haT : a ∈ T)
    (h : (akRV X c m a S₀ U₀ V₀ L f).joint T s' = (akRV X c m a S₀ U₀ V₀ L f).joint T s) :
    idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s'.1 i)) =
      idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)) := by
  have := congrFun h ⟨a, haT⟩
  simp only [FinRV.joint] at this
  rwa [akRV_val_a, akRV_val_a] at this

/-- Restricting an equality of joint values. -/
theorem joint_eq_of_subset {Y : FinRV α} {T T' : Finset α} (hTT : T ⊆ T') {s s' : Y.Ω}
    (h : Y.joint T' s' = Y.joint T' s) : Y.joint T s' = Y.joint T s := by
  funext ℓ
  exact congrFun h ⟨ℓ.1, hTT ℓ.2⟩

/-- **`a` is a function of `U`**: `H(U a) = H(U)`. -/
theorem akRV_UA (haS : a ∉ S₀) (hU : U₀ ⊆ S₀) :
    (akRV X c m a S₀ U₀ V₀ L f).entropy (insert a U₀) = (akRV X c m a S₀ U₀ V₀ L f).entropy U₀ := by
  rw [FinRV.entropy_eq_Hc, FinRV.entropy_eq_Hc]
  apply Hc_congr
  intro s s'
  constructor
  · exact joint_eq_of_subset (subset_insert _ _)
  · intro h
    have hseq := (akRV_joint_old_iff haS hU s s').mp h
    funext ℓ
    by_cases hℓ : ℓ.1 = a
    · obtain ⟨ℓ, hℓm⟩ := ℓ
      simp only at hℓ
      subst hℓ
      simp only [FinRV.joint]
      rw [akRV_val_a, akRV_val_a, hseq]
    · have hℓU : ℓ.1 ∈ U₀ := by
        rcases mem_insert.mp ℓ.2 with h' | h'
        · exact absurd h' hℓ
        · exact h'
      exact congrFun h ⟨ℓ.1, hℓU⟩

variable (hcov : ∀ u ∈ Tm c m (X.joint U₀), ∃ i, Compat X c m U₀ V₀ u (f i))

include hcov in
theorem idx_lt (s : (akRV X c m a S₀ U₀ V₀ L f).Ω) :
    ∃ hj : idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)) < L,
      Compat X c m U₀ V₀ (fun i => X.joint U₀ (s.1 i))
        (f ⟨idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)), hj⟩) :=
  idx_spec X c m U₀ V₀ L f (hcov _ (mem_image.mpr ⟨s.1, s.2, rfl⟩))

include hcov in
/-- **`H(a | T) ≤ log₂ L`**: `a` takes at most `L` values. -/
theorem akRV_A_le (hCS : CondSupport α) (T : Finset α) :
    (akRV X c m a S₀ U₀ V₀ L f).entropy ({a} ∪ T) - (akRV X c m a S₀ U₀ V₀ L f).entropy T ≤
      Real.logb 2 L := by
  apply hCS
  intro s
  calc _ ≤ ((range L).image fun j => (fun _ : ({a} : Finset α) => j)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨s', -, rfl⟩ := mem_image.mp hy
        obtain ⟨hj, -⟩ := idx_lt hcov s'
        refine mem_image.mpr ⟨_, mem_range.mpr hj, ?_⟩
        funext ℓ
        obtain ⟨ℓ, hℓ⟩ := ℓ
        rw [mem_singleton] at hℓ
        subst hℓ
        simp only [FinRV.joint]
        rw [akRV_val_a]
    _ ≤ (range L).card := Finset.card_image_le
    _ = L := Finset.card_range L

/-- Old joint values, explicitly. -/
theorem akRV_joint_old (haS : a ∉ S₀) {T : Finset α} (hT : T ⊆ S₀)
    (s : (akRV X c m a S₀ U₀ V₀ L f).Ω) :
    (akRV X c m a S₀ U₀ V₀ L f).joint T s =
      fun ℓ => Encodable.encode (fun i => X.joint T (s.1 i) ℓ) := by
  funext ℓ
  simp only [FinRV.joint]
  rw [akRV_val_old haS (hT ℓ.2)]

/-- The number of values of an old joint variable on a set of outcomes is at most the number of
the corresponding sequences. -/
theorem card_image_joint_le (haS : a ∉ S₀) {T : Finset α} (hT : T ⊆ S₀)
    (F : Finset (akRV X c m a S₀ U₀ V₀ L f).Ω) :
    (F.image ((akRV X c m a S₀ U₀ V₀ L f).joint T)).card ≤
      (F.image fun s => fun i => X.joint T (s.1 i)).card := by
  have : F.image ((akRV X c m a S₀ U₀ V₀ L f).joint T) =
      (F.image fun s => fun i => X.joint T (s.1 i)).image
        (fun t => fun ℓ : T => Encodable.encode (fun i => t i ℓ)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro s _
    exact akRV_joint_old haS hT s
  rw [this]
  exact card_image_le

/-- Restriction of the `U`-part of a pair to `B ⊆ U`. -/
def restrB {B : Finset α} (hB : B ⊆ U₀) (p : (U₀ → ℕ) × (V₀ → ℕ)) : (B → ℕ) × (V₀ → ℕ) :=
  (fun ℓ => p.1 ⟨ℓ.1, hB ℓ.2⟩, p.2)

theorem compat_restr {B : Finset α} (hB : B ⊆ U₀) {u : Fin (m * ∑ ω, c ω) → (U₀ → ℕ)}
    {v : Fin (m * ∑ ω, c ω) → (V₀ → ℕ)} (h : Compat X c m U₀ V₀ u v) :
    zipS (fun i => fun ℓ : B => u i ⟨ℓ.1, hB ℓ.2⟩) v ∈ Tm c m (pairB X V₀ B) := by
  have e1 : restrB hB ∘ zipS u v = zipS (fun i => fun ℓ : B => u i ⟨ℓ.1, hB ℓ.2⟩) v := rfl
  have e2 : restrB hB ∘ pairB X V₀ U₀ = pairB X V₀ B := rfl
  rw [← e1, ← e2, Tm_comp]
  exact mem_image_of_mem _ h

include hcov in
/-- On a fibre of `a`, the listed `V`-sequence of `s` is compatible with the `U`-sequence of `s'`. -/
theorem compat_of_idx_eq {s s' : (akRV X c m a S₀ U₀ V₀ L f).Ω}
    (hidx : idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s'.1 i)) =
      idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)))
    (hi : idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)) < L) :
    Compat X c m U₀ V₀ (fun i => X.joint U₀ (s'.1 i))
      (f ⟨idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)), hi⟩) := by
  obtain ⟨hj', hcomp'⟩ := idx_lt hcov s'
  have e : (⟨idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s'.1 i)), hj'⟩ : Fin L) =
      ⟨idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)), hi⟩ := Fin.ext hidx
  rwa [e] at hcomp'

include hcov in
/-- **`H(B | a) ≤ log₂ (|Tm(X_B, X_V)| / |Tm(X_V)|)`** for `B ⊆ U`: given `a`, the
`B`-sequence has the correct joint type with the listed `V`-sequence. -/
theorem akRV_BA_le (hCS : CondSupport α) (haS : a ∉ S₀) (hU : U₀ ⊆ S₀)
    (hfV : ∀ i, f i ∈ Tm c m (X.joint V₀)) {B : Finset α} (hB : B ⊆ U₀) :
    (akRV X c m a S₀ U₀ V₀ L f).entropy (B ∪ {a}) - (akRV X c m a S₀ U₀ V₀ L f).entropy {a} ≤
      Real.logb 2 ((Tm c m (pairB X V₀ B)).card / (Tm c m (X.joint V₀)).card : ℝ) := by
  set M := (Tm c m (pairB X V₀ B)).card / (Tm c m (X.joint V₀)).card with hM
  have hV0 : 0 < (Tm c m (X.joint V₀)).card := card_pos.mpr ((T0_nonempty c m).image _)
  have hfib : ∀ t₂ ∈ Tm c m (X.joint V₀),
      ((Tm c m (pairB X V₀ B)).filter (fun w => Prod.snd ∘ w = t₂)).card = M := by
    intro t₂ h₂
    rw [hM]
    exact (Nat.div_eq_of_eq_mul_left hV0
      (fiber_card_mul (pairB X V₀ B) Prod.snd (t₂ := t₂) h₂).symm).symm
  have hMr : (M : ℝ) = (Tm c m (pairB X V₀ B)).card / (Tm c m (X.joint V₀)).card := by
    obtain ⟨t₂, h₂⟩ := (T0_nonempty c m).image (fun s => X.joint V₀ ∘ s)
    have := fiber_card_mul (pairB X V₀ B) Prod.snd (t₂ := t₂) h₂
    rw [hfib t₂ h₂] at this
    rw [eq_div_iff (by exact_mod_cast hV0.ne')]
    exact_mod_cast this
  rw [← hMr]
  apply hCS
  intro s
  obtain ⟨hi, -⟩ := idx_lt hcov s
  calc _ ≤ ((univ.filter fun s' : (akRV X c m a S₀ U₀ V₀ L f).Ω =>
          (akRV X c m a S₀ U₀ V₀ L f).joint {a} s' = (akRV X c m a S₀ U₀ V₀ L f).joint {a} s).image
          (fun s' => fun i => X.joint B (s'.1 i))).card :=
        card_image_joint_le haS (hB.trans hU) _
    _ ≤ ((Tm c m (pairB X V₀ B)).filter (fun w => Prod.snd ∘ w =
          f ⟨idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)), hi⟩)).card := by
        apply card_le_card_of_injOn (fun b => zipS b
          (f ⟨idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)), hi⟩))
        · intro b hb
          rw [Finset.mem_coe] at hb ⊢
          obtain ⟨s', hs', rfl⟩ := mem_image.mp hb
          have hidx := akRV_joint_a_eq (mem_singleton_self a) (mem_filter.mp hs').2
          exact mem_filter.mpr ⟨compat_restr hB (compat_of_idx_eq hcov hidx hi), rfl⟩
        · intro b _ b' _ h
          funext i
          exact congrArg Prod.fst (congrFun h i)
    _ = M := hfib _ (hfV _)

include hcov in
/-- **`H(U | B a) ≤ log₂ (|Tm(X_U, X_V)| / |Tm(X_B, X_V)|)`** for `B ⊆ U`: given `B` and `a`, the
`U`-sequence lies in a fibre of the restriction map between joint type classes. -/
theorem akRV_UBA_le (hCS : CondSupport α) (haS : a ∉ S₀) (hU : U₀ ⊆ S₀)
    {B : Finset α} (hB : B ⊆ U₀) :
    (akRV X c m a S₀ U₀ V₀ L f).entropy (insert a U₀) -
        (akRV X c m a S₀ U₀ V₀ L f).entropy (B ∪ {a}) ≤
      Real.logb 2 ((Tm c m (pairB X V₀ U₀)).card / (Tm c m (pairB X V₀ B)).card : ℝ) := by
  set M := (Tm c m (pairB X V₀ U₀)).card / (Tm c m (pairB X V₀ B)).card with hM
  have hB0 : 0 < (Tm c m (pairB X V₀ B)).card := card_pos.mpr ((T0_nonempty c m).image _)
  have e2 : restrB hB ∘ pairB X V₀ U₀ = pairB X V₀ B := rfl
  have hfib : ∀ t₂ ∈ Tm c m (pairB X V₀ B),
      ((Tm c m (pairB X V₀ U₀)).filter (fun w => restrB hB ∘ w = t₂)).card = M := by
    intro t₂ h₂
    rw [hM]
    have := fiber_card_mul (pairB X V₀ U₀) (restrB hB) (t₂ := t₂) (by rw [e2]; exact h₂)
    rw [e2] at this
    exact (Nat.div_eq_of_eq_mul_left hB0 this.symm).symm
  have hMr : (M : ℝ) = (Tm c m (pairB X V₀ U₀)).card / (Tm c m (pairB X V₀ B)).card := by
    obtain ⟨t₂, h₂⟩ := (T0_nonempty c m).image (fun s => pairB X V₀ B ∘ s)
    have := fiber_card_mul (pairB X V₀ U₀) (restrB hB) (t₂ := t₂) (by rw [e2]; exact h₂)
    rw [e2, hfib t₂ h₂] at this
    rw [eq_div_iff (by exact_mod_cast hB0.ne')]
    exact_mod_cast this
  rw [← hMr]
  have eU : U₀ ∪ (B ∪ {a}) = insert a U₀ := by
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inr (hB h)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  rw [← eU]
  apply hCS
  intro s
  obtain ⟨hi, hcomp⟩ := idx_lt hcov s
  set v := f ⟨idx X c m U₀ V₀ L f (fun i => X.joint U₀ (s.1 i)), hi⟩ with hv
  calc _ ≤ ((univ.filter fun s' : (akRV X c m a S₀ U₀ V₀ L f).Ω =>
          (akRV X c m a S₀ U₀ V₀ L f).joint (B ∪ {a}) s' =
            (akRV X c m a S₀ U₀ V₀ L f).joint (B ∪ {a}) s).image
          (fun s' => fun i => X.joint U₀ (s'.1 i))).card :=
        card_image_joint_le haS hU _
    _ ≤ ((Tm c m (pairB X V₀ U₀)).filter (fun w => restrB hB ∘ w =
          zipS (fun i => X.joint B (s.1 i)) v)).card := by
        apply card_le_card_of_injOn (fun u => zipS u v)
        · intro u hu
          rw [Finset.mem_coe] at hu ⊢
          obtain ⟨s', hs', rfl⟩ := mem_image.mp hu
          have hjs := (mem_filter.mp hs').2
          have hidx := akRV_joint_a_eq (mem_union_right _ (mem_singleton_self a)) hjs
          have hBseq := (akRV_joint_old_iff haS (hB.trans hU) s s').mp
            (joint_eq_of_subset subset_union_left hjs)
          refine mem_filter.mpr ⟨compat_of_idx_eq hcov hidx hi, ?_⟩
          show zipS (fun i => fun ℓ : B => X.joint U₀ (s'.1 i) ⟨ℓ.1, hB ℓ.2⟩) v = _
          rw [show (fun i => fun ℓ : B => X.joint U₀ (s'.1 i) ⟨ℓ.1, hB ℓ.2⟩) =
            fun i => X.joint B (s'.1 i) from rfl, hBseq]
        · intro u _ u' _ h
          funext i
          exact congrArg Prod.fst (congrFun h i)
    _ = M := hfib _ (compat_restr hB hcomp)

omit [DecidableEq α] in
/-- Every `U`-sequence of the type class is compatible with `|Tm(X_U, X_V)| / |Tm(X_U)|`
`V`-sequences. -/
theorem card_compat_mul {u : Fin (m * ∑ ω, c ω) → (U₀ → ℕ)} (hu : u ∈ Tm c m (X.joint U₀)) :
    ((Tm c m (X.joint V₀)).filter (Compat X c m U₀ V₀ u)).card * (Tm c m (X.joint U₀)).card =
      (Tm c m (pairB X V₀ U₀)).card := by
  have h := fiber_card_mul (pairB X V₀ U₀) Prod.fst (t₂ := u) hu
  rw [← h]
  congr 1
  apply Finset.card_bij (fun v _ => zipS u v)
  · intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).2, rfl⟩
  · intro v _ v' _ h
    funext i
    exact congrArg Prod.snd (congrFun h i)
  · intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
    have hzw : zipS u (Prod.snd ∘ w) = w := by
      funext i
      rw [← hw2]
      rfl
    refine ⟨Prod.snd ∘ w, mem_filter.mpr ⟨?_, ?_⟩, hzw⟩
    · have e : Prod.snd ∘ pairB X V₀ U₀ = X.joint V₀ := rfl
      rw [← e, Tm_comp]
      exact mem_image_of_mem _ hw1
    · show zipS u (Prod.snd ∘ w) ∈ _
      rw [hzw]
      exact hw1

end CQC.AK
