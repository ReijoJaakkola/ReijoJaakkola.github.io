import Dissertation.UGF1.Trace

/-!
# UGF₁ (manuscript 005): Theorem `int:thm:lower`

**Theorem `int:thm:lower`** (`lower`): there are sentences `φ_m, ψ_m` of the two-variable guarded
fragment, of combined size `O(m)`, with `φ_m ⊨ ψ_m`, such that every interpolant `θ` satisfies

  `|θ| ≥ 2^(2^Ω(m))`, `|θ|_dag ≥ 2^Ω(m)`, `qr(θ) ≥ 2^Ω(m)`.

The common vocabulary is `σ₀ = {R, S, P, Q}`.

* `phiL m`, `xiL m`, `psiL m = ¬ xiL m` are 005's `φ_m`, `ξ_m`, `ψ_m` (§`int:subsec:counter`).
  `ζ` is written with one universal quantifier over the conjunction of its conjuncts.
* `entails_phiL_psiL`: `φ_m ⊨ ψ_m`. A model of `φ_m ∧ ξ_m` contains a path of length
  `ℓ = 2^m - 1` from a `P`-element along which both counters count from `0` to `ℓ`. At its end,
  `φ_m` forbids `Q` and `ξ_m` demands it.
* `sat_expA`, `sat_expB`: `A_w` expands to a model of `φ_m`, and `B_w` to a model of `ξ_m`
  (counters are depths; `M'` marks the path to `w`). Hence every interpolant separates `A_w` from
  `B_w` for each of the `2^ℓ` words `w` (`dist_of_interpolant`, equation `int:eq:sepw`).
* `lower`: with the Trace lemma, `2^ℓ ≤ |θ|³`, `ℓ < 3 |θ|_dag` (a DAG of size `s` unfolds to
  size below `2^s`, `size_lt_two_pow_dagS`), and `ℓ ≤ 2 qr(θ)`. The bounds hold for every GF
  interpolant, in particular for every UGF₁ interpolant. `lower_interp` applies them to the
  interpolant computed by `interp`.

**Not yet author-audited.**
-/

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

universe u

/-! ### Unfolding a DAG -/

section General

variable {σ : Vocab} {V : Type}

/-- 005 §2: the unfolding of a DAG is at most exponentially larger. -/
theorem size_lt_two_pow_dagS : ∀ θ : Fml σ V, θ.size + 1 ≤ 2 ^ dagS θ.subF
  | rel R xs => by
    have e : dagS (rel R xs : Fml σ V).subF = σ.arity R + 1 := by simp [subF, dagS, label]
    rw [e]
    simp only [size]
    exact Nat.lt_two_pow_self
  | eq x y => by
    have e : dagS (eq x y : Fml σ V).subF = 3 := by simp [subF, dagS, label]
    rw [e]
    simp [size]
  | neg φ => by
    have ih := size_lt_two_pow_dagS φ
    have hn : neg φ ∉ φ.subF := fun h => by
      have := size_le_of_mem_subF h
      simp only [size] at this
      omega
    have e : dagS (neg φ).subF = 1 + dagS φ.subF := by
      simp only [subF, dagS]
      rw [Finset.sum_insert hn]
      rfl
    rw [e]
    simp only [size]
    have h2 : 2 ^ (1 + dagS φ.subF) = 2 * 2 ^ dagS φ.subF := by rw [pow_add]; ring
    have h1 := @Nat.one_le_two_pow (dagS φ.subF)
    omega
  | conj φ ψ => by
    have ih1 := size_lt_two_pow_dagS φ
    have ih2 := size_lt_two_pow_dagS ψ
    have hn : conj φ ψ ∉ φ.subF ∪ ψ.subF := fun h => by
      rcases Finset.mem_union.1 h with h | h
      · have := size_le_of_mem_subF h
        simp only [size] at this
        omega
      · have := size_le_of_mem_subF h
        simp only [size] at this
        omega
    have e : dagS (conj φ ψ).subF = 1 + dagS (φ.subF ∪ ψ.subF) := by
      simp only [subF, dagS]
      rw [Finset.sum_insert hn]
      rfl
    have m1 := two_pow_le_two_pow (dagS_mono (Finset.subset_union_left : φ.subF ⊆ φ.subF ∪ ψ.subF))
    have m2 := two_pow_le_two_pow (dagS_mono (Finset.subset_union_right : ψ.subF ⊆ φ.subF ∪ ψ.subF))
    rw [e]
    simp only [size]
    have h2 : 2 ^ (1 + dagS (φ.subF ∪ ψ.subF)) = 2 * 2 ^ dagS (φ.subF ∪ ψ.subF) := by
      rw [pow_add]; ring
    omega
  | ex ys φ => by
    have ih := size_lt_two_pow_dagS φ
    have hn : ex ys φ ∉ φ.subF := fun h => by
      have := size_le_of_mem_subF h
      simp only [size] at this
      omega
    have e : dagS (ex ys φ).subF = ys.card + 1 + dagS φ.subF := by
      simp only [subF, dagS]
      rw [Finset.sum_insert hn]
      rfl
    rw [e]
    simp only [size]
    obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ dagS φ.subF := ⟨_, rfl⟩
    have h1 : 2 ^ (ys.card + 1 + dagS φ.subF) = 2 ^ (ys.card + 1) * X := by rw [pow_add, hX]
    have h2 : ys.card + 1 + 1 ≤ 2 ^ (ys.card + 1) := Nat.lt_two_pow_self
    have h3 : 1 ≤ X := hX ▸ Nat.one_le_two_pow
    have h4 : (ys.card + 2) * X ≤ 2 ^ (ys.card + 1) * X := Nat.mul_le_mul_right _ (by omega)
    have h5 : ys.card + 1 ≤ (ys.card + 1) * X := Nat.le_mul_of_pos_right _ h3
    have h6 : (ys.card + 2) * X = (ys.card + 1) * X + X := by ring
    rw [h1]
    rw [← hX] at ih
    omega

end General

/-! ### The sentences `φ_m` and `ψ_m` -/

/-- The unary atom `U(x)`. -/
def un (U : LSym) (x : ℕ) : Fml τL ℕ := rel U fun _ => x

/-- The binary atom `T(x, y)`. -/
def bin (T : LSym) (x y : ℕ) : Fml τL ℕ := rel T fun i => if i.1 = 0 then x else y

/-- `φ ↔ ψ`. -/
def iffF (φ ψ : Fml τL ℕ) : Fml τL ℕ := conj (imp φ ψ) (imp ψ φ)

/-- `φ ⊕ ψ`. -/
def xorF (φ ψ : Fml τL ℕ) : Fml τL ℕ := neg (iffF φ ψ)

/-- `∀x φ`, guarded by `x = x`. -/
def allU (x : ℕ) (φ : Fml τL ℕ) : Fml τL ℕ := gall {x} (eq x x) φ

/-- `∀x∀y(T(x, y) → φ)`, with `x = 0` and `y = 1`. -/
def allE (T : LSym) (φ : Fml τL ℕ) : Fml τL ℕ := gall {0, 1} (bin T 0 1) φ

/-- The counter axioms `ζ` for the bits `b i` and the carries `c i`:
`∀x(C₀(x) ∧ ⋀_{i<m} (C_{i+1}(x) ↔ (C_i(x) ∧ B_i(x))))`. -/
def ctrAx (b c : ℕ → LSym) (m : ℕ) : Fml τL ℕ :=
  allU 0 (conjL 0 (un (c 0) 0 :: (List.range m).map fun i =>
    iffF (un (c (i + 1)) 0) (conj (un (c i) 0) (un (b i) 0))))

/-- `Zero(x) := ⋀_{i<m} ¬B_i(x)`. -/
def zeroF (b : ℕ → LSym) (m x : ℕ) : Fml τL ℕ :=
  conjL x ((List.range m).map fun i => neg (un (b i) x))

/-- `Inc(x, y) := ⋀_{i<m} (B_i(y) ↔ (B_i(x) ⊕ C_i(x)))`. -/
def incF (b c : ℕ → LSym) (m x y : ℕ) : Fml τL ℕ :=
  conjL x ((List.range m).map fun i => iffF (un (b i) y) (xorF (un (b i) x) (un (c i) x)))

/-- `∀x(P(x) → (M(x) ∧ Zero(x)))`. -/
def phi1 (m : ℕ) : Fml τL ℕ := allU 0 (imp (un .P 0) (conj (un .M 0) (zeroF .B m 0)))

/-- `∀x∀y(T(x,y) → ((M(x) ∧ ¬Max(x)) → (M(y) ∧ Inc(x,y))))`. -/
def phi2 (T : LSym) (m : ℕ) : Fml τL ℕ :=
  allE T (imp (conj (un .M 0) (neg (un (.C m) 0))) (conj (un .M 1) (incF .B .C m 0 1)))

/-- `∀x((M(x) ∧ Max(x)) → ¬Q(x))`. -/
def phi3 (m : ℕ) : Fml τL ℕ := allU 0 (imp (conj (un .M 0) (un (.C m) 0)) (neg (un .Q 0)))

/-- **`φ_m`**. -/
def phiL (m : ℕ) : Fml τL ℕ :=
  conj (ctrAx .B .C m) (conj (phi1 m) (conj (phi2 .R m) (conj (phi2 .S m) (phi3 m))))

/-- `∃x(P(x) ∧ M'(x) ∧ Zero'(x))`. -/
def xi1 (m : ℕ) : Fml τL ℕ := ex {0} (conj (un .P 0) (conj (un .M' 0) (zeroF .B' m 0)))

/-- `∀x((M'(x) ∧ ¬Max'(x)) → (∃y(R(x,y) ∧ M'(y)) ∨ ∃y(S(x,y) ∧ M'(y))))`. -/
def xi2 (m : ℕ) : Fml τL ℕ :=
  allU 0 (imp (conj (un .M' 0) (neg (un (.C' m) 0)))
    (disj (ex {1} (conj (bin .R 0 1) (un .M' 1))) (ex {1} (conj (bin .S 0 1) (un .M' 1)))))

/-- `∀x∀y(T(x,y) → ((M'(x) ∧ M'(y) ∧ ¬Max'(x)) → Inc'(x,y)))`. -/
def xi3 (T : LSym) (m : ℕ) : Fml τL ℕ :=
  allE T (imp (conj (un .M' 0) (conj (un .M' 1) (neg (un (.C' m) 0)))) (incF .B' .C' m 0 1))

/-- `∀x((M'(x) ∧ Max'(x)) → Q(x))`. -/
def xi4 (m : ℕ) : Fml τL ℕ := allU 0 (imp (conj (un .M' 0) (un (.C' m) 0)) (un .Q 0))

/-- **`ξ_m`**. -/
def xiL (m : ℕ) : Fml τL ℕ :=
  conj (ctrAx .B' .C' m)
    (conj (xi1 m) (conj (xi2 m) (conj (xi3 .R m) (conj (xi3 .S m) (xi4 m)))))

/-- **`ψ_m = ¬ξ_m`**. -/
def psiL (m : ℕ) : Fml τL ℕ := neg (xiL m)

/-! ### Semantics -/

section Sem

variable {A : Type u} {I : τL.Interp A}

/-- `U(a)`. -/
abbrev at1 (I : τL.Interp A) (U : LSym) (a : A) : Prop := I U fun _ => a

/-- `T(a, b)`. -/
abbrev at2 (I : τL.Interp A) (T : LSym) (a b : A) : Prop :=
  I T fun i => if i.1 = 0 then a else b

theorem sat_un {U : LSym} {x : ℕ} {s : ℕ → A} : Sat I (un U x) s ↔ at1 I U (s x) := Iff.rfl

theorem sat_bin {T : LSym} {x y : ℕ} {s : ℕ → A} :
    Sat I (bin T x y) s ↔ at2 I T (s x) (s y) := by
  show I T (s ∘ fun i => if i.1 = 0 then x else y) ↔ _
  have : (s ∘ fun i : Fin (τL.arity T) => if i.1 = 0 then x else y) =
      fun i => if i.1 = 0 then s x else s y := by
    funext i
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  rw [this]

theorem sat_iffF {φ ψ : Fml τL ℕ} {s : ℕ → A} :
    Sat I (iffF φ ψ) s ↔ (Sat I φ s ↔ Sat I ψ s) := by
  simp only [iffF, sat_conj, sat_imp]
  tauto

theorem sat_xorF {φ ψ : Fml τL ℕ} {s : ℕ → A} :
    Sat I (xorF φ ψ) s ↔ ¬ (Sat I φ s ↔ Sat I ψ s) := by
  simp only [xorF, sat_neg, sat_iffF]

theorem upd_one (x : ℕ) (a : A) (s : ℕ → A) : upd {x} (fun _ => a) s x = a := by simp [upd]

theorem upd_two0 (a b : A) (s : ℕ → A) :
    upd {0, 1} (fun z => if z = 0 then a else b) s 0 = a := by simp [upd]

theorem upd_two1 (a b : A) (s : ℕ → A) :
    upd {0, 1} (fun z => if z = 0 then a else b) s 1 = b := by simp [upd]

theorem sat_allU {x : ℕ} {φ : Fml τL ℕ} {s : ℕ → A} :
    Sat I (allU x φ) s ↔ ∀ a : A, Sat I φ (upd {x} (fun _ => a) s) := by
  simp only [allU, sat_gall, sat_eq]
  constructor
  · intro h a
    exact h (fun _ => a) trivial
  · intro h t _
    have e : upd {x} t s = upd {x} (fun _ => t x) s := by
      funext z
      by_cases hz : z = x
      · subst hz
        simp [upd]
      · simp [upd, hz]
    rw [e]
    exact h (t x)

theorem sat_allE {T : LSym} {φ : Fml τL ℕ} {s : ℕ → A} :
    Sat I (allE T φ) s ↔ ∀ a b : A, at2 I T a b →
      Sat I φ (upd {0, 1} (fun z => if z = 0 then a else b) s) := by
  simp only [allE, sat_gall, sat_bin]
  constructor
  · intro h a b hab
    refine h (fun z => if z = 0 then a else b) ?_
    rw [upd_two0, upd_two1]
    exact hab
  · intro h t ht
    have e : upd {0, 1} t s = upd {0, 1} (fun z => if z = 0 then t 0 else t 1) s := by
      funext z
      by_cases h0 : z = 0
      · subst h0
        simp [upd]
      · by_cases h1 : z = 1
        · subst h1
          simp [upd]
        · simp [upd, h0, h1]
    have e0 : upd {0, 1} t s 0 = t 0 := by simp [upd]
    have e1 : upd {0, 1} t s 1 = t 1 := by simp [upd]
    rw [e0, e1] at ht
    rw [e]
    exact h _ _ ht

theorem sat_conjL_range {x m : ℕ} {f : ℕ → Fml τL ℕ} {s : ℕ → A} :
    Sat I (conjL x ((List.range m).map f)) s ↔ ∀ i < m, Sat I (f i) s := by
  rw [sat_conjL, List.forall_mem_map]
  simp only [List.mem_range]

theorem sat_ctrAx {b c : ℕ → LSym} {m : ℕ} {s : ℕ → A} :
    Sat I (ctrAx b c m) s ↔ ∀ a : A, at1 I (c 0) a ∧
      ∀ i < m, (at1 I (c (i + 1)) a ↔ at1 I (c i) a ∧ at1 I (b i) a) := by
  simp only [ctrAx, sat_allU, sat_conjL, List.forall_mem_cons, List.forall_mem_map, List.mem_range,
    sat_iffF, sat_conj, sat_un, upd_one]

theorem sat_zeroF {b : ℕ → LSym} {m x : ℕ} {s : ℕ → A} :
    Sat I (zeroF b m x) s ↔ ∀ i < m, ¬ at1 I (b i) (s x) := by
  simp only [zeroF, sat_conjL_range, sat_neg, sat_un]

theorem sat_incF {b c : ℕ → LSym} {m x y : ℕ} {s : ℕ → A} :
    Sat I (incF b c m x y) s ↔
      ∀ i < m, (at1 I (b i) (s y) ↔ ¬ (at1 I (b i) (s x) ↔ at1 I (c i) (s x))) := by
  simp only [incF, sat_conjL_range, sat_iffF, sat_xorF, sat_un]

theorem sat_phi1 {m : ℕ} {s : ℕ → A} : Sat I (phi1 m) s ↔
    ∀ a : A, at1 I .P a → at1 I .M a ∧ ∀ i < m, ¬ at1 I (.B i) a := by
  simp only [phi1, sat_allU, sat_imp, sat_conj, sat_un, sat_zeroF, upd_one]

theorem sat_phi2 {T : LSym} {m : ℕ} {s : ℕ → A} : Sat I (phi2 T m) s ↔
    ∀ a b : A, at2 I T a b → at1 I .M a ∧ ¬ at1 I (.C m) a →
      at1 I .M b ∧ ∀ i < m, (at1 I (.B i) b ↔ ¬ (at1 I (.B i) a ↔ at1 I (.C i) a)) := by
  simp only [phi2, sat_allE, sat_imp, sat_conj, sat_neg, sat_un, sat_incF, upd_two0, upd_two1]

theorem sat_phi3 {m : ℕ} {s : ℕ → A} : Sat I (phi3 m) s ↔
    ∀ a : A, at1 I .M a ∧ at1 I (.C m) a → ¬ at1 I .Q a := by
  simp only [phi3, sat_allU, sat_imp, sat_conj, sat_neg, sat_un, upd_one]

theorem sat_xi1 {m : ℕ} {s : ℕ → A} : Sat I (xi1 m) s ↔
    ∃ a : A, at1 I .P a ∧ at1 I .M' a ∧ ∀ i < m, ¬ at1 I (.B' i) a := by
  simp only [xi1, sat_ex, sat_conj, sat_un, sat_zeroF]
  constructor
  · rintro ⟨t, h⟩
    refine ⟨t 0, ?_⟩
    simpa [upd] using h
  · rintro ⟨a, h⟩
    refine ⟨fun _ => a, ?_⟩
    simpa [upd] using h

theorem sat_step {T U : LSym} {s : ℕ → A} :
    Sat I (ex {1} (conj (bin T 0 1) (un U 1))) s ↔ ∃ b, at2 I T (s 0) b ∧ at1 I U b := by
  simp only [sat_ex, sat_conj, sat_bin, sat_un]
  constructor
  · rintro ⟨t, h⟩
    refine ⟨t 1, ?_⟩
    simpa [upd] using h
  · rintro ⟨b, h⟩
    refine ⟨fun _ => b, ?_⟩
    simpa [upd] using h

theorem sat_xi2 {m : ℕ} {s : ℕ → A} : Sat I (xi2 m) s ↔
    ∀ a : A, at1 I .M' a ∧ ¬ at1 I (.C' m) a →
      (∃ b, at2 I .R a b ∧ at1 I .M' b) ∨ (∃ b, at2 I .S a b ∧ at1 I .M' b) := by
  simp only [xi2, sat_allU, sat_imp, sat_conj, sat_neg, sat_un, sat_disj, sat_step, upd_one]

theorem sat_xi3 {T : LSym} {m : ℕ} {s : ℕ → A} : Sat I (xi3 T m) s ↔
    ∀ a b : A, at2 I T a b → at1 I .M' a ∧ at1 I .M' b ∧ ¬ at1 I (.C' m) a →
      ∀ i < m, (at1 I (.B' i) b ↔ ¬ (at1 I (.B' i) a ↔ at1 I (.C' i) a)) := by
  simp only [xi3, sat_allE, sat_imp, sat_conj, sat_neg, sat_un, sat_incF, upd_two0, upd_two1]

theorem sat_xi4 {m : ℕ} {s : ℕ → A} : Sat I (xi4 m) s ↔
    ∀ a : A, at1 I .M' a ∧ at1 I (.C' m) a → at1 I .Q a := by
  simp only [xi4, sat_allU, sat_imp, sat_conj, sat_un, upd_one]

/-! ### Binary counters -/

theorem carry_iff {b c : ℕ → LSym} {m : ℕ} {a : A}
    (h : at1 I (c 0) a ∧ ∀ i < m, (at1 I (c (i + 1)) a ↔ at1 I (c i) a ∧ at1 I (b i) a)) :
    ∀ i ≤ m, (at1 I (c i) a ↔ ∀ j < i, at1 I (b j) a)
  | 0, _ => ⟨fun _ j hj => absurd hj (Nat.not_lt_zero j), fun _ => h.1⟩
  | i + 1, hi => by
    rw [h.2 i (by omega), carry_iff h i (by omega)]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h1 j hj
      · exact h2
    · intro h1
      exact ⟨fun j hj => h1 j (by omega), h1 i (by omega)⟩

end Sem

/-- Binary increment: bit `i` of `n + 1` is bit `i` of `n` exclusive-or "all lower bits of `n`
are set". -/
theorem testBit_succ_xor : ∀ (i n : ℕ),
    (n + 1).testBit i = (n.testBit i ^^ decide (∀ j < i, n.testBit j = true))
  | 0, n => by
    simp only [Nat.testBit_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, decide_true,
      Bool.xor_true]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have : (n + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (n + 1) % 2 = 0 := by omega
      simp [h, this]
  | i + 1, n => by
    rw [← Nat.testBit_div_two, ← Nat.testBit_div_two n]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have e : (n + 1) / 2 = n / 2 := by omega
      rw [e]
      have : ¬ ∀ j < i + 1, n.testBit j = true := fun hall => by
        have := hall 0 (by omega)
        rw [Nat.testBit_zero] at this
        simp [h] at this
      simp [this]
    · have e : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [e, testBit_succ_xor i (n / 2)]
      congr 1
      rw [decide_eq_decide]
      constructor
      · intro hall j hj
        cases j with
        | zero =>
          rw [Nat.testBit_zero]
          simp [h]
        | succ j =>
          rw [← Nat.testBit_div_two]
          exact hall j (by omega)
      · intro hall j hj
        have := hall (j + 1) (by omega)
        rwa [← Nat.testBit_div_two] at this

theorem all_testBit_iff {m n : ℕ} (hn : n < 2 ^ m) :
    (∀ j < m, n.testBit j = true) ↔ n = 2 ^ m - 1 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hj : j < m
    · rw [h j hj]
      simp [hj]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (two_pow_le_two_pow (by omega)))]
      simp [hj]
  · rintro rfl j hj
    rw [Nat.testBit_two_pow_sub_one]
    simp [hj]

theorem xor_true_iff {x : Bool} {p : Prop} [Decidable p] :
    (x ^^ decide p) = true ↔ ¬ (x = true ↔ p) := by
  cases x <;> simp

section Sem2

variable {A : Type u} {I : τL.Interp A}

/-- The bits `b i` (`i < m`) at `a` spell the number `n`. -/
def Rep (I : τL.Interp A) (b : ℕ → LSym) (m : ℕ) (a : A) (n : ℕ) : Prop :=
  ∀ i < m, (at1 I (b i) a ↔ n.testBit i = true)

theorem rep_succ {b c : ℕ → LSym} {m : ℕ} {a a' : A} {n : ℕ}
    (hz : at1 I (c 0) a ∧ ∀ i < m, (at1 I (c (i + 1)) a ↔ at1 I (c i) a ∧ at1 I (b i) a))
    (hn : Rep I b m a n)
    (hinc : ∀ i < m, (at1 I (b i) a' ↔ ¬ (at1 I (b i) a ↔ at1 I (c i) a))) :
    Rep I b m a' (n + 1) := by
  intro i hi
  have hc : (∀ j < i, at1 I (b j) a) ↔ ∀ j < i, n.testBit j = true :=
    forall₂_congr fun j hj => hn j (by omega)
  rw [hinc i hi, hn i hi, carry_iff hz i hi.le, hc, testBit_succ_xor, xor_true_iff]

theorem max_iff {b c : ℕ → LSym} {m : ℕ} {a : A} {n : ℕ}
    (hz : at1 I (c 0) a ∧ ∀ i < m, (at1 I (c (i + 1)) a ↔ at1 I (c i) a ∧ at1 I (b i) a))
    (hn : Rep I b m a n) (hlt : n < 2 ^ m) : at1 I (c m) a ↔ n = 2 ^ m - 1 := by
  rw [carry_iff hz m le_rfl, ← all_testBit_iff hlt]
  exact forall₂_congr fun j hj => hn j hj

end Sem2

/-- **`φ_m ⊨ ψ_m`** (equation `int:eq:entail`). -/
theorem entails_phiL_psiL (m : ℕ) : Entails.{u} (phiL m) (psiL m) := by
  intro A I s hφ
  show ¬ Sat I (xiL m) s
  intro hξ
  simp only [phiL, sat_conj, sat_ctrAx, sat_phi1, sat_phi2, sat_phi3] at hφ
  obtain ⟨z, a1, a2R, a2S, a3⟩ := hφ
  simp only [xiL, sat_conj, sat_ctrAx, sat_xi1, sat_xi2, sat_xi3, sat_xi4] at hξ
  obtain ⟨z', b1, b2, b3R, b3S, b4⟩ := hξ
  have hlt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt Nat.one_le_two_pow (by norm_num)
  have key : ∀ k, k ≤ 2 ^ m - 1 → ∃ a, at1 I .M a ∧ at1 I .M' a ∧ Rep I .B m a k ∧
      Rep I .B' m a k := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨a, hP, hM', hZ'⟩ := b1
      obtain ⟨hM, hZ⟩ := a1 a hP
      refine ⟨a, hM, hM', fun i hi => ?_, fun i hi => ?_⟩
      · simp [hZ i hi, Nat.zero_testBit]
      · simp [hZ' i hi, Nat.zero_testBit]
    | succ k ih =>
      intro hk
      obtain ⟨a, hM, hM', hB, hB'⟩ := ih (by omega)
      have hk1 : k < 2 ^ m := by omega
      have hnC : ¬ at1 I (.C m) a := by
        rw [max_iff (z a) hB hk1]
        omega
      have hnC' : ¬ at1 I (.C' m) a := by
        rw [max_iff (z' a) hB' hk1]
        omega
      rcases b2 a ⟨hM', hnC'⟩ with ⟨b, hab, hMb'⟩ | ⟨b, hab, hMb'⟩
      · obtain ⟨hMb, hinc⟩ := a2R a b hab ⟨hM, hnC⟩
        exact ⟨b, hMb, hMb', rep_succ (z a) hB hinc,
          rep_succ (z' a) hB' (b3R a b hab ⟨hM', hMb', hnC'⟩)⟩
      · obtain ⟨hMb, hinc⟩ := a2S a b hab ⟨hM, hnC⟩
        exact ⟨b, hMb, hMb', rep_succ (z a) hB hinc,
          rep_succ (z' a) hB' (b3S a b hab ⟨hM', hMb', hnC'⟩)⟩
  obtain ⟨a, hM, hM', hB, hB'⟩ := key (2 ^ m - 1) le_rfl
  exact a3 a ⟨hM, (max_iff (z a) hB hlt).2 rfl⟩ (b4 a ⟨hM', (max_iff (z' a) hB' hlt).2 rfl⟩)

/-! ### Expanding `A_w` and `B_w` -/

/-- The expansion of `A_w` to a model of `φ_m`: `M` marks the first copy, and the counter of a
vertex is its depth. -/
def privA {ℓ : ℕ} : LSym → Dm ℓ → Prop
  | .M => fun e => e.1 = false
  | .B i => fun e => e.2.1.length.testBit i = true
  | .C i => fun e => ∀ j < i, e.2.1.length.testBit j = true
  | _ => fun _ => False

/-- The expansion of `B_w` to a model of `ξ_m`: `M'` marks the path from the root of the second
copy to `w`, and the counter of a vertex is its depth. -/
def privB {ℓ : ℕ} (w : List Bool) : LSym → Dm ℓ → Prop
  | .M' => fun e => e.1 = true ∧ e.2.1 <+: w
  | .B' i => fun e => e.2.1.length.testBit i = true
  | .C' i => fun e => ∀ j < i, e.2.1.length.testBit j = true
  | _ => fun _ => False

theorem depth_ctr {ℓ : ℕ} (a : Dm ℓ) (i : ℕ) :
    (∀ j < i + 1, a.2.1.length.testBit j = true) ↔
      (∀ j < i, a.2.1.length.testBit j = true) ∧ a.2.1.length.testBit i = true := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact h1 j hj
    · exact h2

theorem depth_inc {ℓ : ℕ} {b : Bool} {a a' : Dm ℓ} (h : edge b a a') (i : ℕ) :
    a'.2.1.length.testBit i = true ↔
      ¬ (a.2.1.length.testBit i = true ↔ ∀ j < i, a.2.1.length.testBit j = true) := by
  rw [h.2, List.length_append, List.length_singleton, testBit_succ_xor, xor_true_iff]

theorem at2_treeI {ℓ : ℕ} {pc : Bool} {w : List Bool} {priv : LSym → Dm ℓ → Prop}
    {T : LSym} {a b : Dm ℓ} (hT : T = .R ∨ T = .S) :
    at2 (treeI ℓ pc w priv) T a b → ∃ c, edge c a b := by
  rcases hT with rfl | rfl
  · intro h
    exact ⟨false, by simpa [at2, treeI] using h⟩
  · intro h
    exact ⟨true, by simpa [at2, treeI] using h⟩

/-- **`A_w` expands to a model of `φ_m`.** -/
theorem sat_expA (m : ℕ) (w : List Bool) (s : ℕ → Dm (2 ^ m - 1)) :
    Sat (treeI (2 ^ m - 1) false w privA) (phiL m) s := by
  simp only [phiL, sat_conj, sat_ctrAx, sat_phi1, sat_phi2, sat_phi3]
  refine ⟨fun a => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun i _ => depth_ctr a i⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro a ⟨h1, h2⟩
    refine ⟨h1, fun i _ => ?_⟩
    show ¬ (a.2.1.length.testBit i = true)
    rw [h2]
    simp
  · intro a b hab ⟨hM, _⟩
    obtain ⟨c, hc⟩ := at2_treeI (Or.inl rfl) hab
    refine ⟨?_, fun i _ => depth_inc hc i⟩
    show b.1 = false
    rw [hc.1]
    exact hM
  · intro a b hab ⟨hM, _⟩
    obtain ⟨c, hc⟩ := at2_treeI (Or.inr rfl) hab
    refine ⟨?_, fun i _ => depth_inc hc i⟩
    show b.1 = false
    rw [hc.1]
    exact hM
  · rintro a ⟨hM, -⟩ ⟨hQ, -⟩
    have hM' : a.1 = false := hM
    rw [hM'] at hQ
    exact Bool.false_ne_true hQ

theorem prefix_step {u w : List Bool} (h : u <+: w) (hl : u.length < w.length) :
    ∃ c, u ++ [c] <+: w := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hl
  | cons c t => exact ⟨c, ⟨t, by simp⟩⟩

/-- **`B_w` expands to a model of `ξ_m`.** -/
theorem sat_expB (m : ℕ) (w : List Bool) (hw : w.length = 2 ^ m - 1)
    (s : ℕ → Dm (2 ^ m - 1)) : Sat (treeI (2 ^ m - 1) true w (privB w)) (xiL m) s := by
  have hlt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt Nat.one_le_two_pow (by norm_num)
  simp only [xiL, sat_conj, sat_ctrAx, sat_xi1, sat_xi2, sat_xi3, sat_xi4]
  refine ⟨fun a => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun i _ => depth_ctr a i⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(true, ⟨[], Nat.zero_le _⟩), ⟨rfl, rfl⟩, ⟨rfl, List.nil_prefix⟩, fun i _ => ?_⟩
    show ¬ (([] : List Bool).length.testBit i = true)
    simp
  · rintro a ⟨⟨ha1, ha2⟩, hnC⟩
    have hlen : a.2.1.length < w.length := by
      have h1 : a.2.1.length ≤ w.length := ha2.length_le
      by_contra hge
      have heq : a.2.1.length = 2 ^ m - 1 := by omega
      have hnC' : ¬ ∀ j < m, a.2.1.length.testBit j = true := hnC
      exact hnC' ((all_testBit_iff (by omega)).2 heq)
    obtain ⟨c, hc⟩ := prefix_step ha2 hlen
    have hl : (a.2.1 ++ [c]).length ≤ 2 ^ m - 1 := hc.length_le.trans_eq hw
    have hb1 : ((true, ⟨a.2.1 ++ [c], hl⟩) : Dm (2 ^ m - 1)).1 = a.1 := ha1.symm
    cases c
    · left
      exact ⟨(true, ⟨a.2.1 ++ [false], hl⟩), by simpa [at2, treeI, edge] using hb1, ⟨rfl, hc⟩⟩
    · right
      exact ⟨(true, ⟨a.2.1 ++ [true], hl⟩), by simpa [at2, treeI, edge] using hb1, ⟨rfl, hc⟩⟩
  · intro a b hab _ i _
    obtain ⟨c, hc⟩ := at2_treeI (Or.inl rfl) hab
    exact depth_inc hc i
  · intro a b hab _ i _
    obtain ⟨c, hc⟩ := at2_treeI (Or.inr rfl) hab
    exact depth_inc hc i
  · rintro a ⟨⟨ha1, ha2⟩, hC⟩
    have h1 : a.2.1.length ≤ 2 ^ m - 1 := a.2.2
    have heq : a.2.1.length = 2 ^ m - 1 := (all_testBit_iff (by omega)).1 hC
    exact ⟨ha1, ha2.eq_of_length (by rw [heq, hw])⟩

theorem treeI_agree {ℓ : ℕ} {pc : Bool} {w : List Bool} {priv priv' : LSym → Dm ℓ → Prop}
    (T : LSym) (hT : T ∈ σ0) : treeI ℓ pc w priv T = treeI ℓ pc w priv' T := by
  simp only [σ0, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl <;> rfl

/-- **Equation `int:eq:sepw`**: every interpolant separates `A_w` from `B_w`. -/
theorem dist_of_interpolant {m : ℕ} {θ : Fml τL ℕ} (hσ : θ.syms ⊆ σ0)
    (h1 : Entails.{u} (phiL m) θ) (h2 : Entails.{u} θ (psiL m)) {w : List Bool}
    (hw : w.length = 2 ^ m - 1) : Dist (2 ^ m - 1) w θ := by
  have hA : Sat (IA (2 ^ m - 1) w) θ (fun _ => e0 _) := by
    have h := h1 (ULift.{u} (Dm (2 ^ m - 1))) (ulI (treeI (2 ^ m - 1) false w privA))
      (ULift.up ∘ fun _ => e0 _) ((sat_ulI _ _ _).2 (sat_expA m w _))
    rw [sat_ulI] at h
    exact (sat_congr_syms θ (fun T hT => treeI_agree T (hσ hT)) _).2 h
  have hB : ¬ Sat (IB (2 ^ m - 1) w) θ (fun _ => e0 _) := by
    intro hB
    have hB' : Sat (treeI (2 ^ m - 1) true w (privB w)) θ (fun _ => e0 _) :=
      (sat_congr_syms θ (fun T hT => treeI_agree T (hσ hT)) _).1 hB
    have h := h2 (ULift.{u} (Dm (2 ^ m - 1))) (ulI (treeI (2 ^ m - 1) true w (privB w)))
      (ULift.up ∘ fun _ => e0 _) ((sat_ulI _ _ _).2 hB')
    rw [sat_ulI] at h
    exact h (sat_expB m w hw _)
  exact fun h => hB (h.1 hA)

/-! ### The fragment, the size and the vocabulary of `φ_m` and `ψ_m` -/

theorem fv_un (U : LSym) (x : ℕ) : (un U x).freeVars = {x} := by
  ext z
  simp only [un, freeVars, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨0, U.ar_pos⟩, rfl⟩

theorem fv_bin {T : LSym} (hT : T.ar = 2) (x y : ℕ) : (bin T x y).freeVars = {x, y} := by
  ext z
  simp only [bin, freeVars, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by simp⟩
    · exact ⟨⟨1, by omega⟩, by simp⟩

theorem piece_un {X : Finset ℕ} {U : LSym} {x : ℕ} (hx : x ∈ X) : Piece X (un U x) :=
  piece_of_card_le_one (isUGF1_atom trivial)
    (by rw [fv_un]; exact Finset.singleton_subset_iff.2 hx) (by rw [fv_un]; simp)

theorem bc_imp {P : Fml τL ℕ → Prop} {φ ψ : Fml τL ℕ} (h1 : BoolComb P φ) (h2 : BoolComb P ψ) :
    BoolComb P (imp φ ψ) := .neg (.conj h1 (.neg h2))

theorem bc_iffF {P : Fml τL ℕ → Prop} {φ ψ : Fml τL ℕ} (h1 : BoolComb P φ)
    (h2 : BoolComb P ψ) : BoolComb P (iffF φ ψ) := .conj (bc_imp h1 h2) (bc_imp h2 h1)

theorem bc_xorF {P : Fml τL ℕ → Prop} {φ ψ : Fml τL ℕ} (h1 : BoolComb P φ)
    (h2 : BoolComb P ψ) : BoolComb P (xorF φ ψ) := .neg (bc_iffF h1 h2)

theorem bc_conjL {X : Finset ℕ} {x : ℕ} (hx : x ∈ X) {l : List (Fml τL ℕ)}
    (h : ∀ φ ∈ l, BoolComb (Piece X) φ) : BoolComb (Piece X) (conjL x l) :=
  boolComb_bigConj (.base (piece_eq hx hx)) l h

theorem bc_zeroF {X : Finset ℕ} {x : ℕ} (hx : x ∈ X) (b : ℕ → LSym) (m : ℕ) :
    BoolComb (Piece X) (zeroF b m x) :=
  bc_conjL hx fun φ hφ => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    exact .neg (.base (piece_un hx))

theorem bc_incF {X : Finset ℕ} {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) (b c : ℕ → LSym) (m : ℕ) :
    BoolComb (Piece X) (incF b c m x y) :=
  bc_conjL hx fun φ hφ => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    exact bc_iffF (.base (piece_un hy)) (bc_xorF (.base (piece_un hx)) (.base (piece_un hx)))

theorem ugf1_allU {x : ℕ} {χ : Fml τL ℕ} (h : BoolComb (Piece {x}) χ) :
    (allU x χ).IsUGF1 ∧ (allU x χ).freeVars = ∅ := by
  have hfv : χ.freeVars ⊆ {x} := h.freeVars_subset
  have hX : (eq x x : Fml τL ℕ).freeVars = {x} := by simp [freeVars]
  have hcl : (ex {x} (conj (eq x x) (neg χ))).freeVars = ∅ := by
    show ((eq x x : Fml τL ℕ).freeVars ∪ χ.freeVars) \ {x} = ∅
    rw [hX]
    exact Finset.sdiff_eq_empty_iff_subset.2 (Finset.union_subset le_rfl hfv)
  have hb : (ex {x} (conj (eq x x) (neg χ))).IsUGF1 :=
    isUGF1_block trivial (by rw [hX]; exact .neg h) (by rw [hX]) (by rw [hcl]; simp)
  exact ⟨hb.neg hcl, hcl⟩

theorem ugf1_allE {T : LSym} (hT : T.ar = 2) {χ : Fml τL ℕ} (h : BoolComb (Piece {0, 1}) χ) :
    (allE T χ).IsUGF1 ∧ (allE T χ).freeVars = ∅ := by
  have hfv : χ.freeVars ⊆ {0, 1} := h.freeVars_subset
  have hX := fv_bin hT 0 1
  have hcl : (ex {0, 1} (conj (bin T 0 1) (neg χ))).freeVars = ∅ := by
    show ((bin T 0 1).freeVars ∪ χ.freeVars) \ {0, 1} = ∅
    rw [hX]
    exact Finset.sdiff_eq_empty_iff_subset.2 (Finset.union_subset le_rfl hfv)
  have hb : (ex {0, 1} (conj (bin T 0 1) (neg χ))).IsUGF1 :=
    isUGF1_block trivial (by rw [hX]; exact .neg h) (by rw [hX]) (by rw [hcl]; simp)
  exact ⟨hb.neg hcl, hcl⟩

theorem ugf1_exU {U : LSym} {χ : Fml τL ℕ} (h : BoolComb (Piece {0}) χ) :
    (ex {0} (conj (un U 0) χ)).IsUGF1 ∧ (ex {0} (conj (un U 0) χ)).freeVars = ∅ := by
  have hfv : χ.freeVars ⊆ {0} := h.freeVars_subset
  have hX := fv_un U 0
  have hcl : (ex {0} (conj (un U 0) χ)).freeVars = ∅ := by
    show ((un U 0).freeVars ∪ χ.freeVars) \ {0} = ∅
    rw [hX]
    exact Finset.sdiff_eq_empty_iff_subset.2 (Finset.union_subset le_rfl hfv)
  exact ⟨isUGF1_block trivial (by rw [hX]; exact h) (by rw [hX]) (by rw [hcl]; simp), hcl⟩

theorem ugf1_step {T U : LSym} (hT : T.ar = 2) :
    (ex {1} (conj (bin T 0 1) (un U 1))).IsUGF1 ∧
      (ex {1} (conj (bin T 0 1) (un U 1))).freeVars = {0} := by
  have hX := fv_bin hT 0 1
  have hfv : (ex {1} (conj (bin T 0 1) (un U 1))).freeVars = {0} := by
    show ((bin T 0 1).freeVars ∪ (un U 1).freeVars) \ {1} = {0}
    rw [hX, fv_un]
    decide
  exact ⟨isUGF1_block trivial (by rw [hX]; exact .base (piece_un (by simp))) (by rw [hX]; simp)
    (by rw [hfv]; simp), hfv⟩

theorem piece_step {T U : LSym} (hT : T.ar = 2) :
    Piece {0} (ex {1} (conj (bin T 0 1) (un U 1))) :=
  piece_of_card_le_one (ugf1_step hT).1 (by rw [(ugf1_step hT).2]) (by rw [(ugf1_step hT).2]; simp)

theorem h00 : (0 : ℕ) ∈ ({0} : Finset ℕ) := Finset.mem_singleton_self 0

theorem h001 : (0 : ℕ) ∈ ({0, 1} : Finset ℕ) := by simp

theorem h101 : (1 : ℕ) ∈ ({0, 1} : Finset ℕ) := by simp

theorem ugf1_ctrAx (b c : ℕ → LSym) (m : ℕ) :
    (ctrAx b c m).IsUGF1 ∧ (ctrAx b c m).freeVars = ∅ :=
  ugf1_allU (bc_conjL h00 fun φ hφ => by
    rcases List.mem_cons.1 hφ with rfl | hφ
    · exact .base (piece_un h00)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
      exact bc_iffF (.base (piece_un h00)) (.conj (.base (piece_un h00)) (.base (piece_un h00))))

theorem ugf1_phiL (m : ℕ) : (phiL m).IsUGF1 ∧ (phiL m).IsSentence := by
  have s0 := ugf1_ctrAx LSym.B LSym.C m
  have s1 : (phi1 m).IsUGF1 ∧ (phi1 m).freeVars = ∅ :=
    ugf1_allU (bc_imp (.base (piece_un h00)) (.conj (.base (piece_un h00)) (bc_zeroF h00 _ _)))
  have s2 : ∀ T, T.ar = 2 → (phi2 T m).IsUGF1 ∧ (phi2 T m).freeVars = ∅ := fun T hT =>
    ugf1_allE hT (bc_imp (.conj (.base (piece_un h001)) (.neg (.base (piece_un h001))))
      (.conj (.base (piece_un h101)) (bc_incF h001 h101 _ _ _)))
  have s3 : (phi3 m).IsUGF1 ∧ (phi3 m).freeVars = ∅ :=
    ugf1_allU (bc_imp (.conj (.base (piece_un h00)) (.base (piece_un h00)))
      (.neg (.base (piece_un h00))))
  have hb : BoolComb (Piece (∅ : Finset ℕ)) (phiL m) :=
    .conj (.base (piece_of_sentence s0.1 s0.2)) (.conj (.base (piece_of_sentence s1.1 s1.2))
      (.conj (.base (piece_of_sentence (s2 .R rfl).1 (s2 .R rfl).2))
        (.conj (.base (piece_of_sentence (s2 .S rfl).1 (s2 .S rfl).2))
          (.base (piece_of_sentence s3.1 s3.2)))))
  exact ⟨isUGF1_of_boolComb hb, Finset.subset_empty.1 hb.freeVars_subset⟩

theorem ugf1_xiL (m : ℕ) : (xiL m).IsUGF1 ∧ (xiL m).IsSentence := by
  have s0 := ugf1_ctrAx LSym.B' LSym.C' m
  have s1 : (xi1 m).IsUGF1 ∧ (xi1 m).freeVars = ∅ :=
    ugf1_exU (.conj (.base (piece_un h00)) (bc_zeroF h00 _ _))
  have s2 : (xi2 m).IsUGF1 ∧ (xi2 m).freeVars = ∅ :=
    ugf1_allU (bc_imp (.conj (.base (piece_un h00)) (.neg (.base (piece_un h00))))
      (boolComb_disj (.base (piece_step rfl)) (.base (piece_step rfl))))
  have s3 : ∀ T, T.ar = 2 → (xi3 T m).IsUGF1 ∧ (xi3 T m).freeVars = ∅ := fun T hT =>
    ugf1_allE hT (bc_imp (.conj (.base (piece_un h001))
      (.conj (.base (piece_un h101)) (.neg (.base (piece_un h001))))) (bc_incF h001 h101 _ _ _))
  have s4 : (xi4 m).IsUGF1 ∧ (xi4 m).freeVars = ∅ :=
    ugf1_allU (bc_imp (.conj (.base (piece_un h00)) (.base (piece_un h00))) (.base (piece_un h00)))
  have hb : BoolComb (Piece (∅ : Finset ℕ)) (xiL m) :=
    .conj (.base (piece_of_sentence s0.1 s0.2)) (.conj (.base (piece_of_sentence s1.1 s1.2))
      (.conj (.base (piece_of_sentence s2.1 s2.2))
        (.conj (.base (piece_of_sentence (s3 .R rfl).1 (s3 .R rfl).2))
          (.conj (.base (piece_of_sentence (s3 .S rfl).1 (s3 .S rfl).2))
            (.base (piece_of_sentence s4.1 s4.2))))))
  exact ⟨isUGF1_of_boolComb hb, Finset.subset_empty.1 hb.freeVars_subset⟩

theorem ugf1_psiL (m : ℕ) : (psiL m).IsUGF1 ∧ (psiL m).IsSentence :=
  ⟨(ugf1_xiL m).1.neg (ugf1_xiL m).2, (ugf1_xiL m).2⟩

/-- All variables of a formula, free or bound. -/
def Fml.vars {σ : Vocab} : Fml σ ℕ → Finset ℕ
  | rel _ xs => Finset.univ.image xs
  | eq x y => {x, y}
  | neg φ => φ.vars
  | conj φ ψ => φ.vars ∪ ψ.vars
  | ex ys φ => ys ∪ φ.vars

section Vars

variable {X : Finset ℕ}

theorem vars_un {U : LSym} {x : ℕ} (hx : x ∈ X) : (un U x).vars ⊆ X := by
  intro z hz
  simp only [un, Fml.vars, Finset.mem_image] at hz
  obtain ⟨_, _, rfl⟩ := hz
  exact hx

theorem vars_bin {T : LSym} {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) : (bin T x y).vars ⊆ X := by
  intro z hz
  simp only [bin, Fml.vars, Finset.mem_image] at hz
  obtain ⟨i, _, rfl⟩ := hz
  split_ifs
  · exact hx
  · exact hy

theorem vars_eq {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) : (eq x y : Fml τL ℕ).vars ⊆ X := by
  intro z hz
  simp only [Fml.vars, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

theorem vars_conj {φ ψ : Fml τL ℕ} (h1 : φ.vars ⊆ X) (h2 : ψ.vars ⊆ X) : (conj φ ψ).vars ⊆ X :=
  Finset.union_subset h1 h2

theorem vars_imp {φ ψ : Fml τL ℕ} (h1 : φ.vars ⊆ X) (h2 : ψ.vars ⊆ X) : (imp φ ψ).vars ⊆ X :=
  Finset.union_subset h1 h2

theorem vars_iffF {φ ψ : Fml τL ℕ} (h1 : φ.vars ⊆ X) (h2 : ψ.vars ⊆ X) :
    (iffF φ ψ).vars ⊆ X :=
  Finset.union_subset (vars_imp h1 h2) (vars_imp h2 h1)

theorem vars_xorF {φ ψ : Fml τL ℕ} (h1 : φ.vars ⊆ X) (h2 : ψ.vars ⊆ X) :
    (xorF φ ψ).vars ⊆ X := vars_iffF h1 h2

theorem vars_disj {φ ψ : Fml τL ℕ} (h1 : φ.vars ⊆ X) (h2 : ψ.vars ⊆ X) :
    (disj φ ψ).vars ⊆ X := Finset.union_subset h1 h2

theorem vars_ex {ys : Finset ℕ} {φ : Fml τL ℕ} (hys : ys ⊆ X) (h : φ.vars ⊆ X) :
    (ex ys φ).vars ⊆ X := Finset.union_subset hys h

theorem vars_gall {xs : Finset ℕ} {α φ : Fml τL ℕ} (hxs : xs ⊆ X) (hα : α.vars ⊆ X)
    (h : φ.vars ⊆ X) : (gall xs α φ).vars ⊆ X :=
  vars_ex hxs (vars_conj hα h)

theorem vars_bigConj {e : Fml τL ℕ} (he : e.vars ⊆ X) :
    ∀ l : List (Fml τL ℕ), (∀ φ ∈ l, φ.vars ⊆ X) → (bigConj e l).vars ⊆ X
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => Finset.union_subset (h φ (List.mem_cons_self ..))
      (vars_bigConj he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

theorem vars_conjL {x : ℕ} (hx : x ∈ X) {l : List (Fml τL ℕ)} (h : ∀ φ ∈ l, φ.vars ⊆ X) :
    (conjL x l).vars ⊆ X := vars_bigConj (vars_eq hx hx) l h

end Vars

theorem vars_ctrAx {X : Finset ℕ} (h0 : 0 ∈ X) (b c : ℕ → LSym) (m : ℕ) :
    (ctrAx b c m).vars ⊆ X :=
  vars_gall (Finset.singleton_subset_iff.2 h0) (vars_eq h0 h0) (vars_conjL h0 fun φ hφ => by
    rcases List.mem_cons.1 hφ with rfl | hφ
    · exact vars_un h0
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
      exact vars_iffF (vars_un h0) (vars_conj (vars_un h0) (vars_un h0)))

theorem vars_zeroF {X : Finset ℕ} {x : ℕ} (hx : x ∈ X) (b : ℕ → LSym) (m : ℕ) :
    (zeroF b m x).vars ⊆ X :=
  vars_conjL hx fun φ hφ => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    exact vars_un hx

theorem vars_incF {X : Finset ℕ} {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) (b c : ℕ → LSym) (m : ℕ) :
    (incF b c m x y).vars ⊆ X :=
  vars_conjL hx fun φ hφ => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    exact vars_iffF (vars_un hy) (vars_xorF (vars_un hx) (vars_un hx))

/-- `φ_m` and `ψ_m` use only the two variables `0` and `1`. -/
theorem vars_phiL (m : ℕ) : (phiL m).vars ⊆ {0, 1} := by
  have hU : ({0} : Finset ℕ) ⊆ {0, 1} := by simp
  have hE : ({0, 1} : Finset ℕ) ⊆ {0, 1} := le_rfl
  refine vars_conj (vars_ctrAx h001 _ _ m) (vars_conj ?_ (vars_conj ?_ (vars_conj ?_ ?_)))
  · exact vars_gall hU (vars_eq h001 h001) (vars_imp (vars_un h001)
      (vars_conj (vars_un h001) (vars_zeroF h001 _ _)))
  · exact vars_gall hE (vars_bin h001 h101) (vars_imp (vars_conj (vars_un h001) (vars_un h001))
      (vars_conj (vars_un h101) (vars_incF h001 h101 _ _ _)))
  · exact vars_gall hE (vars_bin h001 h101) (vars_imp (vars_conj (vars_un h001) (vars_un h001))
      (vars_conj (vars_un h101) (vars_incF h001 h101 _ _ _)))
  · exact vars_gall hU (vars_eq h001 h001) (vars_imp (vars_conj (vars_un h001) (vars_un h001))
      (vars_un h001))

theorem vars_psiL (m : ℕ) : (psiL m).vars ⊆ {0, 1} := by
  have hU : ({0} : Finset ℕ) ⊆ {0, 1} := by simp
  have h1 : ({1} : Finset ℕ) ⊆ {0, 1} := by simp
  have hE : ({0, 1} : Finset ℕ) ⊆ {0, 1} := le_rfl
  refine vars_conj (vars_ctrAx h001 _ _ m) (vars_conj ?_ (vars_conj ?_ (vars_conj ?_
    (vars_conj ?_ ?_))))
  · exact vars_ex hU (vars_conj (vars_un h001) (vars_conj (vars_un h001) (vars_zeroF h001 _ _)))
  · exact vars_gall hU (vars_eq h001 h001) (vars_imp (vars_conj (vars_un h001) (vars_un h001))
      (vars_disj (vars_ex h1 (vars_conj (vars_bin h001 h101) (vars_un h101)))
        (vars_ex h1 (vars_conj (vars_bin h001 h101) (vars_un h101)))))
  · exact vars_gall hE (vars_bin h001 h101) (vars_imp (vars_conj (vars_un h001)
      (vars_conj (vars_un h101) (vars_un h001))) (vars_incF h001 h101 _ _ _))
  · exact vars_gall hE (vars_bin h001 h101) (vars_imp (vars_conj (vars_un h001)
      (vars_conj (vars_un h101) (vars_un h001))) (vars_incF h001 h101 _ _ _))
  · exact vars_gall hU (vars_eq h001 h001) (vars_imp (vars_conj (vars_un h001) (vars_un h001))
      (vars_un h001))

theorem size_un_le (U : LSym) (x : ℕ) : (un U x).size ≤ 3 := by
  show U.ar + 1 ≤ 3
  cases U <;> simp [LSym.ar]

theorem size_bin_le (T : LSym) (x y : ℕ) : (bin T x y).size ≤ 3 := by
  show T.ar + 1 ≤ 3
  cases T <;> simp [LSym.ar]

theorem size_imp (φ ψ : Fml τL ℕ) : (imp φ ψ).size = φ.size + ψ.size + 3 := by
  simp only [imp, size]
  omega

theorem size_iffF (φ ψ : Fml τL ℕ) : (iffF φ ψ).size = 2 * φ.size + 2 * ψ.size + 7 := by
  simp only [iffF, size, size_imp]
  omega

theorem size_gall (xs : Finset ℕ) (α φ : Fml τL ℕ) :
    (gall xs α φ).size = xs.card + α.size + φ.size + 4 := by
  simp only [gall, size]
  omega

theorem size_ctrAx (b c : ℕ → LSym) (m : ℕ) : (ctrAx b c m).size ≤ 28 * m + 39 := by
  have h := size_conjL_le 0 (un (c 0) 0 :: (List.range m).map fun i =>
    iffF (un (c (i + 1)) 0) (conj (un (c i) 0) (un (b i) 0))) 27 fun φ hφ => by
      rcases List.mem_cons.1 hφ with rfl | hφ
      · exact (size_un_le _ _).trans (by norm_num)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
        rw [size_iffF]
        simp only [size]
        have := size_un_le (c (i + 1)) 0
        have := size_un_le (c i) 0
        have := size_un_le (b i) 0
        omega
  simp only [List.length_cons, List.length_map, List.length_range] at h
  simp only [ctrAx, allU, size_gall, Finset.card_singleton]
  simp only [size]
  nlinarith

theorem size_zeroF (b : ℕ → LSym) (m x : ℕ) : (zeroF b m x).size ≤ 5 * m + 3 := by
  have h := size_conjL_le x ((List.range m).map fun i => neg (un (b i) x)) 4 fun φ hφ => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    simp only [size]
    have := size_un_le (b i) x
    omega
  simp only [List.length_map, List.length_range] at h
  unfold zeroF
  omega

theorem size_incF (b c : ℕ → LSym) (m x y : ℕ) : (incF b c m x y).size ≤ 54 * m + 3 := by
  have h := size_conjL_le x ((List.range m).map fun i =>
    iffF (un (b i) y) (xorF (un (b i) x) (un (c i) x))) 53 fun φ hφ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
      rw [size_iffF]
      simp only [xorF, size, size_iffF]
      have := size_un_le (b i) y
      have := size_un_le (b i) x
      have := size_un_le (c i) x
      omega
  simp only [List.length_map, List.length_range] at h
  unfold incF
  omega

/-- **`|φ_m| + |ψ_m| = O(m)`.** -/
theorem size_phiL_psiL (m : ℕ) : (phiL m).size + (psiL m).size ≤ 300 * m + 400 := by
  have c1 := size_ctrAx LSym.B LSym.C m
  have c2 := size_ctrAx LSym.B' LSym.C' m
  have z1 := size_zeroF LSym.B m 0
  have z2 := size_zeroF LSym.B' m 0
  have i1 := size_incF LSym.B LSym.C m 0 1
  have i2 := size_incF LSym.B' LSym.C' m 0 1
  have u1 := size_un_le LSym.P 0
  have u2 := size_un_le LSym.M 0
  have u3 := size_un_le LSym.M 1
  have u4 := size_un_le (LSym.C m) 0
  have u5 := size_un_le LSym.Q 0
  have u6 := size_un_le LSym.M' 0
  have u7 := size_un_le LSym.M' 1
  have u8 := size_un_le (LSym.C' m) 0
  have b1 := size_bin_le LSym.R 0 1
  have b2 := size_bin_le LSym.S 0 1
  simp only [phiL, psiL, xiL, phi1, phi2, phi3, xi1, xi2, xi3, xi4, allU, allE, size_gall,
    size_imp, size_disj, Finset.card_singleton, size]
  have e2 : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [e2]
  omega

/-- The left vocabulary. -/
def SA : Set LSym := {T | T ∈ σ0 ∨ T = .M ∨ ∃ i, T = .B i ∨ T = .C i}

/-- The right vocabulary. -/
def SB : Set LSym := {T | T ∈ σ0 ∨ T = .M' ∨ ∃ i, T = .B' i ∨ T = .C' i}

section Syms

variable {S : Set LSym}

theorem syms_un_sub {U : LSym} {x : ℕ} (h : U ∈ S) : (un U x).syms ⊆ S :=
  Set.singleton_subset_iff.2 h

theorem syms_bin_sub {T : LSym} {x y : ℕ} (h : T ∈ S) : (bin T x y).syms ⊆ S :=
  Set.singleton_subset_iff.2 h

theorem syms_conjL_sub {x : ℕ} {l : List (Fml τL ℕ)} (h : ∀ φ ∈ l, φ.syms ⊆ S) :
    (conjL x l).syms ⊆ S :=
  syms_bigConj (Set.empty_subset _) l h

theorem syms_ctrAx_sub {b c : ℕ → LSym} {m : ℕ} (hb : ∀ i, b i ∈ S) (hc : ∀ i, c i ∈ S) :
    (ctrAx b c m).syms ⊆ S :=
  Set.union_subset (Set.empty_subset _) (syms_conjL_sub fun φ hφ => by
    rcases List.mem_cons.1 hφ with rfl | hφ
    · exact syms_un_sub (x := 0) (hc 0)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
      exact Set.union_subset (Set.union_subset (syms_un_sub (x := 0) (hc _))
        (Set.union_subset (syms_un_sub (x := 0) (hc _)) (syms_un_sub (x := 0) (hb _))))
        (Set.union_subset (Set.union_subset (syms_un_sub (x := 0) (hc _))
          (syms_un_sub (x := 0) (hb _))) (syms_un_sub (x := 0) (hc _))))

theorem syms_zeroF_sub {b : ℕ → LSym} {m x : ℕ} (hb : ∀ i, b i ∈ S) : (zeroF b m x).syms ⊆ S :=
  syms_conjL_sub fun φ hφ => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    exact syms_un_sub (x := x) (hb _)

theorem syms_incF_sub {b c : ℕ → LSym} {m x y : ℕ} (hb : ∀ i, b i ∈ S) (hc : ∀ i, c i ∈ S) :
    (incF b c m x y).syms ⊆ S :=
  syms_conjL_sub fun φ hφ => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    have hx : (xorF (un (b i) x) (un (c i) x)).syms ⊆ S :=
      Set.union_subset
        (Set.union_subset (syms_un_sub (x := x) (hb _)) (syms_un_sub (x := x) (hc _)))
        (Set.union_subset (syms_un_sub (x := x) (hc _)) (syms_un_sub (x := x) (hb _)))
    exact Set.union_subset (Set.union_subset (syms_un_sub (x := y) (hb _)) hx)
      (Set.union_subset hx (syms_un_sub (x := y) (hb _)))

end Syms

theorem syms_phiL (m : ℕ) : (phiL m).syms ⊆ SA := by
  have h0 : ∀ T ∈ σ0, T ∈ SA := fun T h => Or.inl h
  have hR : LSym.R ∈ SA := h0 _ (by simp [σ0])
  have hS : LSym.S ∈ SA := h0 _ (by simp [σ0])
  have hP : LSym.P ∈ SA := h0 _ (by simp [σ0])
  have hQ : LSym.Q ∈ SA := h0 _ (by simp [σ0])
  have hM : LSym.M ∈ SA := Or.inr (Or.inl rfl)
  have hB : ∀ i, LSym.B i ∈ SA := fun i => Or.inr (Or.inr ⟨i, Or.inl rfl⟩)
  have hC : ∀ i, LSym.C i ∈ SA := fun i => Or.inr (Or.inr ⟨i, Or.inr rfl⟩)
  refine Set.union_subset (syms_ctrAx_sub hB hC) (Set.union_subset ?_ (Set.union_subset ?_
    (Set.union_subset ?_ ?_)))
  · exact Set.union_subset (Set.empty_subset _) (Set.union_subset (syms_un_sub (x := 0) hP)
      (Set.union_subset (syms_un_sub (x := 0) hM) (syms_zeroF_sub hB)))
  · exact Set.union_subset (syms_bin_sub (x := 0) (y := 1) hR) (Set.union_subset
      (Set.union_subset (syms_un_sub (x := 0) hM) (syms_un_sub (x := 0) (hC m)))
      (Set.union_subset (syms_un_sub (x := 1) hM) (syms_incF_sub hB hC)))
  · exact Set.union_subset (syms_bin_sub (x := 0) (y := 1) hS) (Set.union_subset
      (Set.union_subset (syms_un_sub (x := 0) hM) (syms_un_sub (x := 0) (hC m)))
      (Set.union_subset (syms_un_sub (x := 1) hM) (syms_incF_sub hB hC)))
  · exact Set.union_subset (Set.empty_subset _) (Set.union_subset
      (Set.union_subset (syms_un_sub (x := 0) hM) (syms_un_sub (x := 0) (hC m)))
      (syms_un_sub (x := 0) hQ))

theorem syms_psiL (m : ℕ) : (psiL m).syms ⊆ SB := by
  have h0 : ∀ T ∈ σ0, T ∈ SB := fun T h => Or.inl h
  have hR : LSym.R ∈ SB := h0 _ (by simp [σ0])
  have hS : LSym.S ∈ SB := h0 _ (by simp [σ0])
  have hP : LSym.P ∈ SB := h0 _ (by simp [σ0])
  have hQ : LSym.Q ∈ SB := h0 _ (by simp [σ0])
  have hM : LSym.M' ∈ SB := Or.inr (Or.inl rfl)
  have hB : ∀ i, LSym.B' i ∈ SB := fun i => Or.inr (Or.inr ⟨i, Or.inl rfl⟩)
  have hC : ∀ i, LSym.C' i ∈ SB := fun i => Or.inr (Or.inr ⟨i, Or.inr rfl⟩)
  refine Set.union_subset (syms_ctrAx_sub hB hC) (Set.union_subset ?_ (Set.union_subset ?_
    (Set.union_subset ?_ (Set.union_subset ?_ ?_))))
  · exact Set.union_subset (syms_un_sub (x := 0) hP)
      (Set.union_subset (syms_un_sub (x := 0) hM) (syms_zeroF_sub hB))
  · exact Set.union_subset (Set.empty_subset _) (Set.union_subset
      (Set.union_subset (syms_un_sub (x := 0) hM) (syms_un_sub (x := 0) (hC m)))
      (Set.union_subset
        (Set.union_subset (syms_bin_sub (x := 0) (y := 1) hR) (syms_un_sub (x := 1) hM))
        (Set.union_subset (syms_bin_sub (x := 0) (y := 1) hS) (syms_un_sub (x := 1) hM))))
  · exact Set.union_subset (syms_bin_sub (x := 0) (y := 1) hR) (Set.union_subset
      (Set.union_subset (syms_un_sub (x := 0) hM)
        (Set.union_subset (syms_un_sub (x := 1) hM) (syms_un_sub (x := 0) (hC m))))
      (syms_incF_sub hB hC))
  · exact Set.union_subset (syms_bin_sub (x := 0) (y := 1) hS) (Set.union_subset
      (Set.union_subset (syms_un_sub (x := 0) hM)
        (Set.union_subset (syms_un_sub (x := 1) hM) (syms_un_sub (x := 0) (hC m))))
      (syms_incF_sub hB hC))
  · exact Set.union_subset (Set.empty_subset _) (Set.union_subset
      (Set.union_subset (syms_un_sub (x := 0) hM) (syms_un_sub (x := 0) (hC m)))
      (syms_un_sub (x := 0) hQ))

/-- **The common vocabulary is `σ₀ = {R, S, P, Q}`.** -/
theorem common_syms (m : ℕ) : (phiL m).syms ∩ (psiL m).syms = σ0 := by
  apply Set.Subset.antisymm
  · rintro T ⟨h1, h2⟩
    rcases syms_phiL m h1 with h | rfl | ⟨i, rfl | rfl⟩
    · exact h
    · rcases syms_psiL m h2 with h | h | ⟨j, h | h⟩
      · exact h
      · exact absurd h (by decide)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
    · rcases syms_psiL m h2 with h | h | ⟨j, h | h⟩
      · exact h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
    · rcases syms_psiL m h2 with h | h | ⟨j, h | h⟩
      · exact h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
  · intro T hT
    simp only [σ0, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inr (Or.inl (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl))))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl)))))⟩
    · exact ⟨Or.inr (Or.inl (Or.inr (Or.inl rfl))), Or.inr (Or.inl (Or.inl rfl))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩

/-! ### Theorem `int:thm:lower` -/

/-- The bounds for an interpolant of `φ_m ⊨ ψ_m`: `2^(2^m - 1) ≤ |θ|³`, `2^m - 1 < 3 |θ|_dag`,
`2^m - 1 ≤ 2 qr(θ)`. -/
theorem lower_bounds {m : ℕ} {θ : Fml τL ℕ} (hθ : θ.IsGF) (hs : θ.IsSentence)
    (hσ : θ.syms ⊆ (phiL m).syms ∩ (psiL m).syms)
    (h1 : Entails.{u} (phiL m) θ) (h2 : Entails.{u} θ (psiL m)) :
    2 ^ (2 ^ m - 1) ≤ θ.size ^ 3 ∧ 2 ^ m - 1 < 3 * θ.dag ∧ 2 ^ m - 1 ≤ 2 * θ.qr := by
  have hσ0 : θ.syms ⊆ σ0 := hσ.trans (common_syms m).le
  have hd : ∀ w ∈ words (2 ^ m - 1), Dist (2 ^ m - 1) w θ := fun w hw =>
    dist_of_interpolant.{u} hσ0 h1 h2 (length_of_mem_words hw)
  obtain ⟨hc, hq⟩ := trace_lemma (ℓ := 2 ^ m - 1) hθ hs hσ0
  rw [Finset.filter_true_of_mem hd, card_words] at hc
  have hsz := size_lt_two_pow_dagS θ
  have hdag : dagS θ.subF ≤ θ.dag := by
    unfold dag
    omega
  refine ⟨hc, ?_, ?_⟩
  · have h3 : θ.size ^ 3 < (2 ^ dagS θ.subF) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    rw [← pow_mul] at h3
    have h4 := lt_of_le_of_lt hc h3
    rw [Nat.pow_lt_pow_iff_right (by norm_num)] at h4
    omega
  · obtain ⟨w, hw⟩ := Finset.card_pos.1
      (show 0 < (words (2 ^ m - 1)).card by rw [card_words]; positivity)
    exact hq w hw (hd w hw)

/-- **005, Theorem `int:thm:lower`.** For every `m`:
* `φ_m` and `ψ_m` are sentences of UGF₁ that use only two variables (so they lie in `GF²`);
* `|φ_m| + |ψ_m| ≤ 300 m + 400`;
* their common vocabulary is `σ₀ = {R, S, P, Q}` (two binary and two unary symbols);
* `φ_m ⊨ ψ_m`;
* every interpolant `θ` (a GF sentence over the common vocabulary, in particular every UGF₁
  interpolant) satisfies `|θ|³ ≥ 2^(2^m - 1)`, `3 |θ|_dag > 2^m - 1` and `2 qr(θ) ≥ 2^m - 1`.
That is, `|θ| ≥ 2^(2^Ω(m))`, `|θ|_dag ≥ 2^Ω(m)` and `qr(θ) ≥ 2^Ω(m)`. -/
theorem lower (m : ℕ) :
    ((phiL m).IsUGF1 ∧ (phiL m).IsSentence ∧ (phiL m).vars ⊆ {0, 1}) ∧
    ((psiL m).IsUGF1 ∧ (psiL m).IsSentence ∧ (psiL m).vars ⊆ {0, 1}) ∧
    (phiL m).size + (psiL m).size ≤ 300 * m + 400 ∧
    (phiL m).syms ∩ (psiL m).syms = σ0 ∧
    Entails.{u} (phiL m) (psiL m) ∧
    ∀ θ : Fml τL ℕ, θ.IsGF → θ.IsSentence → θ.syms ⊆ (phiL m).syms ∩ (psiL m).syms →
      Entails.{u} (phiL m) θ → Entails.{u} θ (psiL m) →
      2 ^ (2 ^ m - 1) ≤ θ.size ^ 3 ∧ 2 ^ m - 1 < 3 * θ.dag ∧ 2 ^ m - 1 ≤ 2 * θ.qr :=
  ⟨⟨(ugf1_phiL m).1, (ugf1_phiL m).2, vars_phiL m⟩,
    ⟨(ugf1_psiL m).1, (ugf1_psiL m).2, vars_psiL m⟩, size_phiL_psiL m, common_syms m,
    entails_phiL_psiL m, fun _ hθ hs hσ h1 h2 => lower_bounds hθ hs hσ h1 h2⟩

/-- **Theorem `int:thm:lower` for the construction**: the interpolant computed by `interp` for
`φ_m ⊨ ψ_m` exists and meets the lower bounds. -/
theorem lower_interp (m : ℕ) : ∃ θ, interp (phiL m) (psiL m) = some θ ∧
    2 ^ (2 ^ m - 1) ≤ θ.size ^ 3 ∧ 2 ^ m - 1 < 3 * θ.dag ∧ 2 ^ m - 1 ≤ 2 * θ.qr := by
  obtain ⟨⟨hu1, hs1, -⟩, ⟨hu2, hs2, -⟩, -, -, hent, hlow⟩ := lower.{0} m
  obtain ⟨h1, h2⟩ := cip.{0} (fun T => LSym.ar_pos T) hu1 hs1 hu2 hs2
  obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.1 (h1.2 hent)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h2 θ hθ
  exact ⟨θ, hθ, hlow θ a1.1.1 a2 a3 a4 a5⟩

end UGF

end Dissertation
