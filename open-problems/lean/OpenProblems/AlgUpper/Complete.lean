import OpenProblems.AlgUpper.PumpE

/-!
# 001, upper bound: completeness of certificates

Lemma `alg:quant:pump` with the recursion `(alg:quant:rec)` over the levels, and the size bound of
Subsection `alg:quant:cert`. Every model of a normal system has a valid certificate of size at
most `Sz d k (max s₀ m)` (`complete_core`).

At index `k` the pump runs with the rounding exponent `c = 4 e_k`; the children of a node are the
certificates of the section structures of its vertices, built with the parameter `d · u(a)`; the
rounding gap of `u(a)` makes the boundary marginals of the rounded profile agree with the counts of
the children (`child_ext`).
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

/-! ## Arithmetic -/

theorem one_le_ee (d : ℕ) : ∀ k, 1 ≤ ee d k
  | 0 => by simp [ee]
  | k + 1 => by
    have h := one_le_ee d k
    unfold ee
    apply Nat.one_le_pow
    have h1 : 0 < DD d := by unfold DD; positivity
    have h2 : 0 < (4 * ee d k) ^ (d + 1) := Nat.pow_pos (by omega)
    positivity

theorem KK_mono (d k : ℕ) {x y : ℕ} (h : x ≤ y) : KK d k x ≤ KK d k y :=
  Nat.pow_le_pow_left h _

theorem Sz_mono (d : ℕ) : ∀ k, Monotone (Sz d k)
  | 0 => fun _ _ h => KK_mono d 1 h
  | k + 1 => fun x y h => by
    unfold Sz
    have h1 := KK_mono d (k + 2) h
    have h2 := Sz_mono d k (Nat.mul_le_mul_left d h1)
    exact Nat.mul_le_mul h1 (Nat.add_le_add_left h2 1)

/-- The pump bound gives `t¹⁰⁰ ≤ K_{k+1}(x)`. -/
theorem pump_exp (d k : ℕ) {x t : ℕ} (hx : 1 ≤ x)
    (ht : t ≤ x ^ (DD d * (4 * ee d k) ^ (d + 1) * (6 * DD d * (4 * ee d k) ^ (d + 1)) ^ s0 d)) :
    t ^ 100 ≤ KK d (k + 1) x := by
  set F := (4 * ee d k) ^ (d + 1) with hF
  have hF1 : 1 ≤ F := Nat.one_le_pow _ _ (by have := one_le_ee d k; omega)
  have hD1 : 1 ≤ DD d := Nat.one_le_pow _ _ (by norm_num)
  calc t ^ 100 ≤ (x ^ (DD d * F * (6 * DD d * F) ^ s0 d)) ^ 100 := Nat.pow_le_pow_left ht _
    _ = x ^ (100 * DD d * F * (6 * DD d * F) ^ s0 d) := by rw [← pow_mul]; ring_nf
    _ ≤ x ^ ((100 * DD d * F) ^ (s0 d + 3)) := by
        apply Nat.pow_le_pow_right hx
        have h1 : 1 ≤ 100 * DD d * F := by
          calc 1 = 1 * 1 * 1 := by norm_num
            _ ≤ 100 * DD d * F := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hD1) hF1
        have h2 : (6 * DD d * F) ^ s0 d ≤ (100 * DD d * F) ^ s0 d :=
          Nat.pow_le_pow_left (by nlinarith) _
        calc 100 * DD d * F * (6 * DD d * F) ^ s0 d
            ≤ 100 * DD d * F * (100 * DD d * F) ^ s0 d := Nat.mul_le_mul_left _ h2
          _ = (100 * DD d * F) ^ (s0 d + 1) := by ring
          _ ≤ (100 * DD d * F) ^ (s0 d + 3) := Nat.pow_le_pow_right h1 (by omega)
    _ = KK d (k + 1) x := by simp only [KK, ee, hF]

/-- The child parameter: `K_{k}(max s₀ (d u)) ≤ u^{4 e_k}` once `u ≥ s₀ ≥ d`. -/
theorem child_exp (d k v : ℕ) (hv : s0 d ≤ v) :
    KK d k (max (s0 d) (d * v)) ≤ v ^ (4 * ee d k) := by
  have hdv : d ≤ v := (d_le_s0 d).trans hv
  have hv1 : 1 ≤ v := le_trans (by have := sixteen_le_s0 d; omega) hv
  have hy : max (s0 d) (d * v) ≤ v ^ 2 := by
    apply max_le
    · exact hv.trans (Nat.le_self_pow (by norm_num) v)
    · rw [pow_two]
      exact Nat.mul_le_mul_right v hdv
  calc KK d k (max (s0 d) (d * v)) ≤ (v ^ 2) ^ ee d k := Nat.pow_le_pow_left hy _
    _ = v ^ (2 * ee d k) := by rw [← pow_mul]
    _ ≤ v ^ (4 * ee d k) := Nat.pow_le_pow_right hv1 (by omega)

/-! ## Sections -/

variable {S : Sys}

theorem foldr_max_le' {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))


theorem maxAr_sec_le {k : ℕ} (h : S.maxAr ≤ k + 3) : S.sec.maxAr ≤ k + 2 := by
  unfold Sys.maxAr
  apply foldr_max_le'
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have he' : e ∈ S.eqs := (mem_higher.mp he).1
  rw [height_sec (mem_higher.mp he).2]
  have := (height_le_maxAr he').trans h
  omega

/-- **The boundary marginals of a rounded profile** are the counts of the child certificate. -/
theorem child_ext {A : Type} (M : ℕ → List A → Prop) (u : A → ℕ) (a : A) (d c : ℕ)
    (hd : Fintype.card (Ty S) ≤ d) (hgap : ∀ τ, prof S M a τ ≤ u a ∨
      ((u a ^ c : ℕ) : ℕ∞) ≤ prof S M a τ) (K : ℕ) (hK : K ≤ u a ^ c) (n : Node S.sec)
    (h1 : ∀ U : UT S.sec → Prop, {b | U (utOf S.sec (secM M a) b)}.encard ≤ (d * u a : ℕ) →
      n.cnt U = {b | U (utOf S.sec (secM M a) b)}.encard)
    (h2 : ∀ U : UT S.sec → Prop, (K : ℕ∞) ≤ {b | U (utOf S.sec (secM M a) b)}.encard →
      n.cnt U = ⊤) (σ : S.sec.U1 → Bool) :
    n.cnt (fun υ => υ.un = σ) = childExt S (rprof S M u a) σ := by
  have hold := secExt (S := S) M a σ
  by_cases hall : ∀ τ ∈ Finset.univ.filter (fun τ : Ty S => ∀ R : S.sec.U1, τ.r12 R.1 = σ R),
      prof S M a τ ≤ u a
  · have heq : childExt S (rprof S M u a) σ = childExt S (prof S M a) σ := by
      unfold childExt
      apply Finset.sum_congr rfl
      intro τ hτ
      unfold rprof
      rw [if_pos (hall τ hτ)]
    rw [heq, ← hold]
    apply h1 (fun υ => υ.un = σ)
    show {b | (utOf S.sec (secM M a) b).un = σ}.encard ≤ (d * u a : ℕ)
    rw [hold]
    unfold childExt
    calc ∑ τ ∈ Finset.univ.filter (fun τ : Ty S => ∀ R : S.sec.U1, τ.r12 R.1 = σ R),
          prof S M a τ
        ≤ ∑ _τ ∈ Finset.univ.filter (fun τ : Ty S => ∀ R : S.sec.U1, τ.r12 R.1 = σ R),
          (u a : ℕ∞) := Finset.sum_le_sum hall
      _ = ((Finset.univ.filter (fun τ : Ty S => ∀ R : S.sec.U1, τ.r12 R.1 = σ R)).card : ℕ∞) *
          (u a : ℕ∞) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d * u a : ℕ) : ℕ∞) := by
          push_cast
          gcongr
          exact_mod_cast (Finset.card_le_univ _).trans hd
  · push_neg at hall
    obtain ⟨τ, hτF, hτu⟩ := hall
    have htop : childExt S (rprof S M u a) σ = ⊤ := by
      unfold childExt
      apply top_le_iff.mp
      refine le_trans ?_ (Finset.single_le_sum (f := rprof S M u a) (fun _ _ => zero_le) hτF)
      unfold rprof
      rw [if_neg (not_le.mpr hτu)]
    rw [htop]
    apply h2 (fun υ => υ.un = σ)
    show (K : ℕ∞) ≤ {b | (utOf S.sec (secM M a) b).un = σ}.encard
    rw [hold]
    calc (K : ℕ∞) ≤ ((u a ^ c : ℕ) : ℕ∞) := by exact_mod_cast hK
      _ ≤ prof S M a τ := (hgap τ).resolve_left (not_le.mpr hτu)
      _ ≤ childExt S (prof S M a) σ := Finset.single_le_sum (f := prof S M a)
          (fun _ _ => zero_le) hτF

/-! ## The root node -/

/-- The further properties of the root node in Lemma `alg:quant:pump`, for `x = max(s₀, m)`: it
realizes exactly the unary types realized in `M`, its size is at most `K_{k+1}(x)`, and every finite
coordinate of a computed profile is at most `K_{k+1}(x)`. -/
structure RootOK (d k : ℕ) (S : Sys) {A : Type} (M : ℕ → List A → Prop) (m : ℕ) (n : Node S) :
    Prop where
  realized : ∀ υ, n.realized υ ↔ realizedOf M S υ
  size : n.size ≤ KK d (k + 1) (max (s0 d) m)
  profH : ∀ i τ, n.profH i τ ≠ ⊤ → n.profH i τ ≤ (KK d (k + 1) (max (s0 d) m) : ℕ∞)
  profR : ∀ ρ τ, n.profR ρ τ ≠ ⊤ → n.profR ρ τ ≤ (KK d (k + 1) (max (s0 d) m) : ℕ∞)

theorem rprof_le_u {A : Type} {M : ℕ → List A → Prop} {u : A → ℕ} {a : A} {τ : Ty S}
    (h : rprof S M u a τ ≠ ⊤) : rprof S M u a τ ≤ u a := by
  unfold rprof at h ⊢
  split_ifs with h1
  · exact h1
  · rw [if_neg h1] at h
    exact absurd rfl h

theorem rootOK_of {A : Type} {M : ℕ → List A → Prop} {d k m : ℕ} {u : A → ℕ} {t : ℕ}
    (P : Pre S A M u t) (hut : ∀ a, u a ≤ t) (ht : 1 ≤ t)
    (h100 : t ^ 100 ≤ KK d (k + 1) (max (s0 d) m)) (hsize : P.node.size ≤ t ^ 26)
    (hpH : ∀ i τ, P.node.profH i τ = rprof S M u (P.hv i) τ)
    (hpR : ∀ ρ τ, P.node.profR ρ τ = rprof S M u (P.rv ρ) τ) :
    RootOK d k S M m P.node := by
  have hK : ∀ a, (u a : ℕ∞) ≤ (KK d (k + 1) (max (s0 d) m) : ℕ∞) := by
    intro a
    have : u a ≤ KK d (k + 1) (max (s0 d) m) :=
      (hut a).trans ((Nat.le_self_pow (by norm_num) t).trans h100)
    exact_mod_cast this
  refine ⟨P.realized_iff, ?_, ?_, ?_⟩
  · exact hsize.trans ((Nat.pow_le_pow_right ht (by norm_num)).trans h100)
  · intro i τ h
    rw [hpH] at h ⊢
    exact (rprof_le_u h).trans (hK _)
  · intro ρ τ h
    rw [hpR] at h ⊢
    exact (rprof_le_u h).trans (hK _)

/-! ## Completeness -/

/-- **Completeness of certificates** (Lemma `alg:quant:pump`, certificate form, with the recursion
over the levels). Every model `M` (of any cardinality) of a well-formed normal system `S` of maximum
arity at most `k + 2` has a valid certificate of size at most `Sz d k (max s₀ m)`, whose root counts
every set of unary types exactly up to `m` and as infinite from `K_{k+1}(max s₀ m)` on, and whose
root node satisfies `RootOK`. Here `d` bounds the number of 2-types and of nullary symbols of all
iterated sections. -/
theorem complete_core (d : ℕ) (hd1 : 1 ≤ d) : ∀ (k : ℕ) (S : Sys), S.WF → S.maxAr ≤ k + 2 →
    (∀ j, Fintype.card (Ty (Sys.sec^[j] S)) ≤ d ∧ (Sys.sec^[j] S).N0.card ≤ d) →
    ∀ {A : Type} [Nonempty A] (M : ℕ → List A → Prop), S.Holds M → ∀ m : ℕ,
    ∃ c : Cert k S, ValidCore k S c ∧ Cert.size k S c ≤ Sz d k (max (s0 d) m) ∧
      (∀ U : UT S → Prop,
        ({a | U (utOf S M a)}.encard ≤ m → c.node.cnt U = {a | U (utOf S M a)}.encard) ∧
        ((KK d (k + 1) (max (s0 d) m) : ℕ∞) ≤ {a | U (utOf S M a)}.encard → c.node.cnt U = ⊤)) ∧
      RootOK d k S M m c.node
  | 0, S, hS, hmax, hit, A, _, M, hM, m => by
    have hx : s0 d ≤ max (s0 d) m := le_max_left _ _
    have hx1 : 1 ≤ max (s0 d) m := le_trans (by have := sixteen_le_s0 d; omega) hx
    obtain ⟨u, t, P, hgap, hut, hxt, htx, hOK, hpH, hpR, hcnt, hsize, hcount⟩ :=
      pump_node (M := M) hS hM (hit 0).1 (hit 0).2 (4 * ee d 0)
        (by have := one_le_ee d 0; omega) (max (s0 d) m) hx
    have h100 := pump_exp d 0 hx1 htx
    have ht2 : 2 ≤ t := le_trans (by have := sixteen_le_s0 d; omega) (hx.trans hxt)
    refine ⟨P.node, ⟨hmax, hOK⟩, ?_, fun U => ⟨fun hU => ?_, fun hU => ?_⟩,
      rootOK_of P (fun a => (hut a).2) (by omega) h100 hsize hpH hpR⟩
    · show P.node.size ≤ KK d 1 (max (s0 d) m)
      exact hsize.trans ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans h100)
    · exact (hcnt U).1 (hU.trans (by exact_mod_cast le_max_right _ _))
    · apply (hcnt U).2
      refine lt_of_lt_of_le ?_ hU
      have : t ^ 2 < t ^ 100 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      exact_mod_cast lt_of_lt_of_le this h100
  | k + 1, S, hS, hmax, hit, A, _, M, hM, m => by
    have hx : s0 d ≤ max (s0 d) m := le_max_left _ _
    have hx1 : 1 ≤ max (s0 d) m := le_trans (by have := sixteen_le_s0 d; omega) hx
    obtain ⟨u, t, P, hgap, hut, hxt, htx, hOK, hpH, hpR, hcnt, hsize, hcount⟩ :=
      pump_node (M := M) hS hM (hit 0).1 (hit 0).2 (4 * ee d (k + 1))
        (by have := one_le_ee d (k + 1); omega) (max (s0 d) m) hx
    have h100 := pump_exp d (k + 1) hx1 htx
    have ht2 : 2 ≤ t := le_trans (by have := sixteen_le_s0 d; omega) (hx.trans hxt)
    have hus : ∀ a, s0 d ≤ u a := fun a => hx.trans (hut a).1
    -- the children
    have hit' : ∀ j, Fintype.card (Ty (Sys.sec^[j] S.sec)) ≤ d ∧ (Sys.sec^[j] S.sec).N0.card ≤ d :=
      fun j => by
        have := hit (j + 1)
        rwa [Function.iterate_succ_apply] at this
    have hch := fun a : A => complete_core d hd1 k S.sec (sec_WF hS) (maxAr_sec_le hmax) hit'
      (secM M a) (section_model hS M hM a).1 (d * u a)
    choose ch hch using hch
    have hext : ∀ a σ, (ch a).node.cnt (fun υ => υ.un = σ) = childExt S (rprof S M u a) σ := by
      intro a σ
      exact child_ext M u a d (4 * ee d (k + 1)) (hit 0).1 (hgap a)
        (KK d (k + 1) (max (s0 d) (d * u a))) (child_exp d (k + 1) (u a) (hus a)) _
        (fun U hU => (hch a).2.2.1 U |>.1 (by exact_mod_cast hU))
        (fun U hU => (hch a).2.2.1 U |>.2 hU) σ
    -- the size of a child
    set x := max (s0 d) m with hxdef
    set Z := Sz d k (d * KK d (k + 2) x) with hZ
    have hchild : ∀ a, Cert.size k S.sec (ch a) ≤ Z := by
      intro a
      refine (hch a).2.1.trans (Sz_mono d k ?_)
      apply max_le
      · calc s0 d ≤ t := hx.trans hxt
          _ ≤ t ^ 100 := Nat.le_self_pow (by norm_num) t
          _ ≤ KK d (k + 2) x := h100
          _ ≤ d * KK d (k + 2) x := Nat.le_mul_of_pos_left _ hd1
      · apply Nat.mul_le_mul_left
        calc u a ≤ t := (hut a).2
          _ ≤ t ^ 100 := Nat.le_self_pow (by norm_num) t
          _ ≤ KK d (k + 2) x := h100
    refine ⟨⟨P.node, fun i => ch (P.hv i), fun ρ => ch (P.rv ρ)⟩,
      ⟨hOK, fun i => ⟨(hch _).1, ?_⟩, fun ρ => ⟨(hch _).1, ?_⟩⟩, ?_,
      fun U => ⟨fun hU => ?_, fun hU => ?_⟩,
      rootOK_of P (fun a => (hut a).2) (by omega) h100 hsize hpH hpR⟩
    · intro κ' hκ' σ
      have hκ'' := Option.some.inj hκ'
      subst hκ''
      rw [show P.node.profH i = rprof S M u (P.hv i) from funext (hpH i)]
      exact hext _ σ
    · intro κ' hκ' σ
      have hκ'' := Option.some.inj hκ'
      subst hκ''
      rw [show P.node.profR ρ = rprof S M u (P.rv ρ) from funext (hpR ρ)]
      exact hext _ σ
    · show P.node.size + ∑ i, Cert.size k S.sec (ch (P.hv i)) +
        ∑ ρ, Cert.size k S.sec (ch (P.rv ρ)) ≤ Sz d (k + 1) x
      have s1 : ∑ i : Fin P.nH, Cert.size k S.sec (ch (P.hv i)) ≤ P.nH * Z := by
        calc ∑ i : Fin P.nH, Cert.size k S.sec (ch (P.hv i)) ≤ ∑ _i : Fin P.nH, Z :=
              Finset.sum_le_sum (fun i _ => hchild _)
          _ = P.nH * Z := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ,
              Fintype.card_fin]
      have s2 : ∑ ρ : Fin P.nR, Cert.size k S.sec (ch (P.rv ρ)) ≤ P.nR * Z := by
        calc ∑ ρ : Fin P.nR, Cert.size k S.sec (ch (P.rv ρ)) ≤ ∑ _ρ : Fin P.nR, Z :=
              Finset.sum_le_sum (fun ρ _ => hchild _)
          _ = P.nR * Z := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ,
              Fintype.card_fin]
      have hK26 : t ^ 26 ≤ KK d (k + 2) x :=
        (Nat.pow_le_pow_right (by omega) (by norm_num)).trans h100
      have hK8 : t ^ 8 ≤ KK d (k + 2) x :=
        (Nat.pow_le_pow_right (by omega) (by norm_num)).trans h100
      have e : Sz d (k + 1) x = KK d (k + 2) x * (1 + Z) := rfl
      rw [e]
      calc P.node.size + ∑ i : Fin P.nH, Cert.size k S.sec (ch (P.hv i)) +
            ∑ ρ : Fin P.nR, Cert.size k S.sec (ch (P.rv ρ))
          ≤ t ^ 26 + P.nH * Z + P.nR * Z := Nat.add_le_add (Nat.add_le_add hsize s1) s2
        _ = t ^ 26 + (P.nH + P.nR) * Z := by ring
        _ ≤ KK d (k + 2) x + t ^ 8 * Z :=
            Nat.add_le_add hK26 (Nat.mul_le_mul_right Z hcount)
        _ ≤ KK d (k + 2) x + KK d (k + 2) x * Z :=
            Nat.add_le_add_left (Nat.mul_le_mul_right Z hK8) _
        _ = KK d (k + 2) x * (1 + Z) := by ring
    · exact (hcnt U).1 (hU.trans (by exact_mod_cast le_max_right _ _))
    · apply (hcnt U).2
      refine lt_of_lt_of_le ?_ hU
      have : t ^ 2 < t ^ 100 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      exact_mod_cast lt_of_lt_of_le this h100

end AlgUpper

end OpenProblems
