import OpenProblems.AlgUpper.Arith
import OpenProblems.AlgUpper.NormCorrect
import OpenProblems.AlgUpper.PumpModel

/-!
# 001, upper bound: satisfiability has certificates of fourfold exponential size

The upper-bound half of Theorem `alg:thm:exact`, in the form of a certificate bound. For a term
`T` of the ordered algebraic fragment `GRA(s, E, ¬, C, ∩, ∃)`,

* `CertOf T` is the type of certificates for `T` (Subsection `alg:quant:cert`): finite trees of
  nodes, one level per arity of the normal system of `T`, each node a finite table of natural
  numbers, Booleans, types and counts in `ℕ∞`;
* `Valid T c` is the explicit finitary test of Subsection `alg:quant:cert`; it does not quantify
  over structures;
* `csize T c` is the size of the certificate: the sum over its nodes of the cube of the number of
  core vertices, classes, records, 2-types and nullary symbols, plus all slot counts written in
  unary;
* `sound`: a valid certificate gives a model (Lemma `alg:lem:glue`, by induction on the tree);
* `complete`: a satisfiable term has a valid certificate of size at most
  `B(T.size) = 2^2^2^2^(64 (T.size + 1)²)` (Lemma `alg:quant:pump` and the size analysis at the
  end of Subsection `alg:quant:cert`).

Lemma `alg:quant:pump` itself is `pump_model` (in the form of the manuscript) and `complete_core`
(in the form of certificates, with the recursion over the levels).

**Input size.** The bound depends only on `T.size`, the number of nodes of `T`; arities are not
counted (`GRA.Term.size`). Every encoding of `T` has length at least `T.size`, so the bound is
uniform in the arities of the predicates, also when they are written in binary: by
`arity_compress_le`, only arities up to `T.size + 2` matter.

**Route.** The term is first replaced by `compress T`, whose arities are at most `T.size + 2`
(`sat_compress_iff`), and then by its normal system `nsys T` (Section `alg:sec:normal`). The number
of 2-types of every iterated section of `nsys T` is at most `d = 2^{1+4P}`, where `P` is the number
of symbols of `nsys T`; `P ≤ 4n² + 14n + 2` and the certificate depth is at most `n + 2`, for
`n = T.size`.
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

open Dissertation GRA GRA.Term

variable {τ : Vocab}

/-! ## Certificates for a term -/

/-- The certificate index of `T`: the maximum arity of its normal system, minus two. -/
def lvl (T : Term τ) : ℕ := (nsys T).maxAr - 2

/-- The type of certificates for `T` (Subsection `alg:quant:cert`). -/
abbrev CertOf (T : Term τ) : Type := Cert (lvl T) (nsys T)

/-- **Validity of a certificate** (Subsection `alg:quant:cert`): `T` belongs to the fragment and
every node of the certificate passes the local tests, with the boundary marginals of every child
given by the profile of its parent vertex. -/
def Valid (T : Term τ) (c : CertOf T) : Prop :=
  T.Uses Alg.algOps ∧ ValidCore (lvl T) (nsys T) c

/-- The size of a certificate for `T`: the sum of the sizes of its nodes. -/
def csize (T : Term τ) (c : CertOf T) : ℕ := Cert.size (lvl T) (nsys T) c

/-- The fourfold exponential bound `B(n) = 2^2^2^2^(64 (n+1)²)`. -/
def B (n : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (64 * (n + 1) ^ 2)

theorem B_mono : Monotone B := by
  intro m n h
  unfold B
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 2)

/-! ## Bounds on the normal system -/

theorem maxAr_compress_le {T : Term τ} (hT : T.Uses Alg.algOps) :
    Ord.maxAr (compress T) ≤ T.size + 2 := by
  unfold Ord.maxAr
  apply foldr_max_le'
  intro x hx
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
  exact arity_compress_le hT hφ

/-- The number of symbols of the normal system: `P ≤ 4n² + 14n + 2`. -/
theorem card_preds_nsys_le {T : Term τ} (hT : T.Uses Alg.algOps) :
    (nsys T).preds.card ≤ 4 * T.size ^ 2 + 14 * T.size + 2 := by
  have h1 := card_preds_le (uses_compress hT)
  have h2 := maxAr_compress_le hT
  have h3 : (compress T).arity ≤ T.size + 2 := arity_compress_le hT (Ord.mem_subterms_self _)
  rw [size_compress] at h1
  have h4 : bw (compress T) ≤ 4 * (T.size + 3) := by unfold bw; omega
  have h5 : T.size * bw (compress T) ≤ T.size * (4 * (T.size + 3)) := Nat.mul_le_mul_left _ h4
  have e : T.size * (4 * (T.size + 3)) = 4 * T.size ^ 2 + 12 * T.size := by ring
  exact h1.trans (by omega)

/-- The depth of the certificates: `lvl T ≤ n + 2`. -/
theorem lvl_le {T : Term τ} (hT : T.Uses Alg.algOps) : lvl T ≤ T.size + 2 := by
  have h1 := maxAr_normSys_le (compress T)
  have h2 := maxAr_compress_le hT
  unfold lvl nsys
  omega

/-! ## The main theorems -/

/-- **Soundness of certificates** (Lemma `alg:lem:glue` and Subsection `alg:quant:cert`): a term
with a valid certificate is satisfiable. -/
theorem sound (T : Term τ) (c : CertOf T) (h : Valid T c) : Sat T := by
  obtain ⟨hT, hc⟩ := h
  obtain ⟨A, -, hne, M, hM⟩ := sound_sys (lvl T) (normSys_wf (uses_compress hT)) c hc
  exact (sat_compress_iff hT).mp (sat_of_normSys (uses_compress hT) hM)

/-- **Completeness of certificates with the fourfold exponential size bound** (upper bound of
Theorem `alg:thm:exact`; Lemma `alg:quant:pump` and Subsection `alg:quant:cert`): a satisfiable
term `T` of the ordered algebraic fragment has a valid certificate of size at most
`2^2^2^2^(64 (T.size + 1)²)`, where `T.size` is the number of nodes of `T`, arities not counted. -/
theorem complete (T : Term τ) (hT : T.Uses Alg.algOps) (h : Sat T) :
    ∃ c : CertOf T, Valid T c ∧ csize T c ≤ B T.size := by
  obtain ⟨A, hne, M, hM⟩ := normSys_of_sat (uses_compress hT) ((sat_compress_iff hT).mpr h)
  set P := (nsys T).preds.card with hP
  have hit : ∀ j, Fintype.card (Ty (Sys.sec^[j] (nsys T))) ≤ 2 ^ (1 + 4 * P) ∧
      (Sys.sec^[j] (nsys T)).N0.card ≤ 2 ^ (1 + 4 * P) := by
    intro j
    obtain ⟨h1, h2⟩ := iterate_bounds (nsys T) j
    refine ⟨h1, h2.trans ?_⟩
    calc P ≤ 2 ^ P := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (1 + 4 * P) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmax : (nsys T).maxAr ≤ lvl T + 2 := by unfold lvl; omega
  obtain ⟨c, hc, hsize, -⟩ := complete_core (2 ^ (1 + 4 * P)) Nat.one_le_two_pow (lvl T) (nsys T)
    (normSys_wf (uses_compress hT)) hmax hit M hM 0
  refine ⟨c, ⟨hT, hc⟩, ?_⟩
  have hs : max (s0 (2 ^ (1 + 4 * P))) 0 = s0 (2 ^ (1 + 4 * P)) := Nat.max_eq_left (Nat.zero_le _)
  rw [hs] at hsize
  refine (hsize.trans (Sz_tower P (lvl T))).trans ?_
  unfold B
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 := card_preds_nsys_le hT
  have h2 := lvl_le hT
  have e : 64 * (T.size + 1) ^ 2 = 64 * T.size ^ 2 + 128 * T.size + 64 := by ring
  omega

/-- **Satisfiability is witnessed by small certificates** (upper bound of Theorem `alg:thm:exact`):
a term of the ordered algebraic fragment is satisfiable if and only if it has a valid certificate
of size at most `2^2^2^2^(64 (T.size + 1)²)`. -/
theorem sat_iff_cert (T : Term τ) (hT : T.Uses Alg.algOps) :
    Sat T ↔ ∃ c : CertOf T, Valid T c ∧ csize T c ≤ B T.size :=
  ⟨complete T hT, fun ⟨c, hc, _⟩ => sound T c hc⟩

end AlgUpper

end OpenProblems
