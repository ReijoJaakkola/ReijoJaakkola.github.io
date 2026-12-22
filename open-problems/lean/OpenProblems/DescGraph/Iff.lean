import OpenProblems.DescGraph.IffCount

/-!
# 014: the bounds with the biconditional

The theorems of `OpenProblems.DescGraph.Polycomp`, `OpenProblems.DescGraph.Graph` and
`OpenProblems.DescGraph.Circuit` for the syntax `BFml` of `OpenProblems.DescGraph.IffSyntax`, in
which `⊤`, `⊥`, `¬`, `∧`, `∨`, `→` and `↔` are primitive and every atom, constant, connective and
quantifier has size one. Write `ℓ = ⌊log₂ n⌋`.

**Lower bounds.** They come from the count of `BFml`-sentences in
`OpenProblems.DescGraph.IffCount`: the structures with defining `BFml`-sentences of size at most
`L` fall into at most `sentBound τ (3L)` isomorphism classes, so the constants are three times
those for negation normal form.
* *Description complexity beyond graphs*, Theorem `new:polycomp`. For `n ≥ 64` some structure on
  `Fin n` has `n^r ≤ 3 lowConst τ r 1 · ℓ · bdescCard n I` (`polycomp_max_bfml`). The sums of
  `bdescCard` over the structures on `Fin n` and over their isomorphism classes are at least their
  numbers times `n^r / (2 · 3 lowConst τ r 1 · ℓ)` (`polycomp_avg_labeled_bfml`,
  `polycomp_avg_classes_bfml`). If a relation of the maximum arity `r` contains each tuple
  independently with probability `p ∈ (0, 1)`, the expected value is at least
  `n^r / (2 · 3 lowConst τ r m · ℓ)` for `m = ⌈1 / min(p, 1 - p)⌉` and `n ≥ 64 m²`
  (`polycomp_biased_bfml`).
* *Graph description complexity*, the Theorem of Section "A uniform upper bound and the typical
  lower bound". For `n ≥ 1024`, all but a fraction `2^{-⌊n²/8⌋}` of the labeled graphs on `Fin n`,
  and of their isomorphism classes, have `n² ≤ 576 ℓ · bdescGraph n G`
  (`graph_almost_all_labeled_bfml`, `graph_almost_all_unlabeled_bfml`), and the fractions tend to
  one (`tendsto_good_labeled_bfml`, `tendsto_good_unlabeled_bfml`).
* The consequence of `graph:thm:circuit`. If `c · 4^k ≤ d · k · bdescAll (G_k)` for `k ≥ k₁` and
  `c ≥ 1`, then circuits with `2k` inputs and fan-in `D` computing the adjacency functions of the
  graphs `G_k` on `2^k` vertices have `c · 4^k ≤ 4 d · circConst D · k · s_k` for
  `k ≥ max(k₁, 952 d + 10)` (`circuit_lower_family_bfml`); circuits with `2k + 1` inputs that ignore
  the last one satisfy the same with `s_k + 1` (`circuit_lower_family_odd_bfml`).

**Upper bounds.** A sentence of negation normal form becomes a `BFml`-sentence when `¬` is written
in front of its negated atoms, which at most doubles the size (`BFml.ofFml`). Hence
`bdescAll I · (ℓ + 1) ≤ 2 upperConst τ r · n^r` (`polycomp_upper_bfml`, `bdesc_upper`), the bound
is `568 n² / (ℓ + 1)` for graphs (`graph_upper_bfml`), both also for any finite domain
(`polycomp_upper_of_fintype_bfml`, `graph_upper_of_fintype_bfml`), and the circuit bound of
`graph:thm:circuit` holds with an extra factor `2` (`circuit_upper_bfml`,
`bdescAll_le_circuit_log`, `small_upper_bfml`). Moreover every `FFml`-sentence is a `BFml`-sentence
of the same size, so `bdescAll ≤ fdescAll`, `bdescCard ≤ fdescCard` and `bdescGraph ≤ fdescGraph`
(`bdescAll_le_fdescAll` and its analogues in `OpenProblems.DescGraph.IffSyntax`).

So with the biconditional the description complexities are again `Θ_τ(n^r / log n)` in all these
senses; only the constants change.
-/

namespace OpenProblems

open Dissertation FO

namespace DescGraph

variable {τ : Vocab}

/-! ### Upper bounds -/

/-- **`new:polycomp`, upper bound, with the biconditional.** Every structure on `Fin n`, `n ≥ 2`,
has a `BFml`-sentence defining it up to isomorphism among all structures with a non-empty domain,
of size at most `2 upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem polycomp_upper_bfml [Fintype τ.Sym] {r : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r)
    {n : ℕ} (hn : 2 ≤ n) (I : τ.Interp (Fin n)) :
    ∃ φ : BFml τ, φ.DefinesAmongAll I ∧
      φ.size * (Nat.log 2 n + 1) ≤ 2 * upperConst τ r * n ^ r := by
  obtain ⟨φ, hφ, hs⟩ := polycomp_upper hr har hn I
  refine ⟨BFml.ofFml φ, BFml.definesAmongAll_ofFml hφ, ?_⟩
  calc (BFml.ofFml φ).size * (Nat.log 2 n + 1) ≤ 2 * φ.size * (Nat.log 2 n + 1) :=
        Nat.mul_le_mul_right _ (BFml.size_ofFml_le φ)
    _ = 2 * (φ.size * (Nat.log 2 n + 1)) := by ring
    _ ≤ 2 * (upperConst τ r * n ^ r) := Nat.mul_le_mul_left _ hs
    _ = 2 * upperConst τ r * n ^ r := by ring

/-- Pointwise bounds: `bdescCard n I ≤ bdescAll I ≤ 2 upperConst τ r · n^r / (ℓ + 1)`. -/
theorem bdesc_upper [Fintype τ.Sym] {r n : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r)
    (hn : 2 ≤ n) (I : τ.Interp (Fin n)) :
    bdescCard n I ≤ bdescAll I ∧ bdescAll I * (Nat.log 2 n + 1) ≤ 2 * upperConst τ r * n ^ r := by
  obtain ⟨φ, hφ, hs⟩ := polycomp_upper_bfml hr har hn I
  exact ⟨bdescCard_le_bdescAll (by omega) I,
    le_trans (Nat.mul_le_mul_right _ (bdescAll_le hφ)) hs⟩

/-- **`new:polycomp`, upper bound, with the biconditional, for any finite domain.** Every
structure on a finite type `A` with `n ≥ 2` elements has a `BFml`-sentence defining it up to
isomorphism among all structures with a non-empty domain, of size at most
`2 upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem polycomp_upper_of_fintype_bfml [Fintype τ.Sym] {r : ℕ} (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) {A : Type} [Fintype A] (hA : 2 ≤ Fintype.card A)
    (I : τ.Interp A) :
    ∃ φ : BFml τ, φ.DefinesAmongAll I ∧
      φ.size * (Nat.log 2 (Fintype.card A) + 1) ≤ 2 * upperConst τ r * Fintype.card A ^ r := by
  obtain ⟨φ, hφ, hs⟩ := polycomp_upper_of_fintype hr har hA I
  refine ⟨BFml.ofFml φ, BFml.definesAmongAll_ofFml hφ, ?_⟩
  calc (BFml.ofFml φ).size * (Nat.log 2 (Fintype.card A) + 1)
      ≤ 2 * φ.size * (Nat.log 2 (Fintype.card A) + 1) :=
        Nat.mul_le_mul_right _ (BFml.size_ofFml_le φ)
    _ = 2 * (φ.size * (Nat.log 2 (Fintype.card A) + 1)) := by ring
    _ ≤ 2 * (upperConst τ r * Fintype.card A ^ r) := Nat.mul_le_mul_left _ hs
    _ = 2 * upperConst τ r * Fintype.card A ^ r := by ring

section Lower

variable [Fintype τ.Sym] [DecidableEq τ.Sym]

/-! ### Counting structures -/

/-- The structures on `Fin n` with `bdescCard n I ≤ L`. -/
noncomputable def blowSet (n L : ℕ) : Finset (τ.Interp (Fin n)) :=
  Finset.univ.filter fun I => bdescCard n I ≤ L

open Classical in
/-- The structures with `bdescCard n I ≤ L` fall into at most `sentBound τ (3L)` isomorphism
classes. -/
theorem card_image_blowSet_le {n L : ℕ} (hn : 0 < n) :
    ((blowSet (τ := τ) n L).image (Quotient.mk (isoSetoid (Fin n)))).card ≤
      sentBound τ (3 * L) := by
  refine le_trans ?_ (sentBound_pow_three_le L)
  refine BFml.card_classes_le (fun _ => True) _ (fun _ _ => trivial) fun I hI => ?_
  obtain ⟨φ, hφ, hs⟩ := exists_bdescCard (exists_bdefinesAmongCard hn I)
  have hI' : bdescCard n I ≤ L := (Finset.mem_filter.1 hI).2
  exact ⟨φ, hφ.1, hs ▸ hI', fun J _ => hφ.2 J⟩

theorem card_blowSet_le {n L : ℕ} (hn : 0 < n) :
    (blowSet (τ := τ) n L).card ≤ n.factorial * sentBound τ (3 * L) := by
  classical
  exact (card_le_factorial_mul _).trans (Nat.mul_le_mul_left _ (card_image_blowSet_le hn))

/-- The counting inequality: `|blowSet n L| · 2^⌊n^r/(2m)⌋ ≤ 2^⌊n^r/m⌋` when
`3 lowConst τ r m · L · ⌊log₂ n⌋ ≤ n^r`. -/
theorem card_blowSet_mul_le {r m n L : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r) (hm : 1 ≤ m)
    (hn : 64 * m ^ 2 ≤ n) (hL : lowConst τ r m * (3 * L) * Nat.log 2 n ≤ n ^ r) :
    (blowSet (τ := τ) n L).card * 2 ^ (n ^ r / (2 * m)) ≤ 2 ^ (n ^ r / m) := by
  have hn0 : 0 < n := by nlinarith
  calc (blowSet (τ := τ) n L).card * 2 ^ (n ^ r / (2 * m))
      ≤ n.factorial * sentBound τ (3 * L) * 2 ^ (n ^ r / (2 * m)) :=
        Nat.mul_le_mul_right _ (card_blowSet_le hn0)
    _ = sentBound τ (3 * L) * n.factorial * 2 ^ (n ^ r / (2 * m)) := by ring
    _ ≤ 2 ^ (n ^ r / m) := sentBound_mul_le hr har hm hn hL

/-- **Almost all labeled structures.** If `3 lowConst τ r 1 · L · ⌊log₂ n⌋ ≤ n^r` and `n ≥ 64`,
at most a fraction `2^{-⌊n^r/2⌋}` of the structures on `Fin n` have `bdescCard n I ≤ L`. -/
theorem card_blowSet_mul_le_card {r n L : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n)
    (hL : lowConst τ r 1 * (3 * L) * Nat.log 2 n ≤ n ^ r) :
    (blowSet (τ := τ) n L).card * 2 ^ (n ^ r / 2) ≤ Fintype.card (τ.Interp (Fin n)) := by
  have h := card_blowSet_mul_le (m := 1) hr har le_rfl (by simpa using hn) hL
  simp only [mul_one, Nat.div_one] at h
  refine h.trans ?_
  rw [← hR₀]
  exact pow_le_card_interp n R₀

omit [DecidableEq τ.Sym] in
/-- The choice `L = ⌊n^r / (3 lowConst τ r m · ℓ)⌋`. -/
theorem bchoice_L {r m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    lowConst τ r m * (3 * (n ^ r / (3 * lowConst τ r m * Nat.log 2 n))) * Nat.log 2 n ≤ n ^ r ∧
      n ^ r ≤ 3 * lowConst τ r m * Nat.log 2 n *
        (n ^ r / (3 * lowConst τ r m * Nat.log 2 n) + 1) := by
  have hc : 0 < 3 * lowConst τ r m * Nat.log 2 n :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (lowConst_pos hm)) (log_pos_of_two_le hn)
  refine ⟨?_, le_mul_div_succ _ hc⟩
  calc lowConst τ r m * (3 * (n ^ r / (3 * lowConst τ r m * Nat.log 2 n))) * Nat.log 2 n
      = 3 * lowConst τ r m * Nat.log 2 n * (n ^ r / (3 * lowConst τ r m * Nat.log 2 n)) := by
        ring
    _ ≤ n ^ r := Nat.mul_div_le _ _

/-! ### Maximum and averages -/

/-- **`new:polycomp`, maximum, with the biconditional.** For `n ≥ 64` some structure on `Fin n`
has `bdescCard n I ≥ n^r / (3 lowConst τ r 1 · ⌊log₂ n⌋)`, and every structure has
`bdescCard n I ≤ bdescAll I ≤ 2 upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem polycomp_max_bfml {r n : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) :
    (∃ I : τ.Interp (Fin n), n ^ r ≤ 3 * lowConst τ r 1 * Nat.log 2 n * bdescCard n I) ∧
      ∀ I : τ.Interp (Fin n), bdescCard n I ≤ bdescAll I ∧
        bdescAll I * (Nat.log 2 n + 1) ≤ 2 * upperConst τ r * n ^ r := by
  refine ⟨?_, bdesc_upper hr har (by omega)⟩
  set L := n ^ r / (3 * lowConst τ r 1 * Nat.log 2 n)
  obtain ⟨hL, hL'⟩ := bchoice_L (τ := τ) (r := r) le_rfl (show 2 ≤ n by omega)
  have h1 := card_blowSet_mul_le_card R₀ hR₀ hr har hn hL
  have h2 : 2 ≤ 2 ^ (n ^ r / 2) := by
    have := one_le_div_two_mul (m := 1) hr le_rfl (by simpa using hn)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n ^ r / 2) := Nat.pow_le_pow_right (by norm_num) (by simpa using this)
  have hT : 0 < Fintype.card (τ.Interp (Fin n)) := Fintype.card_pos
  have hlt : (blowSet (τ := τ) n L).card < Fintype.card (τ.Interp (Fin n)) := by nlinarith
  obtain ⟨I, -, hI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨I, hL'.trans (Nat.mul_le_mul_left _ ?_)⟩
  have : ¬ bdescCard n I ≤ L := fun h => hI (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  omega

/-- **`new:polycomp`, uniform labeled structures, with the biconditional.** For `n ≥ 64`,
`∑_I bdescCard n I ≥ |structures| · n^r / (2 · 3 lowConst τ r 1 · ⌊log₂ n⌋)` and
`∑_I bdescAll I ≤ |structures| · 2 upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`, the sums over all
structures on `Fin n`. -/
theorem polycomp_avg_labeled_bfml {r n : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) :
    Fintype.card (τ.Interp (Fin n)) * n ^ r ≤
        2 * (3 * lowConst τ r 1 * Nat.log 2 n) * ∑ I : τ.Interp (Fin n), bdescCard n I ∧
      (∑ I : τ.Interp (Fin n), bdescAll I) * (Nat.log 2 n + 1) ≤
        Fintype.card (τ.Interp (Fin n)) * (2 * upperConst τ r * n ^ r) := by
  constructor
  · set L := n ^ r / (3 * lowConst τ r 1 * Nat.log 2 n)
    obtain ⟨hL, hL'⟩ := bchoice_L (τ := τ) (r := r) le_rfl (show 2 ≤ n by omega)
    have h1 := card_blowSet_mul_le_card R₀ hR₀ hr har hn hL
    have h2 : 2 ≤ 2 ^ (n ^ r / 2) := by
      have := one_le_div_two_mul (m := 1) hr le_rfl (by simpa using hn)
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n ^ r / 2) := Nat.pow_le_pow_right (by norm_num) (by simpa using this)
    have h3 : 2 * (Finset.univ.filter fun I : τ.Interp (Fin n) => bdescCard n I ≤ L).card ≤
        Fintype.card (τ.Interp (Fin n)) := by
      have : 2 * (blowSet (τ := τ) n L).card ≤ (blowSet (τ := τ) n L).card * 2 ^ (n ^ r / 2) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ h2
      exact this.trans h1
    have h4 := card_mul_le_two_mul_sum (fun I : τ.Interp (Fin n) => bdescCard n I) L h3
    calc Fintype.card (τ.Interp (Fin n)) * n ^ r
        ≤ Fintype.card (τ.Interp (Fin n)) * (3 * lowConst τ r 1 * Nat.log 2 n * (L + 1)) :=
          Nat.mul_le_mul_left _ hL'
      _ = 3 * lowConst τ r 1 * Nat.log 2 n * (Fintype.card (τ.Interp (Fin n)) * (L + 1)) := by
          ring
      _ ≤ 3 * lowConst τ r 1 * Nat.log 2 n * (2 * ∑ I : τ.Interp (Fin n), bdescCard n I) :=
          Nat.mul_le_mul_left _ h4
      _ = 2 * (3 * lowConst τ r 1 * Nat.log 2 n) * ∑ I : τ.Interp (Fin n), bdescCard n I := by
          ring
  · rw [Finset.sum_mul]
    calc ∑ I : τ.Interp (Fin n), bdescAll I * (Nat.log 2 n + 1)
        ≤ ∑ _I : τ.Interp (Fin n), 2 * upperConst τ r * n ^ r :=
          Finset.sum_le_sum fun I _ => (bdesc_upper hr har (by omega) I).2
      _ = Fintype.card (τ.Interp (Fin n)) * (2 * upperConst τ r * n ^ r) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- `bdescCard` of an isomorphism class. -/
noncomputable def bclassDescCard {n : ℕ} : IsoClass τ n → ℕ :=
  Quotient.lift (fun I => bdescCard n I) fun _ _ ⟨e⟩ => bdescCard_congr e

/-- `bdescAll` of an isomorphism class. -/
noncomputable def bclassDescAll {n : ℕ} : IsoClass τ n → ℕ :=
  Quotient.lift (fun I => bdescAll I) fun _ _ ⟨e⟩ => bdescAll_congr e

/-- **Almost all isomorphism classes.** If `3 lowConst τ r 1 · L · ⌊log₂ n⌋ ≤ n^r` and `n ≥ 64`,
at most a fraction `2^{-⌊n^r/2⌋}` of the isomorphism classes of structures on `Fin n` have
`bdescCard` at most `L`. -/
theorem card_blowClasses_mul_le {r n L : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n)
    (hL : lowConst τ r 1 * (3 * L) * Nat.log 2 n ≤ n ^ r) :
    (Finset.univ.filter fun C : IsoClass τ n => bclassDescCard C ≤ L).card * 2 ^ (n ^ r / 2) ≤
      Fintype.card (IsoClass τ n) := by
  classical
  have hn0 : 0 < n := by omega
  have hsub : (Finset.univ.filter fun C : IsoClass τ n => bclassDescCard C ≤ L) ⊆
      (blowSet (τ := τ) n L).image (Quotient.mk (isoSetoid (Fin n))) := by
    intro C hC
    induction C using Quotient.inductionOn with
    | h I =>
      have hI : bdescCard n I ≤ L := (Finset.mem_filter.1 hC).2
      exact Finset.mem_image.2 ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩, rfl⟩
  have hB : (Finset.univ.filter fun C : IsoClass τ n => bclassDescCard C ≤ L).card ≤
      sentBound τ (3 * L) :=
    (Finset.card_le_card hsub).trans (card_image_blowSet_le hn0)
  have hA := sentBound_mul_le (m := 1) hr har le_rfl (by simpa using hn) hL
  simp only [mul_one, Nat.div_one] at hA
  have hP : 2 ^ (n ^ r) ≤ Fintype.card (τ.Interp (Fin n)) := by
    rw [← hR₀]
    exact pow_le_card_interp n R₀
  have hT := card_le_factorial_mul_card_isoClass (τ := τ) n
  have hf : 0 < n.factorial := Nat.factorial_pos n
  have key : n.factorial * ((Finset.univ.filter fun C : IsoClass τ n =>
      bclassDescCard C ≤ L).card * 2 ^ (n ^ r / 2)) ≤
      n.factorial * Fintype.card (IsoClass τ n) := by
    calc n.factorial * ((Finset.univ.filter fun C : IsoClass τ n =>
          bclassDescCard C ≤ L).card * 2 ^ (n ^ r / 2))
        ≤ n.factorial * (sentBound τ (3 * L) * 2 ^ (n ^ r / 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
      _ = sentBound τ (3 * L) * n.factorial * 2 ^ (n ^ r / 2) := by ring
      _ ≤ 2 ^ (n ^ r) := hA
      _ ≤ Fintype.card (τ.Interp (Fin n)) := hP
      _ ≤ n.factorial * Fintype.card (IsoClass τ n) := hT
  exact Nat.le_of_mul_le_mul_left key hf

/-- **`new:polycomp`, uniform isomorphism classes, with the biconditional.** For `n ≥ 64`, the sum
of `bdescCard` over the isomorphism classes of structures on `Fin n` is at least
`|classes| · n^r / (2 · 3 lowConst τ r 1 · ⌊log₂ n⌋)`, and the sum of `bdescAll` is at most
`|classes| · 2 upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem polycomp_avg_classes_bfml {r n : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) :
    Fintype.card (IsoClass τ n) * n ^ r ≤
        2 * (3 * lowConst τ r 1 * Nat.log 2 n) * ∑ C : IsoClass τ n, bclassDescCard C ∧
      (∑ C : IsoClass τ n, bclassDescAll C) * (Nat.log 2 n + 1) ≤
        Fintype.card (IsoClass τ n) * (2 * upperConst τ r * n ^ r) := by
  constructor
  · set L := n ^ r / (3 * lowConst τ r 1 * Nat.log 2 n)
    obtain ⟨hL, hL'⟩ := bchoice_L (τ := τ) (r := r) le_rfl (show 2 ≤ n by omega)
    have h1 := card_blowClasses_mul_le R₀ hR₀ hr har hn hL
    have h2 : 2 ≤ 2 ^ (n ^ r / 2) := by
      have := one_le_div_two_mul (m := 1) hr le_rfl (by simpa using hn)
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n ^ r / 2) := Nat.pow_le_pow_right (by norm_num) (by simpa using this)
    have h3 : 2 * (Finset.univ.filter fun C : IsoClass τ n => bclassDescCard C ≤ L).card ≤
        Fintype.card (IsoClass τ n) := by
      refine le_trans ?_ h1
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ h2
    have h4 := card_mul_le_two_mul_sum (fun C : IsoClass τ n => bclassDescCard C) L h3
    calc Fintype.card (IsoClass τ n) * n ^ r
        ≤ Fintype.card (IsoClass τ n) * (3 * lowConst τ r 1 * Nat.log 2 n * (L + 1)) :=
          Nat.mul_le_mul_left _ hL'
      _ = 3 * lowConst τ r 1 * Nat.log 2 n * (Fintype.card (IsoClass τ n) * (L + 1)) := by ring
      _ ≤ 3 * lowConst τ r 1 * Nat.log 2 n * (2 * ∑ C : IsoClass τ n, bclassDescCard C) :=
          Nat.mul_le_mul_left _ h4
      _ = 2 * (3 * lowConst τ r 1 * Nat.log 2 n) * ∑ C : IsoClass τ n, bclassDescCard C := by
          ring
  · rw [Finset.sum_mul]
    calc ∑ C : IsoClass τ n, bclassDescAll C * (Nat.log 2 n + 1)
        ≤ ∑ _C : IsoClass τ n, 2 * upperConst τ r * n ^ r := by
          refine Finset.sum_le_sum fun C _ => ?_
          induction C using Quotient.inductionOn with
          | h I => exact (bdesc_upper hr har (by omega) I).2
      _ = Fintype.card (IsoClass τ n) * (2 * upperConst τ r * n ^ r) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ### A biased relation -/

/-- The probability that `bdescCard n I ≤ L` is at most `sentBound τ (3L) · n! · q^(n^r)`. -/
theorem IsBiasedLaw.sum_blowSet_le {n L : ℕ} {μ : τ.Interp (Fin n) → ℝ} {R₀ : τ.Sym} {p q : ℝ}
    (h : IsBiasedLaw μ R₀ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpq : p ≤ q) (hpq' : 1 - p ≤ q)
    (hn : 0 < n) :
    ∑ I ∈ blowSet n L, μ I ≤ sentBound τ (3 * L) * n.factorial * q ^ (n ^ τ.arity R₀) := by
  classical
  have hq0 : 0 ≤ q := le_trans hp0 hpq
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (isoSetoid (Fin n)))
    (t := (blowSet n L).image (Quotient.mk (isoSetoid (Fin n))))
    (fun I hI => Finset.mem_image_of_mem _ hI)]
  have hcl := card_image_blowSet_le (τ := τ) (L := L) hn
  calc ∑ κ ∈ (blowSet n L).image (Quotient.mk (isoSetoid (Fin n))),
        ∑ I ∈ (blowSet n L).filter (fun I => Quotient.mk (isoSetoid (Fin n)) I = κ), μ I
      ≤ ∑ _κ ∈ (blowSet (τ := τ) n L).image (Quotient.mk (isoSetoid (Fin n))),
          (n.factorial * q ^ (n ^ τ.arity R₀) : ℝ) := by
        refine Finset.sum_le_sum fun κ hκ => ?_
        obtain ⟨I₀, -, rfl⟩ := Finset.mem_image.1 hκ
        exact h.sum_iso_le hp0 hp1 hpq hpq' I₀ _
          fun I hI => Quotient.exact (Finset.mem_filter.1 hI).2
    _ = ((blowSet (τ := τ) n L).image (Quotient.mk (isoSetoid (Fin n)))).card *
          (n.factorial * q ^ (n ^ τ.arity R₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (sentBound τ (3 * L) : ℝ) * (n.factorial * q ^ (n ^ τ.arity R₀)) := by
        have hcl' : (((blowSet (τ := τ) n L).image (Quotient.mk (isoSetoid (Fin n)))).card : ℝ) ≤
            sentBound τ (3 * L) := by exact_mod_cast hcl
        exact mul_le_mul_of_nonneg_right hcl' (by positivity)
    _ = sentBound τ (3 * L) * n.factorial * q ^ (n ^ τ.arity R₀) := by ring

/-- **Tail bound for a biased relation.** Let `R₀` have the maximum arity `r`, let `p ∈ [0, 1]`
with `p^m ≤ 1/2` and `(1 - p)^m ≤ 1/2`, `m ≥ 1`, and `n ≥ 64 m²`. If
`3 lowConst τ r m · L · ⌊log₂ n⌋ ≤ n^r`, the probability that `bdescCard n I ≤ L` is at most
`2^{-⌊n^r/(2m)⌋}`. -/
theorem IsBiasedLaw.sum_blowSet_le_half_pow {r m n L : ℕ} {μ : τ.Interp (Fin n) → ℝ}
    {R₀ : τ.Sym} {p : ℝ} (h : IsBiasedLaw μ R₀ p) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hm : 1 ≤ m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpm : p ^ m ≤ 1 / 2)
    (hqm : (1 - p) ^ m ≤ 1 / 2) (hn : 64 * m ^ 2 ≤ n)
    (hL : lowConst τ r m * (3 * L) * Nat.log 2 n ≤ n ^ r) :
    ∑ I ∈ blowSet n L, μ I ≤ (1 / 2) ^ (n ^ r / (2 * m)) := by
  have hn0 : 0 < n := by nlinarith
  set q := max p (1 - p) with hq
  have hq0 : 0 ≤ q := le_trans hp0 (le_max_left _ _)
  have hq1 : q ≤ 1 := max_le hp1 (by linarith)
  have hqm' : q ^ m ≤ 1 / 2 := by
    rcases le_total p (1 - p) with h' | h'
    · rw [hq, max_eq_right h']
      exact hqm
    · rw [hq, max_eq_left h']
      exact hpm
  have h1 := h.sum_blowSet_le (L := L) hp0 hp1 (le_max_left p (1 - p)) (le_max_right p (1 - p))
    hn0
  rw [hR₀] at h1
  have h2 : q ^ (n ^ r) ≤ (1 / 2) ^ (n ^ r / m) := by
    calc q ^ (n ^ r) ≤ q ^ (m * (n ^ r / m)) :=
          pow_le_pow_of_le_one hq0 hq1 (Nat.mul_div_le _ _)
      _ = (q ^ m) ^ (n ^ r / m) := by rw [pow_mul]
      _ ≤ (1 / 2) ^ (n ^ r / m) := pow_le_pow_left₀ (pow_nonneg hq0 m) hqm' _
  have h3 := sentBound_mul_le hr har hm hn hL
  have h3' : ((sentBound τ (3 * L) * n.factorial : ℕ) : ℝ) * 2 ^ (n ^ r / (2 * m)) ≤
      2 ^ (n ^ r / m) := by
    exact_mod_cast h3
  have h4 : ((sentBound τ (3 * L) * n.factorial : ℕ) : ℝ) * (1 / 2) ^ (n ^ r / m) ≤
      (1 / 2) ^ (n ^ r / (2 * m)) := by
    rw [one_div_pow, one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc ∑ I ∈ blowSet n L, μ I ≤ sentBound τ (3 * L) * n.factorial * q ^ (n ^ r) := h1
    _ ≤ sentBound τ (3 * L) * n.factorial * (1 / 2) ^ (n ^ r / m) := by
        gcongr
    _ = ((sentBound τ (3 * L) * n.factorial : ℕ) : ℝ) * (1 / 2) ^ (n ^ r / m) := by
        push_cast; ring
    _ ≤ (1 / 2) ^ (n ^ r / (2 * m)) := h4

/-- **Expected value for a biased relation, lower bound.** Under the hypotheses of
`IsBiasedLaw.sum_blowSet_le_half_pow`,
`n^r ≤ 2 · 3 lowConst τ r m · ⌊log₂ n⌋ · ∑_I μ(I) bdescCard n I`. -/
theorem IsBiasedLaw.bexpect_lower {r m n : ℕ} {μ : τ.Interp (Fin n) → ℝ} {R₀ : τ.Sym} {p : ℝ}
    (h : IsBiasedLaw μ R₀ p) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r)
    (hm : 1 ≤ m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpm : p ^ m ≤ 1 / 2) (hqm : (1 - p) ^ m ≤ 1 / 2)
    (hn : 64 * m ^ 2 ≤ n) :
    (n : ℝ) ^ r ≤ 2 * (3 * (lowConst τ r m : ℝ)) * (Nat.log 2 n : ℝ) *
      ∑ I, μ I * (bdescCard n I : ℝ) := by
  classical
  have hn2 : 2 ≤ n := by nlinarith
  set L := n ^ r / (3 * lowConst τ r m * Nat.log 2 n)
  obtain ⟨hL, hL'⟩ := bchoice_L (τ := τ) (r := r) hm hn2
  have hP := h.sum_blowSet_le_half_pow hR₀ hr har hm hp0 hp1 hpm hqm hn hL
  have hX : (1 / 2 : ℝ) ^ (n ^ r / (2 * m)) ≤ 1 / 2 := by
    have := one_le_div_two_mul hr hm hn
    calc (1 / 2 : ℝ) ^ (n ^ r / (2 * m)) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) this
      _ = 1 / 2 := by norm_num
  have hsum := h.sum_eq_one
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun I : τ.Interp (Fin n) => bdescCard n I ≤ L) μ
  have hsplit2 := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun I : τ.Interp (Fin n) => bdescCard n I ≤ L) (fun I => μ I * (bdescCard n I : ℝ))
  have hlow : ∑ I ∈ Finset.univ.filter (fun I : τ.Interp (Fin n) => bdescCard n I ≤ L), μ I ≤
      1 / 2 := le_trans hP hX
  have hhigh : (L + 1 : ℝ) *
      ∑ I ∈ Finset.univ.filter (fun I : τ.Interp (Fin n) => ¬ bdescCard n I ≤ L), μ I ≤
      ∑ I ∈ Finset.univ.filter (fun I : τ.Interp (Fin n) => ¬ bdescCard n I ≤ L),
        μ I * (bdescCard n I : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI => ?_
    have h1 : ¬ bdescCard n I ≤ L := (Finset.mem_filter.1 hI).2
    have h2 : (L + 1 : ℝ) ≤ bdescCard n I := by
      have : L + 1 ≤ bdescCard n I := by omega
      exact_mod_cast this
    nlinarith [h.1 I]
  have hlowd : 0 ≤ ∑ I ∈ Finset.univ.filter (fun I : τ.Interp (Fin n) => bdescCard n I ≤ L),
      μ I * (bdescCard n I : ℝ) :=
    Finset.sum_nonneg fun I _ => mul_nonneg (h.1 I) (Nat.cast_nonneg _)
  have hE : (L + 1 : ℝ) ≤ 2 * ∑ I, μ I * (bdescCard n I : ℝ) := by
    have hL0 : (0 : ℝ) ≤ L + 1 := by positivity
    nlinarith
  have hL'' : (n : ℝ) ^ r ≤ 3 * (lowConst τ r m : ℝ) * (Nat.log 2 n : ℝ) * (L + 1 : ℝ) := by
    exact_mod_cast hL'
  have hc : (0 : ℝ) ≤ 3 * (lowConst τ r m : ℝ) * (Nat.log 2 n : ℝ) := by positivity
  calc (n : ℝ) ^ r ≤ 3 * (lowConst τ r m : ℝ) * (Nat.log 2 n : ℝ) * (L + 1 : ℝ) := hL''
    _ ≤ 3 * (lowConst τ r m : ℝ) * (Nat.log 2 n : ℝ) * (2 * ∑ I, μ I * (bdescCard n I : ℝ)) :=
        mul_le_mul_of_nonneg_left hE hc
    _ = 2 * (3 * (lowConst τ r m : ℝ)) * (Nat.log 2 n : ℝ) * ∑ I, μ I * (bdescCard n I : ℝ) := by
        ring

/-- **`new:polycomp`, biased relation, with the biconditional.** Let `R₀` be a symbol of the
maximum arity `r ≥ 2` and `0 < p < 1`, and put `m = ⌈1 / min(p, 1 - p)⌉`. For every probability
distribution `μ` on the structures on `Fin n` under which `R₀` contains each tuple independently
with probability `p`, and every `n ≥ 64 m²`,
`n^r / (2 · 3 lowConst τ r m · ⌊log₂ n⌋) ≤ E[bdescCard n I] ≤ E[bdescAll I] ≤
2 upperConst τ r · n^r / (⌊log₂ n⌋ + 1)`. -/
theorem polycomp_biased_bfml {r n : ℕ} {p : ℝ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hp0 : 0 < p) (hp1 : p < 1) {μ : τ.Interp (Fin n) → ℝ}
    (hμ : IsBiasedLaw μ R₀ p) (hn : 64 * biasM p ^ 2 ≤ n) :
    (n : ℝ) ^ r ≤ 2 * (3 * (lowConst τ r (biasM p) : ℝ)) * (Nat.log 2 n : ℝ) *
        ∑ I, μ I * (bdescCard n I : ℝ) ∧
      (∑ I, μ I * (bdescCard n I : ℝ)) ≤ ∑ I, μ I * (bdescAll I : ℝ) ∧
      (∑ I, μ I * (bdescAll I : ℝ)) * ((Nat.log 2 n : ℝ) + 1) ≤
        2 * (upperConst τ r : ℝ) * (n : ℝ) ^ r := by
  obtain ⟨hm, hpm, hqm⟩ := biasM_spec hp0 hp1
  have hn2 : 2 ≤ n := by nlinarith
  refine ⟨hμ.bexpect_lower hR₀ hr har hm hp0.le hp1.le hpm hqm hn, ?_, ?_⟩
  · refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 I)
    exact_mod_cast bdescCard_le_bdescAll (by omega) I
  · rw [Finset.sum_mul]
    calc ∑ I, μ I * (bdescAll I : ℝ) * ((Nat.log 2 n : ℝ) + 1)
        ≤ ∑ I, μ I * (2 * (upperConst τ r : ℝ) * (n : ℝ) ^ r) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have h := (bdesc_upper hr har hn2 I).2
          have h' : (bdescAll I : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤
              2 * (upperConst τ r : ℝ) * (n : ℝ) ^ r := by exact_mod_cast h
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h' (hμ.1 I)
      _ = 2 * (upperConst τ r : ℝ) * (n : ℝ) ^ r := by
          rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

end Lower

/-! ### Graphs -/

/-- **Graph theorem, upper bound, with the biconditional.** Every simple graph on `Fin n`,
`n ≥ 2`, has a `BFml`-sentence defining it up to isomorphism among all structures with a non-empty
domain, of size at most `568 n² / (⌊log₂ n⌋ + 1)`. -/
theorem graph_upper_bfml {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ φ : BFml graphVoc, φ.DefinesAmongAll (gInterp G) ∧
      φ.size * (Nat.log 2 n + 1) ≤ 568 * n ^ 2 := by
  have h := polycomp_upper_bfml (τ := graphVoc) (r := 2) le_rfl (fun _ => le_rfl) hn (gInterp G)
  rwa [upperConst_graphVoc] at h

/-- The upper bound with the biconditional for a simple graph on any finite vertex type. -/
theorem graph_upper_of_fintype_bfml {V : Type} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) :
    ∃ φ : BFml graphVoc, φ.DefinesAmongAll (gInterp G) ∧
      φ.size * (Nat.log 2 (Fintype.card V) + 1) ≤ 568 * Fintype.card V ^ 2 := by
  have h := polycomp_upper_of_fintype_bfml (τ := graphVoc) (r := 2) le_rfl (fun _ => le_rfl) hV
    (gInterp G)
  rwa [upperConst_graphVoc] at h

/-- The simple graphs on `Fin n` with `bdescGraph n G ≤ L`. -/
noncomputable def blowGraphs (n L : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun G => bdescGraph n G ≤ L

theorem BFml.DefinesAmongGraphs.definesIn {φ : BFml graphVoc} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : φ.DefinesAmongGraphs n G) : BFml.DefinesIn IsGraph φ (gInterp G) := by
  rintro J ⟨H, rfl⟩
  exact (h.2 H).trans (nonempty_iso_gInterp_iff H G).symm

open Classical in
/-- The graphs with `bdescGraph n G ≤ L` fall into at most `sentBound graphVoc (3L)` isomorphism
classes of structures. -/
theorem card_classes_blowGraphs_le {n L : ℕ} (hn : 0 < n) :
    (((blowGraphs n L).image gInterp).image (Quotient.mk (isoSetoid (Fin n)))).card ≤
      sentBound graphVoc (3 * L) := by
  classical
  refine le_trans ?_ (sentBound_pow_three_le L)
  refine BFml.card_classes_le IsGraph _ ?_ ?_
  · intro J hJ
    obtain ⟨G, -, rfl⟩ := Finset.mem_image.1 hJ
    exact ⟨G, rfl⟩
  · intro J hJ
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨φ, hφ, hs⟩ := exists_bdescGraph (exists_bdefinesAmongGraphs hn G)
    have hG' : bdescGraph n G ≤ L := (Finset.mem_filter.1 hG).2
    exact ⟨φ, hφ.1, hs ▸ hG', hφ.definesIn⟩

theorem card_blowGraphs_le {n L : ℕ} (hn : 0 < n) :
    (blowGraphs n L).card ≤ n.factorial * sentBound graphVoc (3 * L) := by
  classical
  calc (blowGraphs n L).card = ((blowGraphs n L).image gInterp).card :=
        (Finset.card_image_of_injective _ gInterp_injective).symm
    _ ≤ n.factorial *
          (((blowGraphs n L).image gInterp).image (Quotient.mk (isoSetoid (Fin n)))).card :=
        card_le_factorial_mul _
    _ ≤ n.factorial * sentBound graphVoc (3 * L) :=
        Nat.mul_le_mul_left _ (card_classes_blowGraphs_le hn)

/-- **Few labeled graphs have short descriptions.** -/
theorem card_blowGraphs_mul_le {n L : ℕ} (hn : 1024 ≤ n) (hL : 576 * L * Nat.log 2 n ≤ n ^ 2) :
    (blowGraphs n L).card * 2 ^ (n ^ 2 / 8) ≤ Fintype.card (SimpleGraph (Fin n)) := by
  have hL' : 192 * (3 * L) * Nat.log 2 n ≤ n ^ 2 := by
    calc 192 * (3 * L) * Nat.log 2 n = 576 * L * Nat.log 2 n := by ring
      _ ≤ n ^ 2 := hL
  calc (blowGraphs n L).card * 2 ^ (n ^ 2 / 8)
      ≤ n.factorial * sentBound graphVoc (3 * L) * 2 ^ (n ^ 2 / 8) :=
        Nat.mul_le_mul_right _ (card_blowGraphs_le (by omega))
    _ = sentBound graphVoc (3 * L) * n.factorial * 2 ^ (n ^ 2 / 8) := by ring
    _ ≤ Fintype.card (SimpleGraph (Fin n)) := sentBound_mul_le_card_graphs hn hL'

/-- If `N ≤ c · d` fails and `c > 0`, then `d ≤ ⌊N / c⌋`. -/
theorem le_div_of_not_le_mul {N c d : ℕ} (hc : 0 < c) (h : ¬ N ≤ c * d) : d ≤ N / c := by
  rw [Nat.le_div_iff_mul_le hc, Nat.mul_comm]
  exact (not_le.1 h).le

theorem bchoice_L_graph {n : ℕ} :
    576 * (n ^ 2 / (576 * Nat.log 2 n)) * Nat.log 2 n ≤ n ^ 2 := by
  calc 576 * (n ^ 2 / (576 * Nat.log 2 n)) * Nat.log 2 n
      = 576 * Nat.log 2 n * (n ^ 2 / (576 * Nat.log 2 n)) := by ring
    _ ≤ n ^ 2 := Nat.mul_div_le _ _

/-- **Graph theorem, almost all labeled graphs, with the biconditional.** For `n ≥ 1024`, at most
a fraction `2^{-⌊n²/8⌋}` of the simple graphs on `Fin n` fail `n² ≤ 576 ⌊log₂ n⌋ · bdescGraph n G`,
while every simple graph satisfies
`bdescGraph n G ≤ bdescCard n G ≤ bdescAll G ≤ 568 n² / (⌊log₂ n⌋ + 1)`. -/
theorem graph_almost_all_labeled_bfml {n : ℕ} (hn : 1024 ≤ n) :
    (Finset.univ.filter fun G : SimpleGraph (Fin n) =>
        ¬ n ^ 2 ≤ 576 * Nat.log 2 n * bdescGraph n G).card * 2 ^ (n ^ 2 / 8) ≤
        Fintype.card (SimpleGraph (Fin n)) ∧
      ∀ G : SimpleGraph (Fin n), bdescGraph n G ≤ bdescCard n (gInterp G) ∧
        bdescCard n (gInterp G) ≤ bdescAll (gInterp G) ∧
        bdescAll (gInterp G) * (Nat.log 2 n + 1) ≤ 568 * n ^ 2 := by
  have hn0 : 0 < n := by omega
  have hc : 0 < 576 * Nat.log 2 n := Nat.mul_pos (by norm_num) (log_pos_of_two_le (by omega))
  refine ⟨?_, fun G => ?_⟩
  · refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
      (card_blowGraphs_mul_le (L := n ^ 2 / (576 * Nat.log 2 n)) hn bchoice_L_graph)
    intro G hG
    have hG' := (Finset.mem_filter.1 hG).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_div_of_not_le_mul hc hG'⟩
  · have h := bdesc_upper (τ := graphVoc) (r := 2) le_rfl (fun _ => le_rfl) (by omega) (gInterp G)
    rw [upperConst_graphVoc] at h
    exact ⟨bdescGraph_le_bdescCard hn0 G, h.1, h.2⟩

/-- `bdescGraph` of an isomorphism class of graphs. -/
noncomputable def bclassDescGraph {n : ℕ} : GraphClass n → ℕ :=
  Quotient.lift (bdescGraph n) fun _ _ ⟨e⟩ => bdescGraph_congr e

/-- **Few unlabeled graphs have short descriptions.** -/
theorem card_blowGraphClasses_mul_le {n L : ℕ} (hn : 1024 ≤ n)
    (hL : 576 * L * Nat.log 2 n ≤ n ^ 2) :
    (Finset.univ.filter fun C : GraphClass n => bclassDescGraph C ≤ L).card * 2 ^ (n ^ 2 / 8) ≤
      Fintype.card (GraphClass n) := by
  classical
  have hn0 : 0 < n := by omega
  have hB : (Finset.univ.filter fun C : GraphClass n => bclassDescGraph C ≤ L).card ≤
      sentBound graphVoc (3 * L) := by
    refine le_trans ?_ (card_classes_blowGraphs_le (L := L) hn0)
    refine Finset.card_le_card_of_injOn classMap ?_ (fun C _ D _ h => classMap_injective h)
    intro C hC
    induction C using Quotient.inductionOn with
    | h G =>
      have hG : bdescGraph n G ≤ L := (Finset.mem_filter.1 hC).2
      exact Finset.mem_image.2 ⟨gInterp G, Finset.mem_image.2
        ⟨G, Finset.mem_filter.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩, rfl⟩
  have hL' : 192 * (3 * L) * Nat.log 2 n ≤ n ^ 2 := by
    calc 192 * (3 * L) * Nat.log 2 n = 576 * L * Nat.log 2 n := by ring
      _ ≤ n ^ 2 := hL
  have hA := sentBound_mul_le_card_graphs hn hL'
  have hT := card_graphs_le_factorial_mul n
  have hf : 0 < n.factorial := Nat.factorial_pos n
  have key : n.factorial * ((Finset.univ.filter fun C : GraphClass n =>
      bclassDescGraph C ≤ L).card * 2 ^ (n ^ 2 / 8)) ≤
      n.factorial * Fintype.card (GraphClass n) := by
    calc n.factorial * ((Finset.univ.filter fun C : GraphClass n =>
          bclassDescGraph C ≤ L).card * 2 ^ (n ^ 2 / 8))
        ≤ n.factorial * (sentBound graphVoc (3 * L) * 2 ^ (n ^ 2 / 8)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
      _ = sentBound graphVoc (3 * L) * n.factorial * 2 ^ (n ^ 2 / 8) := by ring
      _ ≤ Fintype.card (SimpleGraph (Fin n)) := hA
      _ ≤ n.factorial * Fintype.card (GraphClass n) := hT
  exact Nat.le_of_mul_le_mul_left key hf

/-- **Graph theorem, almost all unlabeled graphs, with the biconditional.** For `n ≥ 1024`, at most
a fraction `2^{-⌊n²/8⌋}` of the isomorphism classes of simple graphs on `Fin n` fail
`n² ≤ 576 ⌊log₂ n⌋ · bdescGraph`. (The upper bound holds for every graph, `graph_upper_bfml`.) -/
theorem graph_almost_all_unlabeled_bfml {n : ℕ} (hn : 1024 ≤ n) :
    (Finset.univ.filter fun C : GraphClass n =>
        ¬ n ^ 2 ≤ 576 * Nat.log 2 n * bclassDescGraph C).card * 2 ^ (n ^ 2 / 8) ≤
      Fintype.card (GraphClass n) := by
  have hc : 0 < 576 * Nat.log 2 n := Nat.mul_pos (by norm_num) (log_pos_of_two_le (by omega))
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (card_blowGraphClasses_mul_le (L := n ^ 2 / (576 * Nat.log 2 n)) hn bchoice_L_graph)
  intro C hC
  have hC' := (Finset.mem_filter.1 hC).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_div_of_not_le_mul hc hC'⟩

/-- **Almost all labeled graphs, as a limit, with the biconditional.** The fraction of the simple
graphs on `Fin n` with `n² ≤ 576 ⌊log₂ n⌋ · bdescGraph n G` tends to one. -/
theorem tendsto_good_labeled_bfml :
    Filter.Tendsto (fun n => ((Finset.univ.filter fun G : SimpleGraph (Fin n) =>
        n ^ 2 ≤ 576 * Nat.log 2 n * bdescGraph n G).card : ℝ) /
        Fintype.card (SimpleGraph (Fin n))) Filter.atTop (nhds 1) := by
  have heq : ∀ n, (Finset.univ.filter fun G : SimpleGraph (Fin n) =>
      n ^ 2 ≤ 576 * Nat.log 2 n * bdescGraph n G).card =
      Fintype.card (SimpleGraph (Fin n)) - (Finset.univ.filter fun G : SimpleGraph (Fin n) =>
        ¬ n ^ 2 ≤ 576 * Nat.log 2 n * bdescGraph n G).card := by
    intro n
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun G : SimpleGraph (Fin n) => n ^ 2 ≤ 576 * Nat.log 2 n * bdescGraph n G)
    rw [Finset.card_univ] at this
    omega
  simp_rw [heq]
  exact tendsto_good_of_bad (fun n => Fintype.card_pos) (fun n => (Finset.card_le_univ _))
    fun n hn => (graph_almost_all_labeled_bfml hn).1

/-- **Almost all unlabeled graphs, as a limit, with the biconditional.** The fraction of the
isomorphism classes of simple graphs on `Fin n` with `n² ≤ 576 ⌊log₂ n⌋ · bdescGraph` tends to
one. -/
theorem tendsto_good_unlabeled_bfml :
    Filter.Tendsto (fun n => ((Finset.univ.filter fun C : GraphClass n =>
        n ^ 2 ≤ 576 * Nat.log 2 n * bclassDescGraph C).card : ℝ) /
        Fintype.card (GraphClass n)) Filter.atTop (nhds 1) := by
  have heq : ∀ n, (Finset.univ.filter fun C : GraphClass n =>
      n ^ 2 ≤ 576 * Nat.log 2 n * bclassDescGraph C).card =
      Fintype.card (GraphClass n) - (Finset.univ.filter fun C : GraphClass n =>
        ¬ n ^ 2 ≤ 576 * Nat.log 2 n * bclassDescGraph C).card := by
    intro n
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun C : GraphClass n => n ^ 2 ≤ 576 * Nat.log 2 n * bclassDescGraph C)
    rw [Finset.card_univ] at this
    omega
  simp_rw [heq]
  have hpos : ∀ n, 0 < Fintype.card (GraphClass n) := fun n =>
    Fintype.card_pos_iff.2 ⟨Quotient.mk _ ⊥⟩
  exact tendsto_good_of_bad hpos (fun n => (Finset.card_le_univ _))
    fun n hn => graph_almost_all_unlabeled_bfml hn

/-! ### Circuits -/

/-- **`graph:thm:circuit` with the biconditional.** Under the hypotheses of `circuit_upper`, the
`BFml`-sentence `BFml.ofFml (circSentence n m C)` defines `(Fin n, E)` up to isomorphism among all
structures with a non-empty domain, and its size is at most twice the bound of `circuit_upper`. -/
theorem circuit_upper_bfml {D s n m : ℕ} (hn : 2 ≤ n) (E : Fin n → Fin n → Prop)
    (C : Circuit (2 * m) D s) (hC : ∀ i i' : Fin n, C.eval (pairInput m i i') = true ↔ E i i') :
    (BFml.ofFml (circSentence n m C)).DefinesAmongAll (binInterp E) ∧
      (BFml.ofFml (circSentence n m C)).size ≤
        2 * ((Nat.log 2 n + 1) * (2 * n + 7) + 2 * m * (8 * n + 30) + 3 * n + 31 +
          circConst D * s) := by
  obtain ⟨h1, h2⟩ := circuit_upper hn E C hC
  exact ⟨BFml.definesAmongAll_ofFml h1, (BFml.size_ofFml_le _).trans (Nat.mul_le_mul_left _ h2)⟩

/-- With at most `⌊log₂ n⌋ + 1` bits per index:
`bdescAll ≤ 2 (72 n (⌊log₂ n⌋ + 1) + circConst D · s)`. -/
theorem bdescAll_le_circuit_log {D s n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ Nat.log 2 n + 1)
    (E : Fin n → Fin n → Prop) (C : Circuit (2 * m) D s)
    (hC : ∀ i i' : Fin n, C.eval (pairInput m i i') = true ↔ E i i') :
    bdescAll (binInterp E) ≤ 2 * (72 * n * (Nat.log 2 n + 1) + circConst D * s) :=
  (bdescAll_le_two_mul (binInterp E)).trans
    (Nat.mul_le_mul_left _ (descAll_le_circuit_log hn hm E C hC))

/-- The case `n ≤ 1`: a defining `BFml`-sentence of size at most `258`. -/
theorem small_upper_bfml {n : ℕ} (hn : n ≤ 1) (I : graphVoc.Interp (Fin n)) :
    ∃ φ : BFml graphVoc, φ.DefinesAmongAll I ∧ φ.size ≤ 258 := by
  obtain ⟨φ, hφ, hs⟩ := small_upper hn I
  exact ⟨BFml.ofFml φ, BFml.definesAmongAll_ofFml hφ, (BFml.size_ofFml_le φ).trans (by omega)⟩

/-- **The consequence of `graph:thm:circuit` with the biconditional, even input lengths.** If
`c · 4^k ≤ d · k · bdescAll (G_k)` for `k ≥ k₁` and `c ≥ 1`, then circuits with `2k` inputs and
fan-in `D` computing the adjacency functions of `G_k` on `k`-bit indices have
`c · 4^k ≤ 4 d · circConst D · k · s_k` for all `k ≥ max(k₁, 952 d + 10)`. -/
theorem circuit_lower_family_bfml {D c d k₁ : ℕ} (hc : 0 < c)
    (G : ∀ k, SimpleGraph (Fin (2 ^ k)))
    (hG : ∀ k, k₁ ≤ k → c * 4 ^ k ≤ d * k * bdescAll (gInterp (G k))) (s : ℕ → ℕ)
    (C : ∀ k, Circuit (2 * k) D (s k))
    (hC : ∀ k (i i' : Fin (2 ^ k)), (C k).eval (pairInput k i i') = true ↔ (G k).Adj i i') :
    ∀ k, max k₁ (952 * d + 10) ≤ k → c * 4 ^ k ≤ 4 * d * circConst D * k * s k := by
  have hG' : ∀ k, k₁ ≤ k → c * 4 ^ k ≤ (2 * d) * k * descAll (gInterp (G k)) := by
    intro k hk
    have h := bdescAll_le_two_mul (gInterp (G k))
    calc c * 4 ^ k ≤ d * k * bdescAll (gInterp (G k)) := hG k hk
      _ ≤ d * k * (2 * descAll (gInterp (G k))) := Nat.mul_le_mul_left _ h
      _ = (2 * d) * k * descAll (gInterp (G k)) := by ring
  intro k hk
  have h := circuit_lower_family hc G hG' s C hC k (by
    have := le_of_max_le_left hk
    have := le_of_max_le_right hk
    exact max_le (by omega) (by omega))
  calc c * 4 ^ k ≤ 2 * (2 * d) * circConst D * k * s k := h
    _ = 4 * d * circConst D * k * s k := by ring

/-- **The consequence of `graph:thm:circuit` with the biconditional, odd input lengths.** In the
setting of `circuit_lower_family_bfml`, circuits with `2k + 1` inputs that compute the adjacency
function of `G_k` on the first `2k` inputs and ignore the last one have
`c · 4^k ≤ 4 d · circConst D · k · (s_k + 1)` for all `k ≥ max(k₁, 952 d + 10)`. -/
theorem circuit_lower_family_odd_bfml {D c d k₁ : ℕ} (hc : 0 < c)
    (G : ∀ k, SimpleGraph (Fin (2 ^ k)))
    (hG : ∀ k, k₁ ≤ k → c * 4 ^ k ≤ d * k * bdescAll (gInterp (G k))) (s : ℕ → ℕ)
    (C : ∀ k, Circuit (2 * k + 1) D (s k))
    (hC : ∀ k (i i' : Fin (2 ^ k)) (b : Bool),
      (C k).eval (Fin.snoc (pairInput k i i') b) = true ↔ (G k).Adj i i') :
    ∀ k, max k₁ (952 * d + 10) ≤ k → c * 4 ^ k ≤ 4 * d * circConst D * k * (s k + 1) := by
  have hG' : ∀ k, k₁ ≤ k → c * 4 ^ k ≤ (2 * d) * k * descAll (gInterp (G k)) := by
    intro k hk
    have h := bdescAll_le_two_mul (gInterp (G k))
    calc c * 4 ^ k ≤ d * k * bdescAll (gInterp (G k)) := hG k hk
      _ ≤ d * k * (2 * descAll (gInterp (G k))) := Nat.mul_le_mul_left _ h
      _ = (2 * d) * k * descAll (gInterp (G k)) := by ring
  intro k hk
  have h := circuit_lower_family_odd hc G hG' s C hC k (by
    have := le_of_max_le_left hk
    have := le_of_max_le_right hk
    exact max_le (by omega) (by omega))
  calc c * 4 ^ k ≤ 2 * (2 * d) * circConst D * k * (s k + 1) := h
    _ = 4 * d * circConst D * k * (s k + 1) := by ring

end DescGraph

end OpenProblems
