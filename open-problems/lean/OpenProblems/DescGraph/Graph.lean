import OpenProblems.DescGraph.Polycomp
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# 014: description complexity of graphs

*Graph description complexity*, the Theorem of Section "A uniform upper bound and the typical
lower bound". A simple graph `G` on `Fin n` is the structure `gInterp G` over the vocabulary
`graphVoc` with one binary symbol. Write `ℓ = ⌊log₂ n⌋`.

* **Upper bound** (`graph_upper`): for `n ≥ 2` every simple graph has a sentence defining it up
  to isomorphism among all structures with a non-empty domain, of size at most
  `284 n² / (ℓ + 1)`. This is `new:polycomp` (`OpenProblems.DescGraph.Upper`) with one binary
  symbol.
* **Lower bound.** `descGraph n G` is the least size of a sentence defining `G` among the simple
  graphs on `Fin n`, the weakest of the notions (`descGraph n G ≤ descCard n (gInterp G) ≤
  descAll (gInterp G)`, `desc_chain`). For `n ≥ 1024`, all but a fraction `2^{-⌊n²/8⌋}` of the
  labeled graphs on `Fin n` have `n² ≤ 192 ℓ · descGraph n G` (`graph_almost_all_labeled`), and
  the same holds for the isomorphism classes of graphs on `Fin n`
  (`graph_almost_all_unlabeled`). The fractions tend to one (`tendsto_good_labeled`,
  `tendsto_good_unlabeled`).

The manuscript's count of the labeled graphs is `2^{n(n-1)/2}`; here `2^{C(n,2)}` is a lower bound
(`two_pow_choose_le`), and `⌊n²/4⌋ ≤ C(n,2)` (`div_four_le_choose`). The counting is
`OpenProblems.DescGraph.Count` with the graphs as comparison class.
-/

namespace OpenProblems

open Dissertation FO

namespace DescGraph

/-- The vocabulary of graphs: one binary relation symbol. -/
abbrev graphVoc : Vocab := ⟨Unit, fun _ => 2⟩

instance : Fintype graphVoc.Sym := inferInstanceAs (Fintype Unit)

instance : DecidableEq graphVoc.Sym := inferInstanceAs (DecidableEq Unit)

/-- A simple graph as a structure: the binary symbol is the adjacency relation. -/
def gInterp {V : Type} (G : SimpleGraph V) : graphVoc.Interp V := fun _ v => G.Adj (v 0) (v 1)

theorem gInterp_injective {V : Type} : Function.Injective (gInterp (V := V)) := by
  intro G H h
  ext a b
  have := congrFun (congrFun h ()) ![a, b]
  simpa [gInterp] using this

/-- Structure isomorphism of graphs is graph isomorphism. -/
theorem nonempty_iso_gInterp_iff {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty (Iso (gInterp G) (gInterp H)) ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨e.toEquiv, fun {a b} => ?_⟩⟩
    have := e.map_rel () ![a, b]
    simp only [gInterp, Function.comp] at this
    simpa using this.symm
  · rintro ⟨f⟩
    refine ⟨⟨f.toEquiv, fun _ v => ?_⟩⟩
    simp only [gInterp, Function.comp]
    exact (f.map_adj_iff).symm

/-- `φ` defines `G` up to isomorphism among the simple graphs on `Fin n`. -/
def DefinesAmongGraphs (φ : Fml graphVoc) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  φ.IsSentence ∧ ∀ H : SimpleGraph (Fin n), Models (gInterp H) φ ↔ Nonempty (H ≃g G)

/-- The description complexity of `G` among the simple graphs on `Fin n`. -/
noncomputable def descGraph (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ φ : Fml graphVoc, DefinesAmongGraphs φ n G ∧ φ.size = k}

theorem DefinesAmongCard.amongGraphs {φ : Fml graphVoc} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : DefinesAmongCard φ n (gInterp G)) : DefinesAmongGraphs φ n G :=
  ⟨h.1, fun H => (h.2 (gInterp H)).trans (nonempty_iso_gInterp_iff H G)⟩

theorem exists_definesAmongGraphs {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    ∃ φ : Fml graphVoc, DefinesAmongGraphs φ n G ∧ φ.size = descGraph n G := by
  obtain ⟨φ, hφ⟩ := exists_definesAmongCard hn (gInterp G)
  exact Nat.sInf_mem (s := {k | ∃ φ : Fml graphVoc, DefinesAmongGraphs φ n G ∧ φ.size = k})
    ⟨_, φ, DefinesAmongCard.amongGraphs hφ, rfl⟩

/-- `descGraph n G ≤ descCard n (gInterp G) ≤ descAll (gInterp G)`. -/
theorem desc_chain {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    descGraph n G ≤ descCard n (gInterp G) ∧ descCard n (gInterp G) ≤ descAll (gInterp G) := by
  obtain ⟨φ, hφ, hs⟩ := exists_descCard (exists_definesAmongCard hn (gInterp G))
  refine ⟨?_, descCard_le_descAll hn ⟨_, descSentence_defines _⟩⟩
  rw [← hs]
  exact Nat.sInf_le ⟨φ, DefinesAmongCard.amongGraphs hφ, rfl⟩

theorem descGraph_congr {n : ℕ} {G G' : SimpleGraph (Fin n)} (e : G ≃g G') :
    descGraph n G = descGraph n G' := by
  have : {k | ∃ φ : Fml graphVoc, DefinesAmongGraphs φ n G ∧ φ.size = k} =
      {k | ∃ φ : Fml graphVoc, DefinesAmongGraphs φ n G' ∧ φ.size = k} := by
    ext k
    refine exists_congr fun φ => and_congr ?_ Iff.rfl
    refine and_congr Iff.rfl (forall_congr' fun H => iff_congr Iff.rfl ?_)
    constructor
    · rintro ⟨f⟩; exact ⟨f.trans e⟩
    · rintro ⟨f⟩; exact ⟨f.trans e.symm⟩
  unfold descGraph
  rw [this]

/-! ### Upper bound -/

theorem upperConst_graphVoc : upperConst graphVoc 2 = 284 := by
  simp [upperConst]

/-- **Graph theorem, upper bound.** Every simple graph on `Fin n`, `n ≥ 2`, has a sentence
defining it up to isomorphism among all structures with a non-empty domain, of size at most
`284 n² / (⌊log₂ n⌋ + 1)`. -/
theorem graph_upper {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ φ : Fml graphVoc, DefinesAmongAll φ (gInterp G) ∧
      φ.size * (Nat.log 2 n + 1) ≤ 284 * n ^ 2 := by
  have h := polycomp_upper (τ := graphVoc) (r := 2) le_rfl (fun _ => le_rfl) hn (gInterp G)
  rwa [upperConst_graphVoc] at h

/-- The upper bound for a simple graph on any finite vertex type. -/
theorem graph_upper_of_fintype {V : Type} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) :
    ∃ φ : Fml graphVoc, DefinesAmongAll φ (gInterp G) ∧
      φ.size * (Nat.log 2 (Fintype.card V) + 1) ≤ 284 * Fintype.card V ^ 2 := by
  have h := polycomp_upper_of_fintype (τ := graphVoc) (r := 2) le_rfl (fun _ => le_rfl) hV
    (gInterp G)
  rwa [upperConst_graphVoc] at h

/-! ### Counting graphs -/

/-- There are at least `2^{C(n,2)}` simple graphs on `Fin n`. -/
theorem two_pow_choose_le (n : ℕ) : 2 ^ n.choose 2 ≤ Fintype.card (SimpleGraph (Fin n)) := by
  let f : Finset {a : Sym2 (Fin n) // ¬a.IsDiag} → SimpleGraph (Fin n) :=
    fun S => SimpleGraph.fromEdgeSet {e | ∃ a ∈ S, a.1 = e}
  have hf : Function.Injective f := by
    have key : ∀ S T : Finset {a : Sym2 (Fin n) // ¬a.IsDiag}, f S = f T → S ⊆ T := by
      intro S T h a ha
      have h' := congrArg SimpleGraph.edgeSet h
      simp only [f, SimpleGraph.edgeSet_fromEdgeSet] at h'
      have : a.1 ∈ {e | ∃ a ∈ S, a.1 = e} \ Sym2.diagSet := ⟨⟨a, ha, rfl⟩, a.2⟩
      rw [h'] at this
      obtain ⟨⟨b, hb, hba⟩, -⟩ := this
      have : b = a := Subtype.ext hba
      rwa [← this]
    intro S T h
    exact Finset.Subset.antisymm (key S T h) (key T S h.symm)
  have := Fintype.card_le_of_injective f hf
  rwa [Fintype.card_finset, Sym2.card_subtype_not_diag, Fintype.card_fin] at this

/-- `⌊n²/4⌋ ≤ C(n, 2)` for `n ≥ 2`. -/
theorem div_four_le_choose {n : ℕ} (hn : 2 ≤ n) : n ^ 2 / 4 ≤ n.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : (k + 2) ^ 2 / 4 * 4 ≤ (k + 2) ^ 2 := Nat.div_mul_le_self _ _
  have h2 : (k + 2) * (k + 2 - 1) = (k + 2) * (k + 1) := by
    congr 1
  rw [h2]
  nlinarith

theorem lowConst_graphVoc : lowConst graphVoc 2 4 = 192 := by
  have h : Nat.log 2 9 = 3 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  simp [lowConst, kappa, h]

/-- The simple graphs on `Fin n` with `descGraph n G ≤ L`. -/
noncomputable def lowGraphs (n L : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun G => descGraph n G ≤ L

/-- The structures that are simple graphs. -/
def IsGraph {n : ℕ} (J : graphVoc.Interp (Fin n)) : Prop := ∃ H : SimpleGraph (Fin n), J = gInterp H

theorem definesIn_of_definesAmongGraphs {φ : Fml graphVoc} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : DefinesAmongGraphs φ n G) : DefinesIn IsGraph φ (gInterp G) := by
  rintro J ⟨H, rfl⟩
  exact (h.2 H).trans (nonempty_iso_gInterp_iff H G).symm

open Classical in
/-- The graphs of a set with defining sentences of size at most `L` fall into at most
`sentBound graphVoc L` isomorphism classes of structures. -/
theorem card_classes_lowGraphs_le {n L : ℕ} (hn : 0 < n) :
    (((lowGraphs n L).image gInterp).image (Quotient.mk (isoSetoid (Fin n)))).card ≤
      sentBound graphVoc L := by
  classical
  refine card_classes_le IsGraph _ ?_ ?_
  · intro J hJ
    obtain ⟨G, -, rfl⟩ := Finset.mem_image.1 hJ
    exact ⟨G, rfl⟩
  · intro J hJ
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨φ, hφ, hs⟩ := exists_definesAmongGraphs hn G
    have hG' : descGraph n G ≤ L := (Finset.mem_filter.1 hG).2
    exact ⟨φ, hφ.1, hs ▸ hG', definesIn_of_definesAmongGraphs hφ⟩

theorem card_lowGraphs_le {n L : ℕ} (hn : 0 < n) :
    (lowGraphs n L).card ≤ n.factorial * sentBound graphVoc L := by
  classical
  calc (lowGraphs n L).card = ((lowGraphs n L).image gInterp).card :=
        (Finset.card_image_of_injective _ gInterp_injective).symm
    _ ≤ n.factorial *
          (((lowGraphs n L).image gInterp).image (Quotient.mk (isoSetoid (Fin n)))).card :=
        card_le_factorial_mul _
    _ ≤ n.factorial * sentBound graphVoc L := Nat.mul_le_mul_left _ (card_classes_lowGraphs_le hn)

/-- `sentBound graphVoc L · n! · 2^⌊n²/8⌋ ≤ |graphs on Fin n|` when `192 L ⌊log₂ n⌋ ≤ n²` and
`n ≥ 1024`. -/
theorem sentBound_mul_le_card_graphs {n L : ℕ} (hn : 1024 ≤ n)
    (hL : 192 * L * Nat.log 2 n ≤ n ^ 2) :
    sentBound graphVoc L * n.factorial * 2 ^ (n ^ 2 / 8) ≤
      Fintype.card (SimpleGraph (Fin n)) := by
  have hL' : lowConst graphVoc 2 4 * L * Nat.log 2 n ≤ n ^ 2 := by
    rw [lowConst_graphVoc]
    exact hL
  have h := sentBound_mul_le (τ := graphVoc) (r := 2) (m := 4) le_rfl (fun _ => le_rfl)
    (by norm_num) (by norm_num; omega) hL'
  norm_num at h
  calc sentBound graphVoc L * n.factorial * 2 ^ (n ^ 2 / 8) ≤ 2 ^ (n ^ 2 / 4) := h
    _ ≤ 2 ^ n.choose 2 := Nat.pow_le_pow_right (by norm_num) (div_four_le_choose (by omega))
    _ ≤ Fintype.card (SimpleGraph (Fin n)) := two_pow_choose_le n

/-- **Few labeled graphs have short descriptions.** -/
theorem card_lowGraphs_mul_le {n L : ℕ} (hn : 1024 ≤ n) (hL : 192 * L * Nat.log 2 n ≤ n ^ 2) :
    (lowGraphs n L).card * 2 ^ (n ^ 2 / 8) ≤ Fintype.card (SimpleGraph (Fin n)) := by
  calc (lowGraphs n L).card * 2 ^ (n ^ 2 / 8)
      ≤ n.factorial * sentBound graphVoc L * 2 ^ (n ^ 2 / 8) :=
        Nat.mul_le_mul_right _ (card_lowGraphs_le (by omega))
    _ = sentBound graphVoc L * n.factorial * 2 ^ (n ^ 2 / 8) := by ring
    _ ≤ Fintype.card (SimpleGraph (Fin n)) := sentBound_mul_le_card_graphs hn hL

/-- The graphs failing the lower bound `n² ≤ 192 ⌊log₂ n⌋ · descGraph n G` have
`descGraph n G ≤ ⌊n² / (192 ⌊log₂ n⌋)⌋`. -/
theorem le_div_of_not_le {n d : ℕ} (hn : 2 ≤ n) (h : ¬ n ^ 2 ≤ 192 * Nat.log 2 n * d) :
    d ≤ n ^ 2 / (192 * Nat.log 2 n) := by
  have hl := log_pos_of_two_le hn
  rw [Nat.le_div_iff_mul_le (by positivity)]
  nlinarith

theorem choice_L_graph {n : ℕ} :
    192 * (n ^ 2 / (192 * Nat.log 2 n)) * Nat.log 2 n ≤ n ^ 2 := by
  calc 192 * (n ^ 2 / (192 * Nat.log 2 n)) * Nat.log 2 n
      = 192 * Nat.log 2 n * (n ^ 2 / (192 * Nat.log 2 n)) := by ring
    _ ≤ n ^ 2 := Nat.mul_div_le _ _

/-- **Graph theorem, almost all labeled graphs.** For `n ≥ 1024`, at most a fraction
`2^{-⌊n²/8⌋}` of the simple graphs on `Fin n` fail `n² ≤ 192 ⌊log₂ n⌋ · descGraph n G`, while
every simple graph satisfies
`descGraph n G ≤ descCard n G ≤ descAll G ≤ 284 n² / (⌊log₂ n⌋ + 1)`. -/
theorem graph_almost_all_labeled {n : ℕ} (hn : 1024 ≤ n) :
    (Finset.univ.filter fun G : SimpleGraph (Fin n) =>
        ¬ n ^ 2 ≤ 192 * Nat.log 2 n * descGraph n G).card * 2 ^ (n ^ 2 / 8) ≤
        Fintype.card (SimpleGraph (Fin n)) ∧
      ∀ G : SimpleGraph (Fin n), descGraph n G ≤ descCard n (gInterp G) ∧
        descCard n (gInterp G) ≤ descAll (gInterp G) ∧
        descAll (gInterp G) * (Nat.log 2 n + 1) ≤ 284 * n ^ 2 := by
  refine ⟨?_, fun G => ?_⟩
  · refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
      (card_lowGraphs_mul_le (L := n ^ 2 / (192 * Nat.log 2 n)) hn choice_L_graph)
    intro G hG
    have hG' := (Finset.mem_filter.1 hG).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_div_of_not_le (by omega) hG'⟩
  · obtain ⟨h1, h2⟩ := desc_chain (by omega) G
    obtain ⟨φ, hφ, hs⟩ := graph_upper (by omega) G
    exact ⟨h1, h2, le_trans (Nat.mul_le_mul_right _ (descAll_le hφ)) hs⟩

/-! ### Unlabeled graphs -/

/-- Graph isomorphism, as an equivalence relation on the simple graphs on `Fin n`. -/
def graphSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The unlabeled graphs on `n` vertices: isomorphism classes of simple graphs on `Fin n`. -/
abbrev GraphClass (n : ℕ) : Type := Quotient (graphSetoid n)

noncomputable instance (n : ℕ) : Fintype (GraphClass n) := by
  classical
  exact Quotient.fintype _

/-- `descGraph` of a class. -/
noncomputable def classDescGraph {n : ℕ} : GraphClass n → ℕ :=
  Quotient.lift (descGraph n) fun _ _ ⟨e⟩ => descGraph_congr e

/-- The class of a graph, as an isomorphism class of structures. -/
def classMap {n : ℕ} : GraphClass n → IsoClass graphVoc n :=
  Quotient.map gInterp fun G H h => (nonempty_iso_gInterp_iff G H).2 h

theorem classMap_injective {n : ℕ} : Function.Injective (classMap (n := n)) := by
  intro C D h
  induction C using Quotient.inductionOn with
  | h G =>
    induction D using Quotient.inductionOn with
    | h H =>
      apply Quotient.sound
      exact (nonempty_iso_gInterp_iff G H).1 (Quotient.exact h)

theorem card_graphs_le_factorial_mul (n : ℕ) :
    Fintype.card (SimpleGraph (Fin n)) ≤ n.factorial * Fintype.card (GraphClass n) := by
  classical
  have h := card_le_factorial_mul ((Finset.univ : Finset (SimpleGraph (Fin n))).image gInterp)
  rw [Finset.card_image_of_injective _ gInterp_injective, Finset.card_univ] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  refine Finset.card_le_card_of_surjOn classMap ?_
  intro κ hκ
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hκ
  obtain ⟨G, -, rfl⟩ := Finset.mem_image.1 hJ
  exact ⟨Quotient.mk _ G, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩

/-- **Few unlabeled graphs have short descriptions.** -/
theorem card_lowGraphClasses_mul_le {n L : ℕ} (hn : 1024 ≤ n)
    (hL : 192 * L * Nat.log 2 n ≤ n ^ 2) :
    (Finset.univ.filter fun C : GraphClass n => classDescGraph C ≤ L).card * 2 ^ (n ^ 2 / 8) ≤
      Fintype.card (GraphClass n) := by
  classical
  have hn0 : 0 < n := by omega
  have hB : (Finset.univ.filter fun C : GraphClass n => classDescGraph C ≤ L).card ≤
      sentBound graphVoc L := by
    refine le_trans ?_ (card_classes_lowGraphs_le (L := L) hn0)
    refine Finset.card_le_card_of_injOn classMap ?_ (fun C _ D _ h => classMap_injective h)
    intro C hC
    induction C using Quotient.inductionOn with
    | h G =>
      have hG : descGraph n G ≤ L := (Finset.mem_filter.1 hC).2
      exact Finset.mem_image.2 ⟨gInterp G, Finset.mem_image.2
        ⟨G, Finset.mem_filter.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩, rfl⟩
  have hA := sentBound_mul_le_card_graphs hn hL
  have hT := card_graphs_le_factorial_mul n
  have hf : 0 < n.factorial := Nat.factorial_pos n
  have key : n.factorial * ((Finset.univ.filter fun C : GraphClass n => classDescGraph C ≤ L).card *
      2 ^ (n ^ 2 / 8)) ≤ n.factorial * Fintype.card (GraphClass n) := by
    calc n.factorial * ((Finset.univ.filter fun C : GraphClass n => classDescGraph C ≤ L).card *
          2 ^ (n ^ 2 / 8))
        ≤ n.factorial * (sentBound graphVoc L * 2 ^ (n ^ 2 / 8)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
      _ = sentBound graphVoc L * n.factorial * 2 ^ (n ^ 2 / 8) := by ring
      _ ≤ Fintype.card (SimpleGraph (Fin n)) := hA
      _ ≤ n.factorial * Fintype.card (GraphClass n) := hT
  exact Nat.le_of_mul_le_mul_left key hf

/-- **Graph theorem, almost all unlabeled graphs.** For `n ≥ 1024`, at most a fraction
`2^{-⌊n²/8⌋}` of the isomorphism classes of simple graphs on `Fin n` fail
`n² ≤ 192 ⌊log₂ n⌋ · descGraph`. (The upper bound holds for every graph, `graph_upper`.) -/
theorem graph_almost_all_unlabeled {n : ℕ} (hn : 1024 ≤ n) :
    (Finset.univ.filter fun C : GraphClass n =>
        ¬ n ^ 2 ≤ 192 * Nat.log 2 n * classDescGraph C).card * 2 ^ (n ^ 2 / 8) ≤
      Fintype.card (GraphClass n) := by
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (card_lowGraphClasses_mul_le (L := n ^ 2 / (192 * Nat.log 2 n)) hn choice_L_graph)
  intro C hC
  have hC' := (Finset.mem_filter.1 hC).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_div_of_not_le (by omega) hC'⟩

/-! ### The fractions tend to one -/

/-- If `bad · 2^⌊n²/8⌋ ≤ total` for all `n ≥ 1024`, the fraction of good elements tends to one. -/
theorem tendsto_good_of_bad {T B : ℕ → ℕ} (hT : ∀ n, 0 < T n) (hBT : ∀ n, B n ≤ T n)
    (h : ∀ n, 1024 ≤ n → B n * 2 ^ (n ^ 2 / 8) ≤ T n) :
    Filter.Tendsto (fun n => ((T n - B n : ℕ) : ℝ) / T n) Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - (1 / 2) ^ (n ^ 2 / 8)) Filter.atTop
      (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => n ^ 2 / 8) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.2 fun b => ⟨8 * b + 1, fun n hn => ?_⟩
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp h1
    have h3 := h2.const_sub (1 : ℝ)
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1024] with n hn
    have hTn : (0 : ℝ) < T n := by exact_mod_cast hT n
    have hB : (B n : ℝ) * 2 ^ (n ^ 2 / 8) ≤ T n := by exact_mod_cast h n hn
    rw [le_div_iff₀ hTn, Nat.cast_sub (hBT n)]
    have h2 : (0 : ℝ) < 2 ^ (n ^ 2 / 8) := by positivity
    have hB' : (B n : ℝ) ≤ T n * (1 / 2) ^ (n ^ 2 / 8) := by
      rw [one_div_pow, mul_one_div, le_div_iff₀ h2]
      exact hB
    nlinarith
  · filter_upwards with n
    have hTn : (0 : ℝ) < T n := by exact_mod_cast hT n
    rw [div_le_one hTn]
    exact_mod_cast Nat.sub_le _ _

/-- **Almost all labeled graphs, as a limit.** The fraction of the simple graphs on `Fin n` with
`n² ≤ 192 ⌊log₂ n⌋ · descGraph n G` tends to one. -/
theorem tendsto_good_labeled :
    Filter.Tendsto (fun n => ((Finset.univ.filter fun G : SimpleGraph (Fin n) =>
        n ^ 2 ≤ 192 * Nat.log 2 n * descGraph n G).card : ℝ) /
        Fintype.card (SimpleGraph (Fin n))) Filter.atTop (nhds 1) := by
  have heq : ∀ n, (Finset.univ.filter fun G : SimpleGraph (Fin n) =>
      n ^ 2 ≤ 192 * Nat.log 2 n * descGraph n G).card =
      Fintype.card (SimpleGraph (Fin n)) - (Finset.univ.filter fun G : SimpleGraph (Fin n) =>
        ¬ n ^ 2 ≤ 192 * Nat.log 2 n * descGraph n G).card := by
    intro n
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun G : SimpleGraph (Fin n) => n ^ 2 ≤ 192 * Nat.log 2 n * descGraph n G)
    rw [Finset.card_univ] at this
    omega
  simp_rw [heq]
  exact tendsto_good_of_bad (fun n => Fintype.card_pos) (fun n => (Finset.card_le_univ _))
    fun n hn => (graph_almost_all_labeled hn).1

/-- **Almost all unlabeled graphs, as a limit.** The fraction of the isomorphism classes of
simple graphs on `Fin n` with `n² ≤ 192 ⌊log₂ n⌋ · descGraph` tends to one. -/
theorem tendsto_good_unlabeled :
    Filter.Tendsto (fun n => ((Finset.univ.filter fun C : GraphClass n =>
        n ^ 2 ≤ 192 * Nat.log 2 n * classDescGraph C).card : ℝ) /
        Fintype.card (GraphClass n)) Filter.atTop (nhds 1) := by
  have heq : ∀ n, (Finset.univ.filter fun C : GraphClass n =>
      n ^ 2 ≤ 192 * Nat.log 2 n * classDescGraph C).card =
      Fintype.card (GraphClass n) - (Finset.univ.filter fun C : GraphClass n =>
        ¬ n ^ 2 ≤ 192 * Nat.log 2 n * classDescGraph C).card := by
    intro n
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun C : GraphClass n => n ^ 2 ≤ 192 * Nat.log 2 n * classDescGraph C)
    rw [Finset.card_univ] at this
    omega
  simp_rw [heq]
  have hpos : ∀ n, 0 < Fintype.card (GraphClass n) := fun n =>
    Fintype.card_pos_iff.2 ⟨Quotient.mk _ ⊥⟩
  exact tendsto_good_of_bad hpos (fun n => (Finset.card_le_univ _))
    fun n hn => graph_almost_all_unlabeled hn

end DescGraph

end OpenProblems
