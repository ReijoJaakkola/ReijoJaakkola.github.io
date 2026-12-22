import OpenProblems.AlgUpper.PumpC

/-!
# 001, upper bound: the node of a final state passes the local checks

Lemma `alg:quant:pump`, paragraphs "Filling the tail" and "Completion and bounds", and the local
checks of Subsection `alg:quant:cert`: the node `Pre.node` read off from a final state satisfies
`Node.OK` (`Pre.node_OK`).

The bank totals are computed in `Pre.total_eq`: for a fixed off-diagonal type, the total of a
bank is the number of edges of the edge class when the edge class is small, and `∞` otherwise
(the infinite copy of a selected witness has a positive slot).
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

variable {S : Sys} {A : Type} {M : ℕ → List A → Prop}

theorem encard_biUnion_eq {α ι : Type*} (I : Finset ι) (s : ι → Set α)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (s i) (s j)) :
    (⋃ i ∈ I, s i).encard = ∑ i ∈ I, (s i).encard := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, Set.encard_union_eq,
      ih (fun a ha b hb hab => hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
        hab)]
    rw [Set.disjoint_iUnion₂_right]
    intro j hj
    exact hd i (Finset.mem_insert_self i I) j (Finset.mem_insert_of_mem hj)
      (fun h => hi (h ▸ hj))

/-- Congruence of the nullary checks. -/
theorem nulOK_congr {e : Eqn} (he : e ∈ S.eqs) (hwf : e.WF S.ar) {ν ν' : ℕ → Bool}
    {R R' : UT S → Prop} (hν : ∀ p ∈ S.N0, ν p = ν' p) (hR : ∀ υ, R υ ↔ R' υ) :
    e.nulOK S ν R ↔ e.nulOK S ν' R' := by
  have hp : ∀ p ∈ e.preds, S.ar p = 0 → ν p = ν' p := fun p hp h0 => hν p (mem_N0 he hp h0)
  cases e with
  | copy p q =>
    simp only [Eqn.WF] at hwf
    simp only [Eqn.nulOK]
    have e1 : S.ar p = 0 → ν p = ν' p := hp p (by simp [Eqn.preds])
    have e2 : S.ar p = 0 → ν q = ν' q := fun h => hp q (by simp [Eqn.preds]) (hwf ▸ h)
    constructor
    · intro h h0
      rw [← e1 h0, ← e2 h0]
      exact h h0
    · intro h h0
      rw [e1 h0, e2 h0]
      exact h h0
  | neg p q =>
    simp only [Eqn.WF] at hwf
    simp only [Eqn.nulOK]
    have e1 : S.ar p = 0 → ν p = ν' p := hp p (by simp [Eqn.preds])
    have e2 : S.ar p = 0 → ν q = ν' q := fun h => hp q (by simp [Eqn.preds]) (hwf ▸ h)
    constructor
    · intro h h0
      rw [← e1 h0, ← e2 h0]
      exact h h0
    · intro h h0
      rw [e1 h0, e2 h0]
      exact h h0
  | inter p q r =>
    simp only [Eqn.WF] at hwf
    simp only [Eqn.nulOK]
    have e1 : S.ar p = 0 → ν p = ν' p := hp p (by simp [Eqn.preds])
    have e2 : S.ar p = 0 → ν q = ν' q := fun h => hp q (by simp [Eqn.preds]) (hwf.1 ▸ h)
    have e3 : S.ar p = 0 → ν r = ν' r := fun h => hp r (by simp [Eqn.preds]) (hwf.2 ▸ h)
    constructor
    · intro h h0
      rw [← e1 h0, ← e2 h0, ← e3 h0]
      exact h h0
    · intro h h0
      rw [e1 h0, e2 h0, e3 h0]
      exact h h0
  | swap p q => simp [Eqn.nulOK]
  | eq p q => simp [Eqn.nulOK]
  | proj p q =>
    simp only [Eqn.WF] at hwf
    simp only [Eqn.nulOK]
    have e1 : S.ar q = 1 → ν p = ν' p := fun h => hp p (by simp [Eqn.preds]) (by omega)
    constructor
    · intro h h1
      rw [← e1 h1, h h1]
      simp only [hR]
    · intro h h1
      rw [e1 h1, h h1]
      simp only [hR]

namespace Pre

variable {u : A → ℕ} {t : ℕ} (P : Pre S A M u t)

theorem cut_eq (q : Fin (Lk S M u t).card) : P.node.cut q = (kc S M u t q).1 := rfl

theorem cmask_eq (q : Fin (Lk S M u t).card) : P.node.cmask q = (kc S M u t q).2.2 := rfl

theorem csupp_eq (q : Fin (Lk S M u t).card) : P.node.csupp q = (kc S M u t q).2.1 := rfl

theorem cmask_rcl (ρ : Fin P.nR) : P.node.cmask (P.rcl ρ) = mask S M u (P.rv ρ) := by
  rw [cmask_eq, P.kc_rcl]
  rfl

theorem cut_rcl (ρ : Fin P.nR) : P.node.cut (P.rcl ρ) = utOf S M (P.rv ρ) := by
  rw [cut_eq, P.kc_rcl]
  rfl

theorem csupp_rcl (ρ : Fin P.nR) : P.node.csupp (P.rcl ρ) = supp S M (P.rv ρ) := by
  rw [csupp_eq, P.kc_rcl]
  rfl

theorem rcl_eq_iff (ρ : Fin P.nR) (q : Fin (Lk S M u t).card) :
    P.rcl ρ = q ↔ key S M u (P.rv ρ) = kc S M u t q := kidx_eq_iff _ _ q

theorem compat_iff (q : Fin (Lk S M u t).card) (τ : Ty S) (r : Fin (Lk S M u t).card) :
    P.node.compat q τ r ↔ compatK S (kc S M u t q) τ (kc S M u t r) := Iff.rfl

/-- The class of a large vertex is a tail class. -/
theorem large_of_kc {b : A} {r : Fin (Lk S M u t).card} (h : key S M u b = kc S M u t r) :
    ¬ cs S M u (key S M u b) ≤ t := by
  rw [h]
  exact (mem_Lk.mp (kc_mem r)).2

/-- An edge of a small edge class between large vertices marks its first end. -/
theorem Xs_of_edge {a b : A} (ha : ¬ cs S M u (key S M u a) ≤ t)
    (hb : ¬ cs S M u (key S M u b) ≤ t)
    (hE : EC S M u (key S M u a) (tpOf S M a b) (key S M u b) ≤ t) : a ∈ Xs S M u t :=
  ⟨ha, Or.inr ⟨b, hb, hE⟩⟩

/-- A compatible pair of vertices. -/
theorem compatK_of_tp {a b : A} (hab : a ≠ b) :
    compatK S (key S M u a) (tpOf S M a b) (key S M u b) := by
  refine ⟨tpOf_dia_false M hab, rfl, rfl, ?_, ?_⟩
  · show tpOf S M a b ∈ supp S M a
    rw [mem_supp, prof_ne_zero_iff]
    exact ⟨b, rfl⟩
  · show (tpOf S M a b).rev ∈ supp S M b
    rw [mem_supp, prof_ne_zero_iff, tpOf_rev]
    exact ⟨a, rfl⟩

/-- The slots of a diagonal type vanish. -/
theorem slot_dia {ρ : Fin P.nR} {τ : Ty S} (h : τ.dia = true) (r) : P.slot ρ τ r = 0 := by
  unfold slot
  rw [if_neg]
  rintro ⟨-, h'⟩
  rw [h] at h'
  exact absurd h' (by simp)

theorem total_def (q : Fin (Lk S M u t).card) (τ : Ty S) (r : Fin (Lk S M u t).card) :
    P.node.total q τ r = ∑ ρ : Fin P.nR, if P.rcl ρ = q then
      (if P.ri ρ then ⊤ else 1) * ((P.slot ρ τ r : ℕ) : ℕ∞) else 0 := by
  unfold Node.total
  rw [Finset.sum_filter]
  rfl

theorem total_dia {q r : Fin (Lk S M u t).card} {τ : Ty S} (h : τ.dia = true) :
    P.node.total q τ r = 0 := by
  rw [total_def]
  apply Finset.sum_eq_zero
  intro ρ _
  rw [P.slot_dia h, Nat.cast_zero, mul_zero, ite_self]

/-- **The bank totals.** -/
theorem total_eq (q r : Fin (Lk S M u t).card) (τ : Ty S) (hτ : τ ∈ (kc S M u t q).2.2)
    (hdia : τ.dia = false) :
    P.node.total q τ r = if EC S M u (kc S M u t q) τ (kc S M u t r) ≤ t then
      EC S M u (kc S M u t q) τ (kc S M u t r) else ⊤ := by
  have hmask : ∀ ρ, P.rcl ρ = q → τ ∈ mask S M u (P.rv ρ) := by
    intro ρ hρ
    rw [← P.cmask_rcl, hρ]
    exact hτ
  rw [total_def]
  split_ifs with hE
  · -- a small edge class
    let F := Finset.univ.filter (fun ρ => P.rcl ρ = q ∧ P.ri ρ = false)
    let E : Fin P.nR → Set A := fun ρ => {b | key S M u b = kc S M u t r ∧ tpOf S M (P.rv ρ) b = τ}
    have hinf : ∀ ρ, P.rcl ρ = q → P.ri ρ = true → E ρ = ∅ := by
      intro ρ hρ hri
      rw [Set.eq_empty_iff_forall_notMem]
      rintro b ⟨hb, hbt⟩
      have hO := P.selO _ (P.inf_Sel hri).1
      apply hO.2
      apply Xs_of_edge (P.rv_large ρ) (large_of_kc hb)
      rw [hbt, hb, (P.rcl_eq_iff ρ q).mp hρ]
      exact hE
    have h1 : (∑ ρ : Fin P.nR, if P.rcl ρ = q then
        (if P.ri ρ then ⊤ else 1) * ((P.slot ρ τ r : ℕ) : ℕ∞) else 0) =
        ∑ ρ ∈ F, (E ρ).encard := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ρ _
      by_cases hρ' : P.rcl ρ = q
      · cases hri : P.ri ρ
        · simp only [hρ', hri, and_self, if_true, Bool.false_eq_true, if_false, one_mul]
          unfold slot
          rw [if_pos ⟨hmask ρ hρ', hdia⟩]
          exact ENat.natCast_toNat (fixed_finite (hmask ρ hρ') _)
        · simp only [hρ', hri, if_true, Bool.true_eq_false, and_false, if_false]
          unfold slot
          rw [if_pos ⟨hmask ρ hρ', hdia⟩]
          rw [show {b | key S M u b = kc S M u t r ∧ tpOf S M (P.rv ρ) b = τ} = ∅ from
            hinf ρ hρ' hri]
          simp
      · simp [hρ']
    have h2 : EC S M u (kc S M u t q) τ (kc S M u t r) =
        (⋃ ρ ∈ F, (fun b => (P.rv ρ, b)) '' E ρ).encard := by
      unfold EC
      congr 1
      ext ⟨a, b⟩
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image, Prod.mk.injEq, exists_prop]
      constructor
      · rintro ⟨ha, hb, hab⟩
        have hal : ¬ cs S M u (key S M u a) ≤ t := by
          rw [ha]
          exact (mem_Lk.mp (kc_mem q)).2
        have hX : a ∈ Xs S M u t :=
          Xs_of_edge hal (large_of_kc hb) (by rw [ha, hb, hab]; exact hE)
        obtain ⟨ρ, hri, rfl⟩ := P.exists_ind ((P.memX a).mpr hX)
        refine ⟨ρ, ?_, b, ⟨hb, hab⟩, rfl, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(P.rcl_eq_iff ρ q).mpr ha, hri⟩
      · rintro ⟨ρ, hρ, b', ⟨hb, hab⟩, rfl, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
        exact ⟨(P.rcl_eq_iff ρ q).mp hρ.1, hb, hab⟩
    rw [h1, h2, encard_biUnion_eq]
    · apply Finset.sum_congr rfl
      intro ρ _
      exact (Function.Injective.encard_image (fun b b' h => (Prod.mk.inj h).2) _).symm
    · intro ρ hρ ρ' hρ' hne
      rw [Set.disjoint_left]
      rintro _ ⟨b, -, rfl⟩ ⟨b', -, he⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hρ hρ'
      exact hne (P.ind_inj hρ.2 hρ'.2 (Prod.mk.inj he).1.symm)
  · -- a large edge class: the copy of a witness has a positive slot
    obtain ⟨a, ha, b, hka, hkb, hab⟩ := P.wit _ (kc_mem q) τ (kc S M u t r) hτ hE
    have hv : (none : Option (Fin P.nH × Fin P.nH)) ∈ P.V := Finset.mem_insert_self _ _
    obtain ⟨ρ, hri, hrv, -⟩ := P.exists_inf ha hv
    have hρq : P.rcl ρ = q := (P.rcl_eq_iff ρ q).mpr (by rw [hrv]; exact hka)
    apply top_le_iff.mp
    refine le_trans ?_ (Finset.single_le_sum (f := fun ρ => if P.rcl ρ = q then
      (if P.ri ρ then ⊤ else 1) * ((P.slot ρ τ r : ℕ) : ℕ∞) else 0) (fun _ _ => zero_le)
      (Finset.mem_univ ρ))
    show ⊤ ≤ if P.rcl ρ = q then (if P.ri ρ then ⊤ else 1) * ((P.slot ρ τ r : ℕ) : ℕ∞) else 0
    rw [if_pos hρq, hri, if_pos rfl, ENat.top_mul]
    unfold slot
    rw [if_pos ⟨hmask ρ hρq, hdia⟩, ENat.natCast_toNat (fixed_finite (hmask ρ hρq) _)]
    rw [Ne, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem, not_forall]
    exact ⟨b, fun h => h ⟨hkb, by rw [hrv]; exact hab⟩⟩
theorem total_ne_top_iff (q r : Fin (Lk S M u t).card) (τ : Ty S)
    (hτ : τ ∈ (kc S M u t q).2.2) (hdia : τ.dia = false) :
    P.node.total q τ r ≠ ⊤ ↔ EC S M u (kc S M u t q) τ (kc S M u t r) ≤ t := by
  rw [P.total_eq q r τ hτ hdia]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => ne_top_of_le_ne_top (ENat.coe_ne_top _) h⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

/-- The edge diagram is symmetric. -/
theorem EdC_symm {i j : Fin P.nR} (h : P.EdC i j) : P.EdC j i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h2, h1, Ne.symm h3, ?_, h5.symm⟩
  rw [EC_rev, tpOf_rev]
  exact h4

theorem ed_eq_some {i j : Fin P.nR} {τ : Ty S} :
    P.ed i j = some τ ↔ P.EdC i j ∧ tpOf S M (P.rv i) (P.rv j) = τ := by
  unfold ed
  split_ifs with h
  · simp [h]
  · simp [h]

theorem realized_iff (υ : UT S) : P.node.realized υ ↔ realizedOf M S υ := by
  constructor
  · rintro (⟨i, hi⟩ | ⟨ρ, hρ⟩)
    · exact ⟨P.hv i, hi⟩
    · refine ⟨P.rv ρ, ?_⟩
      rw [← hρ]
      exact (P.cut_rcl ρ).symm
  · rintro ⟨a, rfl⟩
    by_cases ha : cs S M u (key S M u a) ≤ t
    · obtain ⟨i, rfl⟩ := P.exists_hv ((P.memH a).mpr ha)
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨a', ha', hk⟩ := P.rep _ (key_mem_Lk ha)
      obtain ⟨ρ, -, hrv, -⟩ := P.exists_inf ha' (Finset.mem_insert_self _ _)
      refine Or.inr ⟨ρ, ?_⟩
      rw [show P.node.cut (P.node.rcl ρ) = utOf S M (P.rv ρ) from P.cut_rcl ρ, hrv]
      exact congrArg Prod.fst hk

theorem lt_pow_eight {t : ℕ} (ht : 2 ≤ t) : ¬ ((t ^ 8 : ℕ) : ℕ∞) ≤ t := by
  intro h
  have h' : t ^ 8 ≤ t := by exact_mod_cast h
  have h2 : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

/-- **The node of a final state passes the local checks.** -/
theorem node_OK [Nonempty A] (hS : S.WF) (hM : S.Holds M) (hu1 : ∀ a, 1 ≤ u a) (ht : 2 ≤ t) :
    P.node.OK where
  core_diag := by
    intro i
    show tpOf S M (P.hv i) (P.hv i) = Ty.diag (tpOf S M (P.hv i) (P.hv i)).s
    rw [tpOf_self]
    rfl
  core_off := by
    intro i j hij
    exact tpOf_dia_false M (fun h => hij (P.hv_inj h))
  core_rev := by
    intro i j
    exact (tpOf_rev M _ _).symm
  core_src := fun _ _ => rfl
  pat_off := by
    intro ρ i
    exact tpOf_dia_false M (P.rv_ne_hv ρ _)
  pat_src := by
    intro ρ i
    exact (P.cut_rcl ρ).symm
  pat_tgt := by
    intro ρ i
    show utOf S M (P.hv (perm (P.rvar ρ) i)) = utOf S M (P.hv i)
    exact congrArg Prod.fst (P.perm_key (P.rvar_mem ρ) i)
  slot_ok := by
    intro ρ τ r hpos
    change 0 < P.slot ρ τ r at hpos
    unfold slot at hpos
    split_ifs at hpos with hc
    · obtain ⟨hm, hdia⟩ := hc
      have hne : {b | key S M u b = kc S M u t r ∧ tpOf S M (P.rv ρ) b = τ}.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro he
        rw [he, Set.encard_empty] at hpos
        simp at hpos
      obtain ⟨b, hb, hbt⟩ := hne
      subst hbt
      refine ⟨by rw [P.cmask_rcl]; exact hm, ?_⟩
      have hab : P.rv ρ ≠ b := by
        intro h
        subst h
        simp [tpOf_self, Ty.diag_dia] at hdia
      rw [compat_iff, P.kc_rcl, ← hb]
      exact compatK_of_tp hab
    · exact absurd hpos (lt_irrefl 0)
  cls_inf := by
    intro q
    obtain ⟨a, ha, hk⟩ := P.rep _ (kc_mem q)
    obtain ⟨ρ, hri, hrv, -⟩ := P.exists_inf ha (Finset.mem_insert_self _ _)
    exact ⟨ρ, (P.rcl_eq_iff ρ q).mpr (by rw [hrv]; exact hk), hri⟩
  cls_unb := by
    intro q τ hτ
    obtain ⟨a, hk, -⟩ := exists_of_kc (M := M) (u := u) (t := t) q
    have hτ' : τ ∉ mask S M u a := by
      rw [show mask S M u a = (kc S M u t q).2.2 from congrArg (fun κ : Key S => κ.2.2) hk]
      exact hτ
    obtain ⟨h1, h2, h3, -⟩ := unb_props (hu1 a) hτ'
    refine ⟨h1, ?_, ?_⟩
    · rw [cut_eq, ← hk]
      exact h2
    · rw [csupp_eq, ← hk]
      exact h3
  rec_supp := by
    intro ρ τ
    rw [P.profR_eq, rprof_ne_zero, show P.node.csupp (P.node.rcl ρ) = supp S M (P.rv ρ) from
      P.csupp_rcl ρ, mem_supp]
  banks := by
    intro q τ r hq hr
    cases hdia : τ.dia
    · have hrdia : τ.rev.dia = false := by rw [Ty.rev_dia]; exact hdia
      rw [P.total_eq q r τ hq hdia, P.total_eq r q τ.rev hr hrdia, ← EC_rev]
    · have hrdia : τ.rev.dia = true := by rw [Ty.rev_dia]; exact hdia
      rw [P.total_dia hdia, P.total_dia hrdia]
  ediag_ind := by
    intro i j τ h
    obtain ⟨⟨h1, h2, h3, -, -⟩, -⟩ := P.ed_eq_some.mp h
    exact ⟨h1, h2, fun hij => h3 (hij ▸ rfl)⟩
  ediag_rev := by
    intro i j τ h
    obtain ⟨hc, rfl⟩ := P.ed_eq_some.mp h
    exact P.ed_eq_some.mpr ⟨P.EdC_symm hc, (tpOf_rev M _ _).symm⟩
  ediag_compat := by
    intro i j τ h
    obtain ⟨⟨-, -, h3, -, -⟩, rfl⟩ := P.ed_eq_some.mp h
    rw [compat_iff, show kc S M u t (P.node.rcl i) = key S M u (P.rv i) from P.kc_rcl i,
      show kc S M u t (P.node.rcl j) = key S M u (P.rv j) from P.kc_rcl j]
    exact compatK_of_tp h3
  ediag_bank := by
    intro i j τ h
    obtain ⟨⟨-, -, h3, h4, h5⟩, rfl⟩ := P.ed_eq_some.mp h
    have hdia := tpOf_dia_false (S := S) M h3
    have ki : kc S M u t (P.rcl i) = key S M u (P.rv i) := P.kc_rcl i
    have kj : kc S M u t (P.rcl j) = key S M u (P.rv j) := P.kc_rcl j
    rcases h5 with h5 | h5
    · left
      have hm : tpOf S M (P.rv i) (P.rv j) ∈ (kc S M u t (P.rcl i)).2.2 := by rw [ki]; exact h5
      refine ⟨hm, ?_⟩
      rw [P.total_ne_top_iff _ _ _ hm hdia, ki, kj]
      exact h4
    · right
      have hdia' : (tpOf S M (P.rv i) (P.rv j)).rev.dia = false := by
        rw [Ty.rev_dia]
        exact hdia
      have hm : (tpOf S M (P.rv i) (P.rv j)).rev ∈ (kc S M u t (P.rcl j)).2.2 := by
        rw [kj, tpOf_rev]
        exact h5
      refine ⟨hm, ?_⟩
      rw [P.total_ne_top_iff _ _ _ hm hdia', ki, kj, ← EC_rev]
      exact h4
  ediag_cons := by
    intro i hi τ hτ r
    change P.ri i = false at hi
    change τ ∈ (kc S M u t (P.rcl i)).2.2 at hτ
    have ki : kc S M u t (P.rcl i) = key S M u (P.rv i) := P.kc_rcl i
    apply Nat.cast_injective (R := ℕ∞)
    rw [fcard]
    cases hdia : τ.dia
    · by_cases hE : EC S M u (kc S M u t (P.rcl i)) τ (kc S M u t r) ≤ t
      · have htot : P.node.total (P.rcl i) τ r ≠ ⊤ := (P.total_ne_top_iff _ _ _ hτ hdia).mpr hE
        rw [if_pos htot]
        have hm : τ ∈ mask S M u (P.rv i) := by rw [ki] at hτ; exact hτ
        change _ = ((P.slot i τ r : ℕ) : ℕ∞)
        unfold slot
        rw [if_pos ⟨hm, hdia⟩, ENat.natCast_toNat (fixed_finite hm _)]
        have e1 : {j : Fin P.node.nR | P.node.rcl j = r ∧ P.node.ediag i j = some τ} =
            {j : Fin P.nR | P.ri j = false ∧
              (fun b => key S M u b = kc S M u t r ∧ tpOf S M (P.rv i) b = τ) (P.rv j)} := by
          ext j
          simp only [Set.mem_setOf_eq]
          change P.rcl j = r ∧ P.ed i j = some τ ↔ _
          rw [P.ed_eq_some, P.rcl_eq_iff]
          constructor
          · rintro ⟨hk, ⟨-, hj, -, -, -⟩, ht'⟩
            exact ⟨hj, hk, ht'⟩
          · rintro ⟨hj, hk, ht'⟩
            refine ⟨hk, ⟨hi, hj, ?_, ?_, Or.inl (by rw [ht']; exact hm)⟩, ht'⟩
            · intro he
              rw [← he, tpOf_self] at ht'
              rw [← ht'] at hdia
              exact absurd hdia (by simp [Ty.diag_dia])
            · rw [ht', ← ki, hk]
              exact hE
        rw [e1, P.card_ind (fun b => key S M u b = kc S M u t r ∧ tpOf S M (P.rv i) b = τ)]
        congr 1
        ext b
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · rintro ⟨hb, hbt⟩
          refine ⟨Xs_of_edge (large_of_kc hb) (P.rv_large i) ?_, hb, hbt⟩
          rw [hb, ← tpOf_rev, hbt, ← ki, ← EC_rev]
          exact hE
      · have htot : ¬ P.node.total (P.rcl i) τ r ≠ ⊤ := by
          rw [P.total_ne_top_iff _ _ _ hτ hdia]
          exact hE
        rw [if_neg htot, Nat.cast_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
        intro j hj
        change P.rcl j = r ∧ P.ed i j = some τ at hj
        obtain ⟨hk, hed⟩ := hj
        obtain ⟨⟨-, -, -, h4, -⟩, ht'⟩ := P.ed_eq_some.mp hed
        rw [P.rcl_eq_iff] at hk
        apply hE
        rw [ki, ← hk, ← ht']
        exact h4
    · have htot : P.node.total (P.rcl i) τ r ≠ ⊤ := by
        rw [P.total_dia hdia]
        exact ENat.zero_ne_top
      rw [if_pos htot]
      change _ = ((P.slot i τ r : ℕ) : ℕ∞)
      rw [P.slot_dia hdia, Nat.cast_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
      intro j hj
      change P.rcl j = r ∧ P.ed i j = some τ at hj
      obtain ⟨⟨-, -, h3, -, -⟩, ht'⟩ := P.ed_eq_some.mp hj.2
      have := tpOf_dia_false (S := S) M h3
      rw [ht', hdia] at this
      exact absurd this (by simp)
  dest_ok := by
    intro q τ hτ
    change τ ∉ (kc S M u t q).2.2 at hτ
    have hd := P.dest_ok _ (kc_mem q) τ hτ
    have hkd : kc S M u t (P.destI q τ) = P.dest (kc S M u t q) τ := by
      unfold destI
      rw [dif_neg hτ, kc_kidx]
    change P.node.compat q τ (P.destI q τ) ∧
      (τ.rev ∉ (kc S M u t (P.destI q τ)).2.2 ∨ P.node.total (P.destI q τ) τ.rev q = ⊤)
    rw [compat_iff, hkd]
    refine ⟨hd.2.1, ?_⟩
    by_cases hr : τ.rev ∈ (P.dest (kc S M u t q) τ).2.2
    · right
      rcases hd.2.2 with h | h
      · exact absurd hr h
      · have hdia : τ.rev.dia = false := by rw [Ty.rev_dia]; exact hd.2.1.1
        rw [P.total_eq _ _ _ (by rw [hkd]; exact hr) hdia, hkd, ← EC_rev, if_neg]
        intro hle
        exact lt_pow_eight ht (h.trans hle)
    · left
      exact hr
  dflt_ok := by
    intro q r
    exact P.dflt_ok _ (kc_mem q) _ (kc_mem r)
  nonempty := by
    obtain ⟨a⟩ := ‹Nonempty A›
    by_cases ha : cs S M u (key S M u a) ≤ t
    · left
      exact Finset.card_pos.mpr ⟨a, (P.memH a).mpr ha⟩
    · right
      obtain ⟨a', ha', -⟩ := P.rep _ (key_mem_Lk ha)
      obtain ⟨ρ, -⟩ := P.exists_inf ha' (Finset.mem_insert_self _ _)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) ρ.isLt
  base_core := by
    intro i
    have hlow : ∀ e ∈ S.lower, e.Holds S.ar M := fun e he => hM.1 e (List.mem_filter.mp he).1
    have hb := ((lower_holds_iff M hS).mp hlow).1 (P.hv i)
    have hfun : (fun τ => P.node.profH i τ ≠ 0) = (fun τ => prof S M (P.hv i) τ ≠ 0) := by
      funext τ
      exact propext (by rw [P.profH_eq]; exact rprof_ne_zero)
    show BaseOK S (utOf S M (P.hv i)) (fun τ => P.node.profH i τ ≠ 0)
    rw [hfun]
    exact hb
  base_rec := by
    intro ρ
    have hlow : ∀ e ∈ S.lower, e.Holds S.ar M := fun e he => hM.1 e (List.mem_filter.mp he).1
    have hb := ((lower_holds_iff M hS).mp hlow).1 (P.rv ρ)
    have hfun : (fun τ => P.node.profR ρ τ ≠ 0) = (fun τ => prof S M (P.rv ρ) τ ≠ 0) := by
      funext τ
      exact propext (by rw [P.profR_eq]; exact rprof_ne_zero)
    rw [hfun, show P.node.cut (P.node.rcl ρ) = utOf S M (P.rv ρ) from P.cut_rcl ρ]
    exact hb
  base_nul := by
    intro e he
    have hlow : ∀ e ∈ S.lower, e.Holds S.ar M := fun e he => hM.1 e (List.mem_filter.mp he).1
    have hn := ((lower_holds_iff M hS).mp hlow).2 e he
    refine (nulOK_congr he (hS.1 e he) ?_ ?_).mp hn
    · intro p hp
      show decide (M p []) = P.node.nulv p
      unfold Node.nulv
      rw [dif_pos hp]
    · intro υ
      exact (P.realized_iff υ).symm
  base_pres := by
    intro pb hpb
    have hN := mem_N0_nul hpb hS
    unfold Node.nulv
    rw [dif_pos hN]
    show decide (M pb.1 []) = pb.2
    have := hM.2 pb hpb
    cases hb : pb.2
    · rw [hb] at this
      simp only [Bool.false_eq_true, iff_false] at this
      simp [this]
    · rw [hb] at this
      simp only [iff_true] at this
      simp [this]
end Pre

end AlgUpper

end OpenProblems
