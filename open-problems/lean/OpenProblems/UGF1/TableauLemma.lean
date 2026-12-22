import OpenProblems.UGF1.TableauSem

/-!
# 005: the succinct tableau encoding (Lemma `int:lem:tableau`): the structures and (i)–(iii)

**The structures `C_w`** (`leafT`). On the domain `Bool`, `G` holds exactly at the address
tuples of the ordered pair `(false, true)`, and `I` holds at the address tuples with time zero
and a cell `i < 2^m` whose input bit is `1`. As a symbolic structure (`Sym2`), every atom of `G`
is a truth constant and every atom of `I` is a truth constant or the input variable of its
position (`leafT_leaf`): the last assertion of Lemma `int:lem:tableau`.

**(ii) and (iii)** (`expands_alpha`, `expands_beta`). An accepting tableau `lab` of the system
gives the expansion `expI` of `C_w`, in which the label symbol of `lab (t, i)` holds at the
address `(t, i)`; it satisfies the closure and the constraints (a)–(d). For `β_m`, the pair
`(false, true)` is active.

**(i)** (`not_sat_both`). In a model of `α_m ∧ β_m` the active pair `(z, o)` of `β_m` and the
closure make every address guarded (`all_guarded`). Reading the unique label at each address
gives an accepting tableau of each system (`accepts_of_sat`), on the same input `w` read from
`I` at time zero. So both systems accept `w`, which the premise of (i) excludes.

The premise of (i) is that no input of length `2^m` has accepting tableaux of both systems; in
005 this follows from the disjointness of `L₀` and `L₁` and the choice of `r`. Part (i) holds for all
`m` and `r`; (ii) and (iii) use `m < r` (the delimiter cell `2^m` lies in the tableau).
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml

namespace UGF1

open scoped Classical

/-! ### The structures `C_w` -/

/-- The input position of an address tuple: its cell bits `0, …, m - 1`. -/
def posOf (r m : ℕ) (t : Fin (4 * r + 2) → Bool) : Fin m → Bool :=
  fun j => if h : 2 + r + j.1 < 4 * r + 2 then t ⟨2 + r + j.1, h⟩ else false

/-- **The structures `C_w`** of Lemma `int:lem:tableau`, as a symbolic structure with the input
positions `Fin m → Bool` as variables. -/
noncomputable def leafT (M0 M1 : WSys) (r m : ℕ) : Sym2 (TV M0 M1 r) (Fin m → Bool) :=
  fun R t =>
    if R = .G then (if ∃ A, t = adr r false true A then PL.top else PL.bot)
    else if R = .I then
      (if ∃ A, t = adr r false true A ∧ (∀ j : Fin r, tm r A j = false) ∧
          (∀ j : Fin r, m ≤ j.1 → cl r A j = false)
        then PL.var (posOf r m t) else PL.bot)
    else PL.bot

variable {M0 M1 : WSys} {r m : ℕ}

/-- Every atom of `C_w` is a truth constant or an input variable. -/
theorem leafT_leaf (R : TSym M0.Lab M1.Lab) (t : Fin (4 * r + 2) → Bool) :
    (leafT M0 M1 r m R t).Leaf := by
  unfold leafT
  split_ifs <;> trivial

theorem leafT_G (v : (Fin m → Bool) → Prop) (t : Fin (4 * r + 2) → Bool) :
    (leafT M0 M1 r m).at v .G t ↔ ∃ A, t = adr r false true A := by
  by_cases h : ∃ A, t = adr r false true A
  · simp [Sym2.at, leafT, h, PL.eval]
  · simp [Sym2.at, leafT, h, PL.eval]

theorem tm_cl_of_adr {X : Type*} {z o : X} (hzo : z ≠ o) {A A' : ℕ → Bool}
    (h : adr r z o A = adr r z o A') : tm r A = tm r A' ∧ cl r A = cl r A' := by
  have e := adr_inj hzo h
  exact ⟨funext fun j => e j.1 (by omega), funext fun j => e (r + j.1) (by omega)⟩

theorem posOf_adr (hm : m < r) (A : ℕ → Bool) :
    posOf r m (adr r false true A) = lowOf m (cl r A) := by
  funext j
  have h1 : 2 + r + j.1 < 4 * r + 2 := by omega
  have h2 : j.1 < r := by omega
  have hx := encV_x (r := r) false true A (b := r + j.1) (by omega)
  simp only [posOf, h1, dite_true, adr, lowOf, h2, cl]
  rw [show 2 + r + j.1 = 2 + (r + j.1) by omega, hx]
  cases A (r + j.1) <;> rfl

theorem leafT_I (hm : m < r) (v : (Fin m → Bool) → Prop) (A : ℕ → Bool) :
    (leafT M0 M1 r m).at v .I (adr r false true A) ↔
      ((∀ j : Fin r, tm r A j = false) ∧ (∀ j : Fin r, m ≤ j.1 → cl r A j = false)) ∧
        v (lowOf m (cl r A)) := by
  have hc : (∃ A', adr r false true A = adr r false true A' ∧ (∀ j : Fin r, tm r A' j = false) ∧
      (∀ j : Fin r, m ≤ j.1 → cl r A' j = false)) ↔
      ((∀ j : Fin r, tm r A j = false) ∧ (∀ j : Fin r, m ≤ j.1 → cl r A j = false)) := by
    constructor
    · rintro ⟨A', he, h1, h2⟩
      obtain ⟨et, ec⟩ := tm_cl_of_adr (by decide) he
      rw [et, ec]
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨A, rfl, h1, h2⟩
  have e : (leafT M0 M1 r m) .I (adr r false true A) =
      if ∃ A', adr r false true A = adr r false true A' ∧ (∀ j : Fin r, tm r A' j = false) ∧
          (∀ j : Fin r, m ≤ j.1 → cl r A' j = false)
        then PL.var (posOf r m (adr r false true A)) else PL.bot := by
    simp [leafT]
  simp only [Sym2.at]
  rw [e]
  by_cases h : (∀ j : Fin r, tm r A j = false) ∧ (∀ j : Fin r, m ≤ j.1 → cl r A j = false)
  · rw [ite_cond_eq_true _ _ (eq_true (hc.2 h))]
    simp only [PL.eval, posOf_adr hm]
    exact ⟨fun hv => ⟨h, hv⟩, fun hv => hv.2⟩
  · rw [ite_cond_eq_false _ _ (eq_false fun h' => h (hc.1 h'))]
    simp only [PL.eval, false_iff]
    exact fun h' => h h'.1

/-! ### (ii) and (iii): expansions from accepting tableaux -/

/-- The expansion of `C` by a tableau `lab` of the system `M` with label symbols `T`. -/
noncomputable def expI (C : (TV M0 M1 r).Interp Bool) (M : WSys)
    (T : M.Lab → TSym M0.Lab M1.Lab) (lab : (Fin r → Bool) → (Fin r → Bool) → M.Lab) :
    (TV M0 M1 r).Interp Bool := fun R t =>
  if R = .G ∨ R = .I then C R t
  else ∃ A, t = adr r false true A ∧ T (lab (tm r A) (cl r A)) = R

theorem expI_G (C : (TV M0 M1 r).Interp Bool) (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab)
    (lab : (Fin r → Bool) → (Fin r → Bool) → M.Lab) : expI C M T lab .G = C .G := by
  funext t
  simp [expI]

theorem expI_I (C : (TV M0 M1 r).Interp Bool) (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab)
    (lab : (Fin r → Bool) → (Fin r → Bool) → M.Lab) : expI C M T lab .I = C .I := by
  funext t
  simp [expI]

theorem expI_T (C : (TV M0 M1 r).Interp Bool) (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab)
    (hT : ∀ a, T a ≠ .G ∧ T a ≠ .I) (hTi : Function.Injective T)
    (lab : (Fin r → Bool) → (Fin r → Bool) → M.Lab) (a : M.Lab) (A : ℕ → Bool) :
    expI C M T lab (T a) (adr r false true A) ↔ lab (tm r A) (cl r A) = a := by
  have hn : ¬ (T a = .G ∨ T a = .I) := fun h => h.elim (hT a).1 (hT a).2
  simp only [expI, hn, if_false]
  constructor
  · rintro ⟨A', he, hl⟩
    obtain ⟨et, ec⟩ := tm_cl_of_adr (by decide) he
    rw [et, ec]
    exact hTi hl
  · intro h
    exact ⟨A, rfl, by rw [h]⟩

/-- The kind of a cell does not depend on `I(v̄)` outside the input region. -/
theorem clsOf_ib {m r : ℕ} {i : Fin r → Bool} (h : ¬ ∀ j : Fin r, m ≤ j.1 → i j = false)
    (ib ib' : Bool) : clsOf m i ib = clsOf m i ib' := by
  simp only [clsOf, ite_cond_eq_false _ _ (eq_false h)]

section Expand

variable (hm : m < r) {w : (Fin m → Bool) → Bool} (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab)
  (hT : ∀ a, T a ≠ .G ∧ T a ≠ .I) (hTi : Function.Injective T)
  (lab : (Fin r → Bool) → (Fin r → Bool) → M.Lab)

include hm hT hTi in
/-- The expansion by an accepting tableau satisfies the closure and the constraints. -/
theorem sat_sysF_expI (hinit : ∀ i, M.init (cellCls m w i) (lab (fun _ => false) i))
    (hwin : ∀ t t', succO t = some t' → ∀ i,
      M.win ((predO i).map (lab t)) (lab t i) ((succO i).map (lab t)) (lab t' i))
    (hacc : M.acc (lab (fun _ => true) (fun _ => false))) (s : ℕ → Bool) :
    Sat (expI ((leafT M0 M1 r m).at fun p => w p = true) M T lab) (sysF M T m) s := by
  set C := (leafT M0 M1 r m).at fun p => w p = true with hC
  set I0 := expI C M T lab with hI0
  have hG : ∀ (z o : Bool) (A : ℕ → Bool), I0 .G (adr r z o A) → z = false ∧ o = true := by
    intro z o A h
    rw [hI0, expI_G, hC, leafT_G] at h
    obtain ⟨A', hA'⟩ := h
    exact adr_pair hA'
  have hlab : ∀ a A, I0 (T a) (adr r false true A) ↔ lab (tm r A) (cl r A) = a :=
    fun a A => expI_T C M T hT hTi lab a A
  -- the address-level form of each universal constraint
  have intro : ∀ κ : TF M0 M1 r, (∀ (s' : ℕ → Bool) (A : ℕ → Bool),
      Enc r s' false true A → Sat I0 κ s') → Sat I0 (univF κ) s := by
    intro κ h
    refine univF_intro fun s' z o A hzo hE hg => ?_
    obtain ⟨rfl, rfl⟩ := hG z o A hg
    exact h s' A hE
  have hft : (false : Bool) ≠ true := by decide
  refine ⟨intro _ fun s' A hE => ?_, intro _ fun s' A hE => ?_, intro _ fun s' A hE => ?_,
    intro _ fun s' A hE => ?_, intro _ fun s' A hE => ?_⟩
  · -- the closure
    simp only [sat_cj, List.mem_map, List.mem_range]
    rintro φ ⟨b, -, rfl⟩
    rw [sat_atomD hE, hI0, expI_G, hC, leafT_G]
    exact ⟨_, rfl⟩
  · -- (a)
    rw [sat_oneF hE]
    refine ⟨⟨lab (tm r A) (cl r A), (hlab _ A).2 rfl⟩, fun a a' haa' h => haa' ?_⟩
    rw [← (hlab a A).1 h.1, ← (hlab a' A).1 h.2]
  · -- (b)
    rw [sat_initF hE]
    intro c h0 hc
    rw [sat_allT hE hft] at h0
    rw [sat_clsF hE hft] at hc
    have htm : tm r A = fun _ => false := funext h0
    refine ⟨lab (tm r A) (cl r A), ?_, (hlab _ A).2 rfl⟩
    rw [← hc, htm]
    have e : clsOf m (cl r A) (decide (I0 .I (adr r false true A))) = cellCls m w (cl r A) := by
      rw [cellCls_eq]
      by_cases hlow : ∀ j : Fin r, m ≤ j.1 → cl r A j = false
      · congr 1
        rw [hI0, expI_I, hC, leafT_I hm]
        simp only [eq_true h0, eq_true hlow, and_self, true_and]
        simp
      · exact clsOf_ib hlow _ _
    rw [e]
    exact hinit (cl r A)
  · -- (c)
    rw [sat_stepF]
    intro c hc P hP S hS
    rw [sat_winF hE]
    intro h1 h2 h3
    rw [sat_caseT hE hft hc] at h1
    set t' := flipTo ⟨c, hc⟩ (tm r A) with ht'
    have hsucc := succO_of h1
    refine ⟨((predO (cl r A)).map (lab (tm r A)), lab (tm r A) (cl r A),
      (succO (cl r A)).map (lab (tm r A)), lab t' (cl r A)), ?_, ?_, (hlab _ A).2 rfl, ?_, ?_⟩
    · simp only [winList, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hwin _ _ hsucc _
    · cases P with
      | none =>
        rw [sat_nbF_none]
        have h2' := (sat_allC hE hft false).1 h2
        rw [predO_eq_none h2']
        rfl
      | some c' =>
        have hc' := mem_optCases hP c' rfl
        rw [sat_nbF_some hE]
        have h2' := (sat_caseP hE hft hc').1 h2
        rw [predO_of h2']
        refine ⟨_, rfl, (hlab _ _).2 ?_⟩
        rw [tm_flipC, cl_flipC hc']
    · cases S with
      | none =>
        rw [sat_nbF_none]
        have h3' := (sat_allC hE hft true).1 h3
        rw [succO_eq_none h3']
        rfl
      | some c' =>
        have hc' := mem_optCases hS c' rfl
        rw [sat_nbF_some hE]
        have h3' := (sat_caseS hE hft hc').1 h3
        rw [succO_of h3']
        refine ⟨_, rfl, (hlab _ _).2 ?_⟩
        rw [tm_flipC, cl_flipC hc']
    · refine (hlab _ _).2 ?_
      rw [tm_flipT hc, cl_flipT hc]
  · -- (d)
    rw [sat_accF hE]
    intro h1 h2
    rw [sat_allT hE hft] at h1
    rw [sat_allC hE hft] at h2
    have htm : tm r A = fun _ => true := funext h1
    have hcl : cl r A = fun _ => false := funext h2
    refine ⟨lab (tm r A) (cl r A), ?_, (hlab _ A).2 rfl⟩
    rw [htm, hcl]
    exact hacc

end Expand

/-- The common symbols `G` and `I`. -/
def commonT (M0 M1 : WSys) : Set (TSym M0.Lab M1.Lab) := {TSym.G, TSym.I}

/-- **(ii)** of Lemma `int:lem:tableau`: if the first system accepts `w`, then `C_w` has an
expansion satisfying `α_m`. -/
theorem expands_alpha (hm : m < r) {w : (Fin m → Bool) → Bool} (h : Accepts M0 r m w) :
    Expands (commonT M0 M1) ((leafT M0 M1 r m).at fun p => w p = true) (alphaT M0 M1 r m) := by
  obtain ⟨lab, hinit, hwin, hacc⟩ := h
  refine ⟨expI _ M0 TSym.T0 lab, fun R hR => ?_, fun _ => false,
    sat_sysF_expI hm M0 TSym.T0 (fun a => ⟨by simp, by simp⟩)
      (fun a b h => by simpa using h) lab hinit hwin hacc _⟩
  rcases hR with rfl | rfl
  · exact expI_G _ _ _ _
  · exact expI_I _ _ _ _

/-- **(iii)** of Lemma `int:lem:tableau`: if the second system accepts `w`, then `C_w` has an
expansion satisfying `β_m`. -/
theorem expands_beta (hm : m < r) {w : (Fin m → Bool) → Bool} (h : Accepts M1 r m w) :
    Expands (commonT M0 M1) ((leafT M0 M1 r m).at fun p => w p = true) (betaT M0 M1 r m) := by
  obtain ⟨lab, hinit, hwin, hacc⟩ := h
  refine ⟨expI _ M1 TSym.T1 lab, fun R hR => ?_, fun _ => false,
    sat_sysF_expI hm M1 TSym.T1 (fun a => ⟨by simp, by simp⟩)
      (fun a b h => by simpa using h) lab hinit hwin hacc _, ?_⟩
  · rcases hR with rfl | rfl
    · exact expI_G _ _ _ _
    · exact expI_I _ _ _ _
  · -- the pair `(false, true)` is active
    have hE := enc_upd (s := fun _ => false) (enc_encV (r := r) false true fun _ => false)
    refine ⟨encV r false true fun _ => false, (sat_atom0 hE .G).2 ?_, sat_addrF hE (by decide)⟩
    rw [expI_G, leafT_G]
    exact ⟨_, rfl⟩

/-! ### (i): a joint model gives accepting tableaux of both systems -/

section Joint

variable {X : Type u} {I : (TV M0 M1 r).Interp X} {s : ℕ → X} {z o : X}

/-- The closure makes every address guarded for an active pair. -/
theorem all_guarded (hcl : Sat I (closF : TF M0 M1 r) s) (hzo : z ≠ o) {A0 : ℕ → Bool}
    (h0 : I .G (adr r z o A0)) : ∀ A, I .G (adr r z o A) := by
  have step : ∀ A, I .G (adr r z o A) → ∀ b < 2 * r, I .G (adr r z o (flipA A (flipBit b))) := by
    intro A hA b hb
    have h := univF_elim hcl hzo hA
    have hE := enc_upd (s := s) (enc_encV (r := r) z o A)
    rw [sat_cj] at h
    exact (sat_atomD hE _ _).1 (h _ (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩))
  have key : ∀ n, ∀ A, (∀ b, n ≤ b → b < 2 * r → A b = A0 b) → I .G (adr r z o A) := by
    intro n
    induction n with
    | zero =>
      intro A hA
      rw [adr_congr fun b hb => hA b (Nat.zero_le b) hb]
      exact h0
    | succ n ih =>
      intro A hA
      by_cases hn : n < 2 * r ∧ A n ≠ A0 n
      · have h1 : I .G (adr r z o (flipA A (flipBit n))) := by
          refine ih _ fun b hb hb2 => ?_
          by_cases e : b = n
          · subst e
            simp only [flipA, flipBit, decide_true]
            cases hA' : A b <;> cases hA0 : A0 b <;> simp_all
          · simp only [flipA, flipBit, e, decide_false, Bool.xor_false]
            exact hA b (by omega) hb2
        have h2 := step _ h1 n hn.1
        rwa [adr_congr fun b _ => flipA_flipBit A n b] at h2
      · refine ih A fun b hb hb2 => ?_
        by_cases e : b = n
        · subst e
          by_contra hne
          exact hn ⟨hb2, hne⟩
        · exact hA b (by omega) hb2
  exact fun A => key (2 * r) A fun b hb hb2 => absurd hb2 (by omega)

/-- The cell of an input position. -/
def cellOf {m r : ℕ} (p : Fin m → Bool) : Fin r → Bool :=
  fun j => if h : j.1 < m then p ⟨j.1, h⟩ else false

theorem cellOf_lowOf {i : Fin r → Bool} (h : ∀ j : Fin r, m ≤ j.1 → i j = false) :
    cellOf (r := r) (lowOf m i) = i := by
  funext j
  by_cases hj : j.1 < m
  · simp [cellOf, lowOf, hj, show j.1 < r from j.2]
  · simp only [cellOf, hj, dite_false]
    exact (h j (by omega)).symm

/-- The input read from `I` at time zero for the pair `(z, o)`. -/
noncomputable def wOf (r m : ℕ) (I : (TV M0 M1 r).Interp X) (z o : X) :
    (Fin m → Bool) → Bool :=
  fun p => decide (I .I (adr r z o (encA (r := r) (fun _ => false) (cellOf p))))

theorem adr_encA (A : ℕ → Bool) : adr r z o (encA (tm r A) (cl r A)) = adr r z o A :=
  adr_congr (encA_tm_cl A)

/-- **Reading a tableau.** If the closure and the constraints of a system hold and every address
of the pair `(z, o)` is guarded, the unique labels form an accepting tableau on the input read
from `I` at time zero. -/
theorem accepts_of_sat (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab)
    (hsys : Sat I (sysF M T m : TF M0 M1 r) s) (hzo : z ≠ o) (hG : ∀ A, I .G (adr r z o A)) :
    Accepts M r m (wOf r m I z o) := by
  obtain ⟨-, hone, hinit, hstep, hacc⟩ := hsys
  -- the constraints at an address
  have at_ : ∀ {κ : TF M0 M1 r}, Sat I (univF κ) s → ∀ A,
      Sat I κ (upd (Finset.range (4 * r + 2)) (encV r z o A) s) :=
    fun h A => univF_elim h hzo (hG A)
  have hE : ∀ A, Enc r (upd (Finset.range (4 * r + 2)) (encV r z o A) s) z o A :=
    fun A => enc_upd (enc_encV z o A)
  have ex1 : ∀ t i : Fin r → Bool, ∃ a, I (T a) (adr r z o (encA t i)) := fun t i =>
    ((sat_oneF (hE _) M T).1 (at_ hone _)).1
  let lab : (Fin r → Bool) → (Fin r → Bool) → M.Lab := fun t i => (ex1 t i).choose
  have hlab : ∀ a A, I (T a) (adr r z o A) ↔ lab (tm r A) (cl r A) = a := by
    intro a A
    have h1 := ((sat_oneF (hE (encA (tm r A) (cl r A))) M T).1 (at_ hone _)).2
    have h2 : I (T (lab (tm r A) (cl r A))) (adr r z o (encA (tm r A) (cl r A))) :=
      (ex1 (tm r A) (cl r A)).choose_spec
    rw [adr_encA] at h1 h2
    constructor
    · intro ha
      by_contra hne
      exact h1 _ _ hne ⟨h2, ha⟩
    · intro e
      rw [← e]
      exact h2
  have hft := hzo
  refine ⟨lab, fun i => ?_, fun t t' ht i => ?_, ?_⟩
  · -- the first row
    set A := encA (fun _ => false) i with hA
    have h := (sat_initF (hE A) M T m).1 (at_ hinit A)
    set c := clsOf m (cl r A) (decide (I .I (adr r z o A))) with hc
    obtain ⟨a, ha, haA⟩ := h c ((sat_allT (hE A) hzo false).2 fun j => by
      rw [hA, tm_encA]) ((sat_clsF (hE A) hzo m c).2 rfl)
    have e1 : lab (fun _ => false) i = a := by
      have := (hlab a A).1 haA
      rwa [hA, tm_encA, cl_encA] at this
    have e2 : c = cellCls m (wOf r m I z o) i := by
      rw [hc, cellCls_eq, hA, cl_encA]
      by_cases hlow : ∀ j : Fin r, m ≤ j.1 → i j = false
      · congr 1
        simp only [wOf, cellOf_lowOf hlow]
      · exact clsOf_ib hlow _ _
    rw [e1, ← e2]
    exact ha
  · -- the windows
    obtain ⟨c, hc, rfl⟩ := succO_some ht
    set A := encA t i with hA
    have htA : tm r A = t := tm_encA t i
    have hiA : cl r A = i := cl_encA t i
    have hst := (sat_stepF M T).1 (at_ hstep A)
    -- the cases of the neighbours
    obtain ⟨P, hP, hPc, hPx⟩ : ∃ P ∈ optCases r,
        Sat I (casePO P : TF M0 M1 r) (upd (Finset.range (4 * r + 2)) (encV r z o A) s) ∧
        ∀ o' : Option M.Lab,
          Sat I (nbF M T P o' : TF M0 M1 r) (upd (Finset.range (4 * r + 2)) (encV r z o A) s) →
            o' = (predO i).map (lab t) := by
      rcases predO_cases i with ⟨h0, hp⟩ | ⟨c', hc', hp⟩
      · refine ⟨none, List.mem_cons_self .., (sat_allC (hE A) hzo false).2 ?_, fun o' h => ?_⟩
        · rw [hiA]
          exact h0
        · rw [hp]
          exact (sat_nbF_none M T o').1 h
      · refine ⟨some c'.1, List.mem_cons_of_mem _ (List.mem_map.2 ⟨c'.1, List.mem_range.2 c'.2,
          rfl⟩), (sat_caseP (hE A) hzo c'.2).2 (by rw [hiA]; exact hc'), fun o' h => ?_⟩
        obtain ⟨a, rfl, ha⟩ := (sat_nbF_some (hE A) M T c'.1 o').1 h
        rw [hp]
        have := (hlab a _).1 ha
        rw [tm_flipC, cl_flipC c'.2, htA, hiA] at this
        rw [← this]
        rfl
    obtain ⟨S, hS, hSc, hSx⟩ : ∃ S ∈ optCases r,
        Sat I (caseSO S : TF M0 M1 r) (upd (Finset.range (4 * r + 2)) (encV r z o A) s) ∧
        ∀ o' : Option M.Lab,
          Sat I (nbF M T S o' : TF M0 M1 r) (upd (Finset.range (4 * r + 2)) (encV r z o A) s) →
            o' = (succO i).map (lab t) := by
      rcases succO_cases i with ⟨h0, hp⟩ | ⟨c', hc', hp⟩
      · refine ⟨none, List.mem_cons_self .., (sat_allC (hE A) hzo true).2 ?_, fun o' h => ?_⟩
        · rw [hiA]
          exact h0
        · rw [hp]
          exact (sat_nbF_none M T o').1 h
      · refine ⟨some c'.1, List.mem_cons_of_mem _ (List.mem_map.2 ⟨c'.1, List.mem_range.2 c'.2,
          rfl⟩), (sat_caseS (hE A) hzo c'.2).2 (by rw [hiA]; exact hc'), fun o' h => ?_⟩
        obtain ⟨a, rfl, ha⟩ := (sat_nbF_some (hE A) M T c'.1 o').1 h
        rw [hp]
        have := (hlab a _).1 ha
        rw [tm_flipC, cl_flipC c'.2, htA, hiA] at this
        rw [← this]
        rfl
    have hw := (sat_winF (hE A) M T c.1 P S).1 (hst c.1 c.2 P hP S hS)
      ((sat_caseT (hE A) hzo c.2).2 (by rw [htA]; exact hc)) hPc hSc
    obtain ⟨x, hx, k1, k2, k3, k4⟩ := hw
    simp only [winList, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have e1 := hPx _ k1
    have e3 := hSx _ k3
    have e2 : x.2.1 = lab t i := by
      have := (hlab _ A).1 k2
      rw [htA, hiA] at this
      exact this.symm
    have e4 : x.2.2.2 = lab (flipTo c t) i := by
      have := (hlab _ _).1 k4
      rw [tm_flipT c.2, cl_flipT c.2, htA, hiA] at this
      exact this.symm
    rw [← e1, ← e2, ← e3, ← e4]
    exact hx
  · -- acceptance
    set A := encA (fun _ => true) (fun _ => false) with hA
    obtain ⟨a, ha, haA⟩ := (sat_accF (hE A) M T).1 (at_ hacc A)
      ((sat_allT (hE A) hzo true).2 fun j => by rw [hA, tm_encA])
      ((sat_allC (hE A) hzo false).2 fun j => by rw [hA, cl_encA])
    have := (hlab a A).1 haA
    rw [hA, tm_encA, cl_encA] at this
    rw [this]
    exact ha

/-- **(i)** of Lemma `int:lem:tableau`: if no input of length `2^m` has accepting tableaux of
both systems, then `α_m ∧ β_m` has no model. -/
theorem not_sat_both (hdis : ∀ w, ¬ (Accepts M0 r m w ∧ Accepts M1 r m w))
    (X : Type u) (I : (TV M0 M1 r).Interp X) (s : ℕ → X) :
    ¬ (Sat I (alphaT M0 M1 r m) s ∧ Sat I (betaT M0 M1 r m) s) := by
  rintro ⟨ha, hb1, hb2⟩
  obtain ⟨t, hg, hadr⟩ := hb2
  obtain ⟨hzo, hE⟩ := addr_enc hadr
  have h0 := (sat_atom0 hE .G).1 hg
  have hG := all_guarded ha.1 hzo h0
  exact hdis _ ⟨accepts_of_sat M0 TSym.T0 ha hzo hG, accepts_of_sat M1 TSym.T1 hb1 hzo hG⟩

end Joint

end UGF1

end OpenProblems
