import OpenProblems.AlgLower.Fm

/-!
# 001, lower bound: operators, predicate arities and size of compiled systems

Subsection "Compilation into the algebra" of 001. The compiled term `out sys` of a system:
* uses only the operators of `GRA(s, E, ¬, C, ∩, ∃)` (`uses_out`); in fact it does not use `C`;
* if no context of the system has more than `N` variables, mentions only relation symbols of
  arity at most `N` (`predArityLe_out`), provided the symbols of `σ` that occur have arity at
  most `N`, which is automatic for scoped formulas;
* has size at most `600 · Σ |φ| + 7` when every context has at most five variables (`size_out`).
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA GRA.Term

/-- Every relation symbol occurring in `T` has arity at most `n`. -/
def PredArityLe {τ : Vocab} (n : ℕ) : Term τ → Prop
  | .atom R => τ.arity R ≤ n
  | .diag => True
  | .swap T => PredArityLe n T
  | .eq T => PredArityLe n T
  | .subst T => PredArityLe n T
  | .neg T => PredArityLe n T
  | .join S T => PredArityLe n S ∧ PredArityLe n T
  | .proj T => PredArityLe n T
  | .cyl S T => PredArityLe n S ∧ PredArityLe n T
  | .inter S T => PredArityLe n S ∧ PredArityLe n T
  | .test S T => PredArityLe n S ∧ PredArityLe n T

variable {σ : Vocab}

/-! ### Operators -/

section Uses

theorem algOps_s : Alg.algOps .s := Or.inl rfl
theorem algOps_E : Alg.algOps .E := Or.inr (Or.inl rfl)
theorem algOps_neg : Alg.algOps .neg := Or.inr (Or.inr (Or.inl rfl))
theorem algOps_inter : Alg.algOps .inter := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
theorem algOps_ex : Alg.algOps .ex := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem uses_top {X : Term (ext σ)} (hX : X.Uses Alg.algOps) : (Alg.top X).Uses Alg.algOps :=
  Alg.uses_union algOps_neg algOps_inter hX ⟨algOps_neg, hX⟩

theorem uses_baseTerm (b : Base σ) : b.term.Uses Alg.algOps := by
  cases b with
  | rel R => trivial
  | srel R => exact ⟨algOps_s, trivial⟩
  | eqv j => exact ⟨algOps_E, uses_top trivial⟩

theorem uses_chainT (b : Base σ) (i : ℕ) : (chainT b i).Uses Alg.algOps := by
  unfold chainT
  split_ifs
  · exact uses_baseTerm b
  · exact ⟨algOps_s, trivial⟩

theorem uses_liftT (b : Base σ) (i n : ℕ) : (liftT b i n).Uses Alg.algOps := by
  cases n with
  | zero => exact uses_chainT b i
  | succ n => trivial

theorem uses_liftEqs {P T : Term (ext σ)} (hP : P.Uses Alg.algOps) (hT : T.Uses Alg.algOps) :
    ∀ E ∈ liftEqs P T, E.Uses Alg.algOps := by
  intro E hE
  simp only [liftEqs, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl
  · exact Alg.uses_eqn algOps_neg algOps_inter algOps_ex ⟨algOps_ex, hP⟩ hT
  · exact Alg.uses_eqn algOps_neg algOps_inter algOps_ex hT
      ⟨algOps_neg, algOps_ex, algOps_neg, hP⟩

theorem uses_chainDefs (b : Base σ) : ∀ i, ∀ E ∈ chainDefs b i, E.Uses Alg.algOps
  | 0 => by simp [chainDefs]
  | i + 1 => by
      intro E hE
      simp only [chainDefs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact uses_chainDefs b i E hE
      · split_ifs at hE
        · exact uses_liftEqs (P := atom (ESym.lc b i 1)) trivial (uses_chainT b i) E hE
        · simp at hE

theorem uses_towerDefs (b : Base σ) (i : ℕ) : ∀ n, ∀ E ∈ towerDefs b i n, E.Uses Alg.algOps
  | 0 => by simp [towerDefs]
  | n + 1 => by
      intro E hE
      simp only [towerDefs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact uses_towerDefs b i n E hE
      · exact uses_liftEqs (P := atom (ESym.lc b i (n + 1))) trivial (uses_liftT b i n) E hE

theorem uses_compile : ∀ (k : ℕ) (φ : Fm σ), (compile k φ).Uses Alg.algOps
  | k, .atom b i => uses_liftT b (i + 1) (k - 1 - i)
  | _, .tt => uses_top trivial
  | k, .neg φ => ⟨algOps_neg, uses_compile k φ⟩
  | k, .and φ ψ => ⟨algOps_inter, uses_compile k φ, uses_compile k ψ⟩
  | k, .ex φ => ⟨algOps_ex, uses_compile (k + 1) φ⟩
  | k, .swp φ => ⟨algOps_s, uses_compile k φ⟩

theorem uses_defs : ∀ (k : ℕ) (φ : Fm σ), ∀ E ∈ defs k φ, E.Uses Alg.algOps
  | k, .atom b i, E, hE => by
      simp only [defs, atomDefs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact uses_chainDefs b _ E hE
      · exact uses_towerDefs b _ _ E hE
  | _, .tt, E, hE => by simp [defs] at hE
  | k, .neg φ, E, hE => uses_defs k φ E hE
  | k, .and φ ψ, E, hE => by
      simp only [defs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact uses_defs k φ E hE
      · exact uses_defs k ψ E hE
  | k, .ex φ, E, hE => uses_defs (k + 1) φ E hE
  | k, .swp φ, E, hE => uses_defs k φ E hE

theorem uses_conjT : ∀ (Ts : List (Term (ext σ))), (∀ T ∈ Ts, T.Uses Alg.algOps) →
    (conjT Ts).Uses Alg.algOps
  | [], _ => uses_top trivial
  | T :: Ts, h => ⟨algOps_inter, h T (by simp), uses_conjT Ts fun T' hT' => h T' (by simp [hT'])⟩

/-- **The compiled term of a system is a term of `GRA(s, E, ¬, C, ∩, ∃)`.** -/
theorem uses_out (sys : List (Fm σ)) : (out sys).Uses Alg.algOps := by
  apply uses_conjT
  intro T hT
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hT
  rcases hT with ⟨φ, -, rfl⟩ | ⟨φ, -, hE⟩
  · exact uses_compile 0 φ
  · exact uses_defs 0 φ T hE

end Uses

/-! ### Predicate arities -/

section Arity

variable {N : ℕ}

theorem predArityLe_top {X : Term (ext σ)} (hX : PredArityLe N X) :
    PredArityLe N (Alg.top X) := by
  simp only [Alg.top, Alg.union, PredArityLe]
  exact ⟨hX, hX⟩

theorem predArityLe_allN {X : Term (ext σ)} (hX : PredArityLe N X) (n : ℕ) :
    PredArityLe N (Alg.allN n X) := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    show PredArityLe N (Term.all^[n + 1] X)
    rw [Function.iterate_succ_apply']
    simp only [Term.all, PredArityLe]
    exact ih

theorem predArityLe_baseTerm {b : Base σ} (hb : b.ar ≤ N) : PredArityLe N b.term := by
  cases b with
  | rel R => exact hb
  | srel R => exact hb
  | eqv j => exact predArityLe_top hb

theorem predArityLe_chainT {b : Base σ} {i : ℕ} (hb : b.ar ≤ N) (hi : i ≤ N) :
    PredArityLe N (chainT b i) := by
  unfold chainT
  split_ifs
  · exact predArityLe_baseTerm hb
  · show i - 1 + 1 ≤ N
    omega

theorem predArityLe_liftT {b : Base σ} {i n : ℕ} (hb : b.ar ≤ N) (hi : i + n ≤ N) :
    PredArityLe N (liftT b i n) := by
  cases n with
  | zero => exact predArityLe_chainT hb (by omega)
  | succ n => exact hi

theorem predArityLe_liftEqs {P T : Term (ext σ)} (hP : PredArityLe N P) (hT : PredArityLe N T) :
    ∀ E ∈ liftEqs P T, PredArityLe N E := by
  have hU : ∀ X Y : Term (ext σ), PredArityLe N X → PredArityLe N Y →
      PredArityLe N (Alg.eqn X Y) := by
    intro X Y hX hY
    apply predArityLe_allN
    simp only [Alg.union, PredArityLe]
    exact ⟨⟨hX, hY⟩, hX, hY⟩
  intro E hE
  simp only [liftEqs, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl
  · exact hU _ _ hP hT
  · exact hU _ _ hT hP

theorem predArityLe_chainDefs {b : Base σ} (hb : b.ar ≤ N) :
    ∀ i, i ≤ N → ∀ E ∈ chainDefs b i, PredArityLe N E
  | 0, _ => by simp [chainDefs]
  | i + 1, hi => by
      intro E hE
      simp only [chainDefs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact predArityLe_chainDefs hb i (by omega) E hE
      · split_ifs at hE
        · exact predArityLe_liftEqs (P := atom (ESym.lc b i 1)) (show i + 1 ≤ N by omega)
            (predArityLe_chainT hb (by omega)) E hE
        · simp at hE

theorem predArityLe_towerDefs {b : Base σ} (hb : b.ar ≤ N) {i : ℕ} :
    ∀ n, i + n ≤ N → ∀ E ∈ towerDefs b i n, PredArityLe N E
  | 0, _ => by simp [towerDefs]
  | n + 1, hn => by
      intro E hE
      simp only [towerDefs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact predArityLe_towerDefs hb n (by omega) E hE
      · exact predArityLe_liftEqs (P := atom (ESym.lc b i (n + 1)))
          (show i + (n + 1) ≤ N by omega)
          (predArityLe_liftT hb (by omega)) E hE

theorem predArityLe_compile : ∀ (k : ℕ) (φ : Fm σ), φ.Scoped N k → PredArityLe N (compile k φ)
  | k, .atom b i, h => by
      obtain ⟨-, hbi, hik, hkN⟩ := h
      exact predArityLe_liftT (by omega) (by omega)
  | k, .tt, h => predArityLe_top (show k ≤ N from h)
  | k, .neg φ, h => predArityLe_compile k φ h
  | k, .and φ ψ, h => ⟨predArityLe_compile k φ h.1, predArityLe_compile k ψ h.2⟩
  | k, .ex φ, h => predArityLe_compile (k + 1) φ h
  | k, .swp φ, h => predArityLe_compile k φ h.2

theorem predArityLe_defs : ∀ (k : ℕ) (φ : Fm σ), φ.Scoped N k → ∀ E ∈ defs k φ, PredArityLe N E
  | k, .atom b i, h, E, hE => by
      obtain ⟨-, hbi, hik, hkN⟩ := h
      simp only [defs, atomDefs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact predArityLe_chainDefs (by omega) _ (by omega) E hE
      · exact predArityLe_towerDefs (by omega) _ (by omega) E hE
  | _, .tt, _, E, hE => by simp [defs] at hE
  | k, .neg φ, h, E, hE => predArityLe_defs k φ h E hE
  | k, .and φ ψ, h, E, hE => by
      simp only [defs, List.mem_append] at hE
      rcases hE with hE | hE
      · exact predArityLe_defs k φ h.1 E hE
      · exact predArityLe_defs k ψ h.2 E hE
  | k, .ex φ, h, E, hE => predArityLe_defs (k + 1) φ h E hE
  | k, .swp φ, h, E, hE => predArityLe_defs k φ h.2 E hE

theorem predArityLe_conjT : ∀ (Ts : List (Term (ext σ))), (∀ T ∈ Ts, PredArityLe N T) →
    PredArityLe N (conjT Ts)
  | [], _ => predArityLe_top (show 0 ≤ N by omega)
  | T :: Ts, h => ⟨h T (by simp), predArityLe_conjT Ts fun T' hT' => h T' (by simp [hT'])⟩

/-- **Predicate arities.** If no context of the system has more than `N` variables, every relation
symbol of the compiled term has arity at most `N`. -/
theorem predArityLe_out {sys : List (Fm σ)} (hs : ∀ φ ∈ sys, φ.Scoped N 0) :
    PredArityLe N (out sys) := by
  apply predArityLe_conjT
  intro T hT
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hT
  rcases hT with ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, hE⟩
  · exact predArityLe_compile 0 φ (hs φ hφ)
  · exact predArityLe_defs 0 φ (hs φ hφ) T hE

end Arity

/-! ### Size -/

section Size

theorem size_allN (n : ℕ) (X : Term (ext σ)) : (Alg.allN n X).size = X.size + 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Term.all^[n + 1] X).size = _
    rw [Function.iterate_succ_apply']
    change (Alg.allN n X).size + 3 = _
    rw [ih]; omega

theorem size_eqn (T S : Term (ext σ)) :
    (Alg.eqn T S).size = 2 * (T.size + S.size) + 8 + 3 * T.arity := by
  unfold Alg.eqn
  rw [size_allN]
  simp only [Alg.union, size]
  omega

theorem size_baseTerm (b : Base σ) : b.term.size ≤ 8 := by
  cases b <;> simp [Base.term, Alg.top, Alg.union, size]

theorem size_chainT (b : Base σ) (i : ℕ) : (chainT b i).size ≤ 8 := by
  unfold chainT
  split_ifs
  · exact size_baseTerm b
  · simp [size]

theorem size_liftT (b : Base σ) (i n : ℕ) : (liftT b i n).size ≤ 8 := by
  cases n with
  | zero => exact size_chainT b i
  | succ n => simp [liftT, size]

theorem size_topT (k : ℕ) : (topT k : Term (ext σ)).size = 7 := rfl

theorem size_liftEqs {P T : Term (ext σ)} (hP : P.size = 1) (hT : T.size ≤ 8)
    (ha : T.arity ≤ 5) (hPa : P.arity = T.arity + 1) : ∀ E ∈ liftEqs P T, E.size ≤ 50 := by
  intro E hE
  simp only [liftEqs, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl
  · rw [size_eqn]
    have : (proj P).arity = T.arity := by show P.arity - 1 = T.arity; omega
    rw [this]
    simp only [size, hP]
    omega
  · rw [size_eqn]
    simp only [Term.all, size, hP]
    omega

theorem length_liftEqs (P T : Term (ext σ)) : (liftEqs P T).length = 2 := rfl

theorem chainDefs_bound {b : Base σ} (hb : b.OK) :
    ∀ i, i ≤ 5 → (chainDefs b i).length ≤ 2 * i ∧ ∀ E ∈ chainDefs b i, E.size ≤ 50
  | 0, _ => by simp [chainDefs]
  | i + 1, hi => by
      obtain ⟨h1, h2⟩ := chainDefs_bound hb i (by omega)
      simp only [chainDefs]
      split_ifs with hbi
      · refine ⟨by simp [length_liftEqs]; omega, ?_⟩
        intro E hE
        simp only [List.mem_append] at hE
        rcases hE with hE | hE
        · exact h2 E hE
        · exact size_liftEqs rfl (size_chainT b i) (by rw [arity_chainT hb hbi]; omega)
            (by rw [arity_chainT hb hbi]; rfl) E hE
      · simp only [List.append_nil]
        exact ⟨by omega, h2⟩

theorem towerDefs_bound {b : Base σ} (hb : b.OK) {i : ℕ} (hi : b.ar ≤ i) :
    ∀ n, i + n ≤ 5 → (towerDefs b i n).length = 2 * n ∧ ∀ E ∈ towerDefs b i n, E.size ≤ 50
  | 0, _ => by simp [towerDefs]
  | n + 1, hn => by
      obtain ⟨h1, h2⟩ := towerDefs_bound hb hi n (by omega)
      simp only [towerDefs, List.length_append, length_liftEqs, h1]
      refine ⟨by omega, ?_⟩
      intro E hE
      simp only [List.mem_append] at hE
      rcases hE with hE | hE
      · exact h2 E hE
      · exact size_liftEqs rfl (size_liftT b i n) (by rw [arity_liftT hb hi]; omega)
          (by rw [arity_liftT hb hi]; rfl) E hE

/-- The number of atoms of a formula. -/
def Fm.atoms : Fm σ → ℕ
  | .atom _ _ => 1
  | .tt => 0
  | .neg φ => φ.atoms
  | .and φ ψ => φ.atoms + ψ.atoms
  | .ex φ => φ.atoms
  | .swp φ => φ.atoms

theorem Fm.atoms_le_size : ∀ φ : Fm σ, φ.atoms ≤ φ.size
  | .atom _ _ => Nat.le_refl _
  | .tt => Nat.zero_le _
  | .neg φ => by have := atoms_le_size φ; simp [atoms, size]; omega
  | .and φ ψ => by
      have := atoms_le_size φ; have := atoms_le_size ψ; simp [atoms, size]; omega
  | .ex φ => by have := atoms_le_size φ; simp [atoms, size]; omega
  | .swp φ => by have := atoms_le_size φ; simp [atoms, size]; omega

theorem defs_bound : ∀ (k : ℕ) (φ : Fm σ), φ.Scoped 5 k →
    (defs k φ).length ≤ 10 * φ.atoms ∧ ∀ E ∈ defs k φ, E.size ≤ 50
  | k, .atom b i, h => by
      obtain ⟨hb, hbi, hik, hk⟩ := h
      obtain ⟨c1, c2⟩ := chainDefs_bound hb (i + 1) (by omega)
      obtain ⟨t1, t2⟩ := towerDefs_bound hb hbi (k - 1 - i) (by omega)
      simp only [defs, atomDefs, List.length_append, Fm.atoms, List.mem_append]
      refine ⟨by omega, ?_⟩
      rintro E (hE | hE)
      · exact c2 E hE
      · exact t2 E hE
  | _, .tt, _ => by simp [defs, Fm.atoms]
  | _, .neg φ, h => defs_bound _ φ h
  | k, .and φ ψ, h => by
      obtain ⟨a1, a2⟩ := defs_bound k φ h.1
      obtain ⟨b1, b2⟩ := defs_bound k ψ h.2
      simp only [defs, List.length_append, Fm.atoms, List.mem_append]
      refine ⟨by omega, ?_⟩
      rintro E (hE | hE)
      · exact a2 E hE
      · exact b2 E hE
  | k, .ex φ, h => defs_bound (k + 1) φ h
  | k, .swp φ, h => defs_bound k φ h.2

theorem size_compile : ∀ (k : ℕ) (φ : Fm σ), (compile k φ).size ≤ 8 * φ.size
  | k, .atom b i => by have := size_liftT b (i + 1) (k - 1 - i); simp only [Fm.size]; exact this
  | k, .tt => by simp only [compile, size_topT, Fm.size]; omega
  | k, .neg φ => by have := size_compile k φ; simp only [compile, size, Fm.size]; omega
  | k, .and φ ψ => by
      have := size_compile k φ; have := size_compile k ψ
      simp only [compile, size, Fm.size]; omega
  | k, .ex φ => by have := size_compile (k + 1) φ; simp only [compile, size, Fm.size]; omega
  | k, .swp φ => by have := size_compile k φ; simp only [compile, size, Fm.size]; omega

theorem size_conjT : ∀ (Ts : List (Term (ext σ))),
    (conjT Ts).size = (Ts.map Term.size).sum + Ts.length + 7
  | [] => rfl
  | T :: Ts => by
      simp only [conjT, size, size_conjT Ts, List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem sum_le_of_le {l : List (Term (ext σ))} {c : ℕ} (h : ∀ E ∈ l, E.size ≤ c) :
    (l.map Term.size).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons E l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h E (by simp)
    have h2 := ih fun E' hE' => h E' (by simp [hE'])
    rw [Nat.mul_succ]
    omega

/-- **Size.** If every context of the system has at most five variables, the compiled term has
size at most `600 · Σ |φ| + 7`. -/
theorem size_out {sys : List (Fm σ)} (hs : ∀ φ ∈ sys, φ.Scoped 5 0) :
    (out sys).size ≤ 600 * (sys.map Fm.size).sum + 7 := by
  unfold out
  rw [size_conjT]
  simp only [List.map_append, List.sum_append, List.length_append, List.length_map]
  induction sys with
  | nil => simp
  | cons φ sys ih =>
    have hφ := hs φ (by simp)
    have ih' := ih fun ψ hψ => hs ψ (by simp [hψ])
    obtain ⟨d1, d2⟩ := defs_bound 0 φ hφ
    have d3 := sum_le_of_le d2
    have c1 := size_compile 0 φ
    have a1 := Fm.atoms_le_size φ
    have a2 := Fm.one_le_size φ
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, List.length_cons, List.length_append, List.map_map] at ih' ⊢
    have : 50 * (defs 0 φ).length ≤ 500 * φ.size := by
      have := Nat.mul_le_mul_left 50 d1
      omega
    simp only [Function.comp_def] at ih' ⊢
    omega

end Size

end AlgLower

end OpenProblems
