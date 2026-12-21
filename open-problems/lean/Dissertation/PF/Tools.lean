import Dissertation.PF.Compile

/-!
# Tools for positive formulas

Used by the interpretation engine of manuscript 012 (`SCL/Bounded/Interp.lean`).

* `blk k off v` is the block of `k` variables `off + k v, …, off + k v + k - 1` that stands for
  the variable `v` of an interpreted formula; `blks` concatenates blocks. Distinct variables have
  disjoint blocks, and every block variable is at least `off`.
* `exs`, `alls`, `conjs`: iterated `∃`, `∀` and `∧`, with their semantics.
* `closeAll ψ`: the universal closure of `ψ` over all its variables.
* `lfpF_congr`: a fixed point depends only on the free variables of its body outside the bound
  tuple. `lfpF_const`: a fixed point whose body does not mention its relation variable is the
  relation defined by the body. `sat_lfp_tmpl`: an `lfp`-headed formula whose body has no other
  free relation variable defines a fixed relation of its argument values.
-/

universe u

namespace Dissertation

namespace PF

/-! ### Simultaneous assignment -/

section UpdL

variable {A : Type u}

theorem updL_append : ∀ (s : ℕ → A) (l₁ l₂ : List ℕ) (t₁ t₂ : List A), t₁.length = l₁.length →
    updL s (l₁ ++ l₂) (t₁ ++ t₂) = updL (updL s l₁ t₁) l₂ t₂
  | _, [], _, [], _, _ => by simp
  | _, [], _, _ :: _, _, h => by simp at h
  | _, _ :: _, _, [], _, h => by simp at h
  | s, x :: l₁, l₂, a :: t₁, t₂, h => by
    simp only [List.cons_append, updL_cons_cons]
    exact updL_append _ l₁ l₂ t₁ t₂ (by simpa using h)

/-- With distinct variables, `s[x̄ := s'(x̄)]` agrees with `s'` on `x̄`. -/
theorem updL_map_self (s s' : ℕ → A) {xs : List ℕ} (hnd : xs.Nodup) {v : ℕ} (hv : v ∈ xs) :
    updL s xs (xs.map s') v = s' v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [updL_getElem s hnd (by simp) i hi]
  simp

end UpdL

/-! ### Blocks of variables -/

/-- The block of the variable `v`: the variables `off + k v + i` for `i < k`. -/
def blk (k off v : ℕ) : List ℕ := (List.range k).map fun i => off + k * v + i

/-- The blocks of a list of variables, concatenated. -/
def blks (k off : ℕ) (vs : List ℕ) : List ℕ := vs.flatMap (blk k off)

@[simp] theorem length_blk (k off v : ℕ) : (blk k off v).length = k := by simp [blk]

theorem mem_blk {k off v w : ℕ} : w ∈ blk k off v ↔ off + k * v ≤ w ∧ w < off + k * v + k := by
  simp only [blk, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨w - (off + k * v), by omega, by omega⟩

theorem off_le_of_mem_blk {k off v w : ℕ} (h : w ∈ blk k off v) : off ≤ w := by
  have := (mem_blk.1 h).1
  omega

theorem nodup_blk (k off v : ℕ) : (blk k off v).Nodup :=
  List.Nodup.map (fun i j (h : off + k * v + i = off + k * v + j) => by omega) List.nodup_range

theorem not_mem_blk_of_ne {k off v v' w : ℕ} (hk : 0 < k) (hv : v ≠ v') (h : w ∈ blk k off v) :
    w ∉ blk k off v' := by
  intro h'
  rw [mem_blk] at h h'
  rcases Nat.lt_or_gt_of_ne hv with hlt | hlt
  · have h2 := Nat.mul_le_mul_left k (show v + 1 ≤ v' by omega)
    rw [Nat.mul_succ] at h2
    omega
  · have h2 := Nat.mul_le_mul_left k (show v' + 1 ≤ v by omega)
    rw [Nat.mul_succ] at h2
    omega

theorem blks_nil (k off : ℕ) : blks k off [] = [] := rfl

theorem blks_cons (k off v : ℕ) (vs : List ℕ) :
    blks k off (v :: vs) = blk k off v ++ blks k off vs := by
  simp [blks]

theorem mem_blks {k off w : ℕ} {vs : List ℕ} : w ∈ blks k off vs ↔ ∃ v ∈ vs, w ∈ blk k off v := by
  simp [blks, List.mem_flatMap]

theorem off_le_of_mem_blks {k off w : ℕ} {vs : List ℕ} (h : w ∈ blks k off vs) : off ≤ w := by
  obtain ⟨v, -, hw⟩ := mem_blks.1 h
  exact off_le_of_mem_blk hw

@[simp] theorem length_blks (k off : ℕ) (vs : List ℕ) : (blks k off vs).length = k * vs.length := by
  induction vs with
  | nil => simp [blks]
  | cons v vs ih =>
    rw [blks_cons, List.length_append, ih, length_blk, List.length_cons, Nat.mul_succ]
    omega

theorem nodup_blks {k off : ℕ} (hk : 0 < k) : ∀ {vs : List ℕ}, vs.Nodup → (blks k off vs).Nodup
  | [], _ => by simp [blks]
  | v :: vs, h => by
    rw [List.nodup_cons] at h
    rw [blks_cons]
    refine List.Nodup.append (nodup_blk k off v) (nodup_blks hk h.2) ?_
    intro w hw hw'
    obtain ⟨v', hv', hw''⟩ := mem_blks.1 hw'
    exact not_mem_blk_of_ne hk (fun he => h.1 (by rw [he]; exact hv')) hw hw''

theorem map_blks {A : Type u} (s : ℕ → A) (k off : ℕ) (vs : List ℕ) :
    (blks k off vs).map s = (vs.map fun v => (blk k off v).map s).flatten := by
  induction vs with
  | nil => simp [blks]
  | cons v vs ih =>
    rw [blks_cons, List.map_append, ih]
    simp

section BlkUpd

variable {A : Type u}

theorem updL_blks_lt {k off p : ℕ} (s : ℕ → A) (xs : List ℕ) (t : List A) (hp : p < off) :
    updL s (blks k off xs) t p = s p :=
  updL_of_not_mem _ _ _ fun h => by
    have := off_le_of_mem_blks h
    omega

theorem updL_blk_lt {k off p : ℕ} (s : ℕ → A) (x : ℕ) (t : List A) (hp : p < off) :
    updL s (blk k off x) t p = s p :=
  updL_of_not_mem _ _ _ fun h => by
    have := off_le_of_mem_blk h
    omega

theorem map_blk_updL_blk {k off : ℕ} (s : ℕ → A) (x : ℕ) {t : List A} (ht : t.length = k) :
    (blk k off x).map (updL s (blk k off x) t) = t :=
  updL_map _ _ _ (nodup_blk k off x) (by rw [ht, length_blk])

theorem map_blk_updL_blk_of_ne {k off : ℕ} (hk : 0 < k) (s : ℕ → A) {x v : ℕ} (t : List A)
    (hvx : v ≠ x) : (blk k off v).map (updL s (blk k off x) t) = (blk k off v).map s := by
  apply List.map_congr_left
  intro w hw
  exact updL_of_not_mem _ _ _ (not_mem_blk_of_ne hk hvx hw)

theorem map_blk_updL_blks_of_not_mem {k off : ℕ} (hk : 0 < k) (s : ℕ → A) {xs : List ℕ}
    (t : List A) {v : ℕ} (hv : v ∉ xs) :
    (blk k off v).map (updL s (blks k off xs) t) = (blk k off v).map s := by
  apply List.map_congr_left
  intro w hw
  apply updL_of_not_mem
  intro hw'
  obtain ⟨v', hv', hwv'⟩ := mem_blks.1 hw'
  exact not_mem_blk_of_ne hk (fun he => hv (by rw [he]; exact hv')) hw hwv'

/-- Assigning a concatenation of chunks to the blocks of distinct variables puts the `i`-th chunk
on the block of the `i`-th variable. -/
theorem map_blk_updL_blks {k off : ℕ} (hk : 0 < k) (s : ℕ → A) :
    ∀ {xs : List ℕ} {ts : List (List A)} (_ : xs.Nodup) (hl : ts.length = xs.length)
      (_ : ∀ t ∈ ts, t.length = k) (i : ℕ) (hi : i < xs.length),
        (blk k off (xs[i]'hi)).map (updL s (blks k off xs) ts.flatten) =
          ts[i]'(by rw [hl]; exact hi)
  | [], _, _, _, _, i, hi => absurd hi (by simp)
  | x :: xs, [], _, h, _, _, _ => by simp at h
  | x :: xs, t :: ts, hnd, hl, hk', i, hi => by
    have hkt : t.length = (blk k off x).length := by rw [hk' t (by simp), length_blk]
    rw [blks_cons, List.flatten_cons, updL_append _ _ _ _ _ hkt]
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      have : (blk k off x).map (updL (updL s (blk k off x) t) (blks k off xs) ts.flatten) =
          (blk k off x).map (updL s (blk k off x) t) :=
        map_blk_updL_blks_of_not_mem hk _ _ hnd.1
      rw [this]
      exact map_blk_updL_blk s x (hk' t (by simp))
    | succ j =>
      simp only [List.getElem_cons_succ]
      exact map_blk_updL_blks hk _ hnd.2 (by simpa using hl)
        (fun t' ht' => hk' t' (by simp [ht'])) j (by simpa using hi)

end BlkUpd

/-! ### Chunks -/

/-- A list cut into chunks of a fixed positive length is cut uniquely. -/
theorem chunks_unique {A : Type u} {k : ℕ} (hk : 0 < k) : ∀ {ts ts' : List (List A)},
    (∀ t ∈ ts, t.length = k) → (∀ t ∈ ts', t.length = k) → ts.flatten = ts'.flatten → ts = ts'
  | [], [], _, _, _ => rfl
  | [], t' :: ts', _, h', h => by
    have := congrArg List.length h
    simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append,
      h' t' (by simp)] at this
    omega
  | t :: ts, [], h, _, h'' => by
    have := congrArg List.length h''
    simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append,
      h t (by simp)] at this
    omega
  | t :: ts, t' :: ts', h, h', hf => by
    simp only [List.flatten_cons] at hf
    obtain ⟨h1, h2⟩ := List.append_inj hf (by rw [h t (by simp), h' t' (by simp)])
    rw [h1, chunks_unique hk (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) h2]

namespace Fml

variable {τ : Vocab}

/-! ### Iterated quantifiers and conjunctions -/

/-- `∃ v₁ … ∃ vₙ φ`. -/
def exs (vs : List ℕ) (φ : Fml τ) : Fml τ := vs.foldr ex φ

/-- `∀ v₁ … ∀ vₙ φ`. -/
def alls (vs : List ℕ) (φ : Fml τ) : Fml τ := vs.foldr all φ

/-- `φ₁ ∧ … ∧ φₙ`. -/
def conjs (l : List (Fml τ)) : Fml τ := l.foldr and tt

/-- The universal closure: `∀` over every variable below a bound of the variables. -/
def closeAll (φ : Fml τ) : Fml τ := alls (List.range (φ.vars.sum + 1)) φ

section Sem

variable {A : Type u} (I : τ.Interp A) (ρ : ℕ → List A → Prop)

theorem sat_exs : ∀ (vs : List ℕ) (φ : Fml τ) (s : ℕ → A),
    (exs vs φ).Sat I ρ s ↔ ∃ t : List A, t.length = vs.length ∧ φ.Sat I ρ (updL s vs t)
  | [], φ, s => by
    constructor
    · intro h
      exact ⟨[], rfl, by simpa [exs] using h⟩
    · rintro ⟨t, ht, h⟩
      have : t = [] := List.eq_nil_of_length_eq_zero (by simpa using ht)
      subst this
      simpa [exs] using h
  | v :: vs, φ, s => by
    show (∃ a, (exs vs φ).Sat I ρ (Function.update s v a)) ↔ _
    constructor
    · rintro ⟨a, h⟩
      obtain ⟨t, ht, h'⟩ := (sat_exs vs φ _).1 h
      exact ⟨a :: t, by simp [ht], by simpa using h'⟩
    · rintro ⟨t, ht, h⟩
      cases t with
      | nil => simp at ht
      | cons a t => exact ⟨a, (sat_exs vs φ _).2 ⟨t, by simpa using ht, by simpa using h⟩⟩

theorem sat_alls : ∀ (vs : List ℕ) (φ : Fml τ) (s : ℕ → A),
    (alls vs φ).Sat I ρ s ↔ ∀ t : List A, t.length = vs.length → φ.Sat I ρ (updL s vs t)
  | [], φ, s => by
    constructor
    · intro h t ht
      have : t = [] := List.eq_nil_of_length_eq_zero (by simpa using ht)
      subst this
      simpa [alls] using h
    · intro h
      simpa [alls] using h [] rfl
  | v :: vs, φ, s => by
    show (∀ a, (alls vs φ).Sat I ρ (Function.update s v a)) ↔ _
    constructor
    · intro h t ht
      cases t with
      | nil => simp at ht
      | cons a t => simpa using (sat_alls vs φ _).1 (h a) t (by simpa using ht)
    · intro h a
      exact (sat_alls vs φ _).2 fun t ht => by simpa using h (a :: t) (by simp [ht])

theorem sat_conjs (s : ℕ → A) : ∀ l : List (Fml τ), (conjs l).Sat I ρ s ↔ ∀ φ ∈ l, φ.Sat I ρ s
  | [] => by simp [conjs, Sat]
  | φ :: l => by
    show φ.Sat I ρ s ∧ (conjs l).Sat I ρ s ↔ _
    rw [sat_conjs s l]
    simp

theorem fv_alls : ∀ (vs : List ℕ) (φ : Fml τ), (alls vs φ).fv = φ.fv \ {v | v ∈ vs}
  | [], φ => by simp [alls]
  | v :: vs, φ => by
    show (alls vs φ).fv \ {v} = _
    rw [fv_alls vs φ]
    ext w
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, List.mem_cons]
    tauto

theorem fv_closeAll (φ : Fml τ) : (closeAll φ).fv = ∅ := by
  rw [closeAll, fv_alls]
  ext v
  simp only [Set.mem_diff, Set.mem_setOf_eq, List.mem_range, Set.mem_empty_iff_false, iff_false,
    not_and, not_not]
  intro hv
  exact Nat.lt_succ_of_le (le_sum_of_mem' (mem_vars_of_mem_fv hv))

/-- The universal closure holds iff the formula holds under every assignment. -/
theorem sat_closeAll (φ : Fml τ) (s : ℕ → A) :
    (closeAll φ).Sat I ρ s ↔ ∀ s' : ℕ → A, φ.Sat I ρ s' := by
  rw [closeAll, sat_alls]
  constructor
  · intro h s'
    have h' := h ((List.range (φ.vars.sum + 1)).map s') (by simp)
    refine (sat_congr I φ (fun v hv => ?_) fun _ _ => rfl).1 h'
    exact updL_map_self s s' List.nodup_range
      (List.mem_range.2 (Nat.lt_succ_of_le (le_sum_of_mem' (mem_vars_of_mem_fv hv))))
  · intro h t _
    exact h _

/-! ### Fixed points -/

theorem lfpF_congr {X : ℕ} {xs : List ℕ} {φ : Fml τ} {ρ ρ' : ℕ → List A → Prop} {s s' : ℕ → A}
    (hs : ∀ v ∈ φ.fv, v ∉ xs → s v = s' v) (hρ : ∀ Y ∈ φ.frv, Y ≠ X → ρ Y = ρ' Y) (t : List A) :
    lfpF I X xs φ ρ s t ↔ lfpF I X xs φ ρ' s' t := by
  unfold lfpF
  refine forall_congr' fun P => imp_congr_left (forall_congr' fun t' => forall_congr' fun ht => ?_)
  refine imp_congr_left (sat_congr I φ (fun y hy => ?_) fun Y hY => ?_)
  · by_cases hyx : y ∈ xs
    · exact updL_indep _ _ xs t' ht hyx
    · rw [updL_of_not_mem _ xs t' hyx, updL_of_not_mem _ xs t' hyx]
      exact hs y hy hyx
  · by_cases hYX : Y = X
    · subst hYX
      simp
    · simp only [Function.update_of_ne hYX]
      exact hρ Y hY hYX

/-- **A degenerate fixed point** (the body does not mention the relation variable) is the relation
defined by the body. -/
theorem lfpF_const {X : ℕ} {xs : List ℕ} {φ : Fml τ} {ρ : ℕ → List A → Prop} {s : ℕ → A}
    (hX : X ∉ φ.frv) (t : List A) :
    lfpF I X xs φ ρ s t ↔ t.length = xs.length ∧ φ.Sat I ρ (updL s xs t) := by
  rw [lfpF_iff]
  refine and_congr_right fun _ => sat_congr I φ (fun _ _ => rfl) fun Y hY => ?_
  rw [Function.update_of_ne (fun h => hX (by rw [← h]; exact hY))]

/-- **An `lfp`-headed template**: if the body mentions no relation variable but its own, the
formula at the argument variables `as` defines a fixed relation of the values `s(as)`, as long as
the free variables of the body outside the bound tuple keep their values. -/
theorem sat_lfp_tmpl {X : ℕ} {xs : List ℕ} {φ : Fml τ} (hφ : ∀ Y ∈ φ.frv, Y = X) (as : List ℕ)
    {ρ : ℕ → List A → Prop} {s s₀ : ℕ → A} (hs : ∀ v ∈ φ.fv, v ∉ xs → s v = s₀ v) :
    (lfp X xs φ as).Sat I ρ s ↔ lfpF I X xs φ (fun _ _ => False) s₀ (as.map s) :=
  lfpF_congr I hs (fun Y hY hYX => absurd (hφ Y hY) hYX) _

end Sem

/-! ### Well-formedness -/

theorem wf_exs (Γ : ℕ → Option ℕ) : ∀ (vs : List ℕ) (φ : Fml τ), (exs vs φ).WF Γ ↔ φ.WF Γ
  | [], _ => Iff.rfl
  | _ :: vs, φ => wf_exs Γ vs φ

theorem wf_alls (Γ : ℕ → Option ℕ) : ∀ (vs : List ℕ) (φ : Fml τ), (alls vs φ).WF Γ ↔ φ.WF Γ
  | [], _ => Iff.rfl
  | _ :: vs, φ => wf_alls Γ vs φ

theorem wf_conjs (Γ : ℕ → Option ℕ) : ∀ (l : List (Fml τ)), (∀ φ ∈ l, φ.WF Γ) → (conjs l).WF Γ
  | [], _ => trivial
  | φ :: l, h => ⟨h φ (by simp), wf_conjs Γ l fun ψ hψ => h ψ (by simp [hψ])⟩

theorem wf_closeAll (Γ : ℕ → Option ℕ) (φ : Fml τ) : (closeAll φ).WF Γ ↔ φ.WF Γ :=
  wf_alls Γ _ φ

end Fml

end PF

end Dissertation
