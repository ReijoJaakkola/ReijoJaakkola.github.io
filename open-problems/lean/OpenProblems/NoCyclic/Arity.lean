import OpenProblems.NoCyclic.Upper

/-!
# 002: binary arity declarations

002 (`GRA-Without-Cyclic-Permutation`), Section "The upper bound", paragraph "Binary arity
declarations": the bound also applies when leaf arities are written in binary. The size of a small
model then depends only on the number `n = T.size` of syntax nodes.

Following the manuscript, every occurrence of a symbol of arity `h > B = 2n + 2` is replaced by a
fresh symbol of arity `K = n + 2`, deleting its first `h - K` coordinates (`shrink`). The deleted
coordinates survive in fixed blocks of every tuple (`ins` inserts them back): the operators act on
trailing coordinates only, and there are fewer than `K` of them (`shrink_inv`, `ins_append`).

* `holds_shrink`: the reduced term, read in the slices of the input relations at given deleted
  blocks, defines the original relation with the blocks inserted.
* `exists_ins`: every tuple of the original arity arises by inserting blocks into a tuple of the
  reduced arity.
* `shrink_of_holds`: a model of the term gives a model of the reduced term on the same domain.
* `holds_of_shrink`: on a domain with two distinct elements, a model of the reduced term gives a
  model of the term on the same domain. The deleted blocks of different occurrences are chosen as
  distinct tuples over the two elements; this is possible because their length exceeds `n`.
* `upper_bound_nodes`: every satisfiable term of `G(e, s, I, ¬, J, ∃)` has a model with at most
  `2 ^ (2 ^ 59 * (T.size + 5) ^ 16)` elements. A model with one element is already small;
  otherwise the reduced term is conjoined with `∃∃¬e` (`twoT`), which states that the domain has
  at least two elements, and the explicit-arity bound is applied to the conjunction.
* `upper_bound_binLen`: the same bound in terms of the length `binLen T` of the term with binary
  arities.
-/

namespace OpenProblems

open Dissertation GRA

namespace NoCyclic

open Term

variable {τ : Vocab}

/-! ### The reduced term -/

/-- The symbols of the reduced term: the symbols of small arity, and a fresh symbol for each
occurrence `o` of a symbol `R` of large arity. -/
inductive BSym (τ : Vocab) : Type
  | small (R : τ.Sym)
  | big (o : ℕ) (R : τ.Sym)

/-- The arities of the symbols of the reduced term: fresh symbols have arity `K`. -/
def BSym.ar (K : ℕ) : BSym τ → ℕ
  | .small R => τ.arity R
  | .big _ _ => K

/-- The vocabulary of the reduced term. -/
def bvoc (τ : Vocab) (K : ℕ) : Vocab := ⟨BSym τ, BSym.ar K⟩

/-- The reduced term: an occurrence of a symbol `R` of arity above `B` becomes a fresh symbol of
arity `K`, indexed by the offset `k` of the occurrence; the right operand of a binary operator has
the offsets after those of the left operand. -/
def shrink (K B : ℕ) : ℕ → Term τ → Term (bvoc τ K)
  | k, atom R => if τ.arity R ≤ B then atom (BSym.small R) else atom (BSym.big k R)
  | _, diag => diag
  | k, swap T => swap (shrink K B k T)
  | k, eq T => eq (shrink K B k T)
  | k, subst T => subst (shrink K B k T)
  | k, neg T => neg (shrink K B k T)
  | k, join S T => join (shrink K B k S) (shrink K B (k + S.size) T)
  | k, proj T => proj (shrink K B k T)
  | k, cyl S T => cyl (shrink K B k S) (shrink K B (k + S.size) T)
  | k, inter S T => inter (shrink K B k S) (shrink K B (k + S.size) T)
  | k, test S T => test (shrink K B k S) (shrink K B (k + S.size) T)

/-- The total number of deleted coordinates. -/
def dlen (K B : ℕ) : Term τ → ℕ
  | atom R => if τ.arity R ≤ B then 0 else τ.arity R - K
  | diag => 0
  | swap T => dlen K B T
  | eq T => dlen K B T
  | subst T => dlen K B T
  | neg T => dlen K B T
  | join S T => dlen K B S + dlen K B T
  | proj T => dlen K B T
  | cyl S T => dlen K B S + dlen K B T
  | inter S T => dlen K B S + dlen K B T
  | test S T => dlen K B S + dlen K B T

/-- The position, in a tuple of the reduced term, after which no deleted block is inserted. (The
values for operators outside `G(e, s, I, ¬, J, ∃)` are not used.) -/
def cutPt (K B : ℕ) : ℕ → Term τ → ℕ
  | _, atom _ => 0
  | _, diag => 0
  | k, swap T => cutPt K B k T
  | _, eq _ => 0
  | k, subst T => cutPt K B k T
  | k, neg T => cutPt K B k T
  | k, join S T =>
      if dlen K B T = 0 then cutPt K B k S
      else (shrink K B k S).arity + cutPt K B (k + S.size) T
  | k, proj T => cutPt K B k T
  | _, cyl _ _ => 0
  | _, inter _ _ => 0
  | _, test _ _ => 0

/-- Insert the deleted blocks `P k R` into a tuple of the reduced term. (The values for operators
outside `G(e, s, I, ¬, J, ∃)` are not used.) -/
def ins (K B : ℕ) {A : Type} (P : ℕ → τ.Sym → List A) : ℕ → Term τ → List A → List A
  | k, atom R, l => if τ.arity R ≤ B then l else P k R ++ l
  | _, diag, l => l
  | k, swap T, l => ins K B P k T l
  | _, eq _, l => l
  | k, subst T, l => ins K B P k T l
  | k, neg T, l => ins K B P k T l
  | k, join S T, l =>
      ins K B P k S (l.take (shrink K B k S).arity) ++
        ins K B P (k + S.size) T (l.drop (shrink K B k S).arity)
  | k, proj T, l => ins K B P k T l
  | _, cyl _ _, l => l
  | _, inter _ _, l => l
  | _, test _ _, l => l

/-- The deleted blocks have the right lengths. -/
def Fits (K B : ℕ) {A : Type} (P : ℕ → τ.Sym → List A) : ℕ → Term τ → Prop
  | k, atom R => B < τ.arity R → (P k R).length + K = τ.arity R
  | _, diag => True
  | k, swap T => Fits K B P k T
  | _, eq _ => True
  | k, subst T => Fits K B P k T
  | k, neg T => Fits K B P k T
  | k, join S T => Fits K B P k S ∧ Fits K B P (k + S.size) T
  | k, proj T => Fits K B P k T
  | _, cyl _ _ => True
  | _, inter _ _ => True
  | _, test _ _ => True

/-- `J` interprets the symbols of the reduced term as `I` does, the fresh symbols as the slices of
`I` at the deleted blocks `P`. -/
def Compat (K B : ℕ) {A : Type} (I : τ.Interp A) (J : (bvoc τ K).Interp A)
    (P : ℕ → τ.Sym → List A) : ℕ → Term τ → Prop
  | k, atom R =>
      (τ.arity R ≤ B → ∀ l, (Holds J (atom (BSym.small R)) l ↔ Holds I (atom R) l)) ∧
      (B < τ.arity R → ∀ l, l.length = K →
        (Holds J (atom (BSym.big k R)) l ↔ Holds I (atom R) (P k R ++ l)))
  | _, diag => True
  | k, swap T => Compat K B I J P k T
  | _, eq _ => True
  | k, subst T => Compat K B I J P k T
  | k, neg T => Compat K B I J P k T
  | k, join S T => Compat K B I J P k S ∧ Compat K B I J P (k + S.size) T
  | k, proj T => Compat K B I J P k T
  | _, cyl _ _ => True
  | _, inter _ _ => True
  | _, test _ _ => True

/-! ### Structural facts -/

theorem not_uses_eq {T : Term τ} (h : (eq T).Uses rotOps) : False := by
  simp [Term.Uses, rotOps] at h

theorem not_uses_cyl {S T : Term τ} (h : (cyl S T).Uses rotOps) : False := by
  simp [Term.Uses, rotOps] at h

theorem not_uses_inter {S T : Term τ} (h : (inter S T).Uses rotOps) : False := by
  simp [Term.Uses, rotOps] at h

theorem not_uses_test {S T : Term τ} (h : (test S T).Uses rotOps) : False := by
  simp [Term.Uses, rotOps] at h

theorem size_shrink (K B : ℕ) (T : Term τ) (k : ℕ) : (shrink K B k T).size = T.size := by
  induction T generalizing k with
  | atom R => unfold shrink; split_ifs <;> rfl
  | diag => rfl
  | swap T ih => simp only [shrink, Term.size, ih]
  | eq T ih => simp only [shrink, Term.size, ih]
  | subst T ih => simp only [shrink, Term.size, ih]
  | neg T ih => simp only [shrink, Term.size, ih]
  | join S T ihS ihT => simp only [shrink, Term.size, ihS, ihT]
  | proj T ih => simp only [shrink, Term.size, ih]
  | cyl S T ihS ihT => simp only [shrink, Term.size, ihS, ihT]
  | inter S T ihS ihT => simp only [shrink, Term.size, ihS, ihT]
  | test S T ihS ihT => simp only [shrink, Term.size, ihS, ihT]

theorem uses_shrink (K B : ℕ) {ops : Op → Prop} (T : Term τ) (hT : T.Uses ops) (k : ℕ) :
    (shrink K B k T).Uses ops := by
  induction T generalizing k with
  | atom R => unfold shrink; split_ifs <;> trivial
  | diag => exact hT
  | swap T ih =>
    simp only [Term.Uses] at hT
    simp only [shrink, Term.Uses]
    exact ⟨hT.1, ih hT.2 k⟩
  | eq T ih =>
    simp only [Term.Uses] at hT
    simp only [shrink, Term.Uses]
    exact ⟨hT.1, ih hT.2 k⟩
  | subst T ih =>
    simp only [Term.Uses] at hT
    simp only [shrink, Term.Uses]
    exact ⟨hT.1, ih hT.2 k⟩
  | neg T ih =>
    simp only [Term.Uses] at hT
    simp only [shrink, Term.Uses]
    exact ⟨hT.1, ih hT.2 k⟩
  | join S T ihS ihT =>
    simp only [Term.Uses] at hT
    simp only [shrink, Term.Uses]
    exact ⟨hT.1, ihS hT.2.1 k, ihT hT.2.2 _⟩
  | proj T ih =>
    simp only [Term.Uses] at hT
    simp only [shrink, Term.Uses]
    exact ⟨hT.1, ih hT.2 k⟩
  | cyl S T ihS ihT =>
    simp only [Term.Uses] at hT
    simp only [shrink, Term.Uses]
    exact ⟨hT.1, ihS hT.2.1 k, ihT hT.2.2 _⟩
  | inter S T ihS ihT =>
    simp only [Term.Uses] at hT
    simp only [shrink, Term.Uses]
    exact ⟨hT.1, ihS hT.2.1 k, ihT hT.2.2 _⟩
  | test S T ihS ihT =>
    simp only [Term.Uses] at hT
    simp only [shrink, Term.Uses]
    exact ⟨hT.1, ihS hT.2.1 k, ihT hT.2.2 _⟩

section Ins

variable {K B : ℕ} {A : Type} (P : ℕ → τ.Sym → List A)

theorem ins_id (hKB : K ≤ B) (T : Term τ) (hT : T.Uses rotOps) (h0 : dlen K B T = 0) (k : ℕ)
    (l : List A) : ins K B P k T l = l := by
  induction T generalizing k l with
  | atom R =>
    simp only [dlen, ins] at h0 ⊢
    split_ifs at h0 ⊢ with h
    · rfl
    · omega
  | diag => rfl
  | swap T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k l
  | eq T _ => exact (not_uses_eq hT).elim
  | subst T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k l
  | neg T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k l
  | join S T ihS ihT =>
    simp only [Term.Uses] at hT
    simp only [dlen] at h0
    simp only [ins]
    rw [ihS hT.2.1 (by omega), ihT hT.2.2 (by omega)]
    exact List.take_append_drop _ _
  | proj T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k l
  | cyl S T _ _ => exact (not_uses_cyl hT).elim
  | inter S T _ _ => exact (not_uses_inter hT).elim
  | test S T _ _ => exact (not_uses_test hT).elim

theorem cutPt_zero (T : Term τ) (hT : T.Uses rotOps) (h0 : dlen K B T = 0) (k : ℕ) :
    cutPt K B k T = 0 := by
  induction T generalizing k with
  | atom R => rfl
  | diag => rfl
  | swap T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k
  | eq T _ => exact (not_uses_eq hT).elim
  | subst T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k
  | neg T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k
  | join S T ihS _ =>
    simp only [Term.Uses] at hT
    simp only [dlen] at h0
    have hT0 : dlen K B T = 0 := by omega
    simp only [cutPt, hT0, ↓reduceIte]
    exact ihS hT.2.1 (by omega) k
  | proj T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k
  | cyl S T _ _ => exact (not_uses_cyl hT).elim
  | inter S T _ _ => exact (not_uses_inter hT).elim
  | test S T _ _ => exact (not_uses_test hT).elim

theorem fits_of_dlen (hKB : K ≤ B) (T : Term τ) (hT : T.Uses rotOps) (h0 : dlen K B T = 0)
    (k : ℕ) : Fits K B P k T := by
  induction T generalizing k with
  | atom R =>
    simp only [dlen] at h0
    simp only [Fits]
    intro h
    split_ifs at h0 with h'
    · omega
    · omega
  | diag => trivial
  | swap T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k
  | eq T _ => exact (not_uses_eq hT).elim
  | subst T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k
  | neg T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k
  | join S T ihS ihT =>
    simp only [Term.Uses] at hT
    simp only [dlen] at h0
    exact ⟨ihS hT.2.1 (by omega) k, ihT hT.2.2 (by omega) _⟩
  | proj T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 h0 k
  | cyl S T _ _ => exact (not_uses_cyl hT).elim
  | inter S T _ _ => exact (not_uses_inter hT).elim
  | test S T _ _ => exact (not_uses_test hT).elim

theorem length_ins (T : Term τ) (hT : T.Uses rotOps) (k : ℕ) (hF : Fits K B P k T)
    (l : List A) : (ins K B P k T l).length = l.length + dlen K B T := by
  induction T generalizing k l with
  | atom R =>
    simp only [Fits] at hF
    simp only [ins, dlen]
    split_ifs with h
    · rfl
    · have := hF (by omega)
      simp only [List.length_append]
      omega
  | diag => rfl
  | swap T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 k hF l
  | eq T _ => exact (not_uses_eq hT).elim
  | subst T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 k hF l
  | neg T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 k hF l
  | join S T ihS ihT =>
    simp only [Term.Uses] at hT
    simp only [Fits] at hF
    simp only [ins, dlen, List.length_append]
    rw [ihS hT.2.1 k hF.1, ihT hT.2.2 _ hF.2, List.length_take, List.length_drop]
    omega
  | proj T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 k hF l
  | cyl S T _ _ => exact (not_uses_cyl hT).elim
  | inter S T _ _ => exact (not_uses_inter hT).elim
  | test S T _ _ => exact (not_uses_test hT).elim

/-- **Tail stability.** Coordinates after the cut point are untouched by the insertion. -/
theorem ins_append (hKB : K ≤ B) (T : Term τ) (hT : T.Uses rotOps) (k : ℕ) (x ys : List A)
    (hx : cutPt K B k T ≤ x.length) : ins K B P k T (x ++ ys) = ins K B P k T x ++ ys := by
  induction T generalizing k x ys with
  | atom R =>
    simp only [ins]
    split_ifs
    · rfl
    · simp
  | diag => rfl
  | swap T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 k x ys hx
  | eq T _ => exact (not_uses_eq hT).elim
  | subst T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 k x ys hx
  | neg T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 k x ys hx
  | join S T ihS ihT =>
    simp only [Term.Uses] at hT
    simp only [cutPt] at hx
    simp only [ins]
    split_ifs at hx with hd
    · rw [ins_id P hKB T hT.2.2 hd, ins_id P hKB T hT.2.2 hd]
      by_cases ha : (shrink K B k S).arity ≤ x.length
      · rw [List.take_append_of_le_length ha, List.drop_append_of_le_length ha, List.append_assoc]
      · have h1 : x.take (shrink K B k S).arity = x := List.take_of_length_le (by omega)
        have h2 : x.drop (shrink K B k S).arity = [] := List.drop_of_length_le (by omega)
        rw [List.take_append, List.drop_append, h1, h2, ihS hT.2.1 k x _ hx, List.nil_append,
          List.append_nil, List.append_assoc, List.take_append_drop]
    · have ha : (shrink K B k S).arity ≤ x.length := by omega
      rw [List.take_append_of_le_length ha, List.drop_append_of_le_length ha,
        ihT hT.2.2 _ _ ys (by simp only [List.length_drop]; omega), List.append_assoc]
  | proj T ih =>
    simp only [Term.Uses] at hT
    exact ih hT.2 k x ys hx
  | cyl S T _ _ => exact (not_uses_cyl hT).elim
  | inter S T _ _ => exact (not_uses_inter hT).elim
  | test S T _ _ => exact (not_uses_test hT).elim

/-- The insertion depends only on the blocks of the occurrences of `T`. -/
theorem ins_congr (P' : ℕ → τ.Sym → List A) (T : Term τ) (k : ℕ)
    (h : ∀ i R, k ≤ i → i < k + T.size → P i R = P' i R) (l : List A) :
    ins K B P k T l = ins K B P' k T l := by
  induction T generalizing k l with
  | atom R =>
    simp only [ins]
    split_ifs
    · rfl
    · rw [h k R le_rfl (by simp [Term.size])]
  | diag => rfl
  | swap T ih => exact ih k (fun i R h1 h2 => h i R h1 (by simp only [Term.size]; omega)) l
  | eq T _ => rfl
  | subst T ih => exact ih k (fun i R h1 h2 => h i R h1 (by simp only [Term.size]; omega)) l
  | neg T ih => exact ih k (fun i R h1 h2 => h i R h1 (by simp only [Term.size]; omega)) l
  | join S T ihS ihT =>
    simp only [ins]
    rw [ihS k (fun i R h1 h2 => h i R h1 (by simp only [Term.size]; omega)),
      ihT _ (fun i R h1 h2 => h i R (by omega) (by simp only [Term.size]; omega))]
  | proj T ih => exact ih k (fun i R h1 h2 => h i R h1 (by simp only [Term.size]; omega)) l
  | cyl S T _ _ => rfl
  | inter S T _ _ => rfl
  | test S T _ _ => rfl

theorem fits_congr (P' : ℕ → τ.Sym → List A) (T : Term τ) (k : ℕ)
    (h : ∀ i R, k ≤ i → i < k + T.size → P i R = P' i R) :
    Fits K B P k T ↔ Fits K B P' k T := by
  induction T generalizing k with
  | atom R =>
    simp only [Fits]
    rw [h k R le_rfl (by simp [Term.size])]
  | diag => exact Iff.rfl
  | swap T ih => exact ih k (fun i R h1 h2 => h i R h1 (by simp only [Term.size]; omega))
  | eq T _ => exact Iff.rfl
  | subst T ih => exact ih k (fun i R h1 h2 => h i R h1 (by simp only [Term.size]; omega))
  | neg T ih => exact ih k (fun i R h1 h2 => h i R h1 (by simp only [Term.size]; omega))
  | join S T ihS ihT =>
    simp only [Fits]
    rw [ihS k (fun i R h1 h2 => h i R h1 (by simp only [Term.size]; omega)),
      ihT _ (fun i R h1 h2 => h i R (by omega) (by simp only [Term.size]; omega))]
  | proj T ih => exact ih k (fun i R h1 h2 => h i R h1 (by simp only [Term.size]; omega))
  | cyl S T _ _ => exact Iff.rfl
  | inter S T _ _ => exact Iff.rfl
  | test S T _ _ => exact Iff.rfl

end Ins

/-- **The arity invariant.** The original arity is the reduced arity plus the deleted
coordinates; when something is deleted, at least `K + 1 - T.size` reduced coordinates follow the
cut point. -/
theorem shrink_inv {K B : ℕ} (hKB : K ≤ B) (T : Term τ) (hT : T.Uses rotOps) (hs : T.size ≤ K)
    (k : ℕ) :
    T.arity = (shrink K B k T).arity + dlen K B T ∧
      (dlen K B T ≠ 0 → cutPt K B k T + (K + 1 - T.size) ≤ (shrink K B k T).arity) := by
  induction T generalizing k with
  | atom R =>
    by_cases h : τ.arity R ≤ B
    · simp only [shrink, dlen, h, ↓reduceIte]
      exact ⟨rfl, fun h' => absurd rfl h'⟩
    · simp only [shrink, dlen, cutPt, Term.size, h, ↓reduceIte]
      refine ⟨?_, fun _ => ?_⟩
      · show τ.arity R = K + (τ.arity R - K)
        omega
      · show 0 + (K + 1 - 1) ≤ K
        omega
  | diag =>
    simp only [shrink, dlen]
    exact ⟨rfl, fun h' => absurd rfl h'⟩
  | swap T ih =>
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    obtain ⟨h1, h2⟩ := ih hT.2 (by omega) k
    simp only [shrink, dlen, cutPt, Term.arity, Term.size]
    refine ⟨h1, fun hd => ?_⟩
    have := h2 hd
    omega
  | eq T _ => exact (not_uses_eq hT).elim
  | subst T ih =>
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    obtain ⟨h1, h2⟩ := ih hT.2 (by omega) k
    simp only [shrink, dlen, cutPt, Term.arity, Term.size]
    by_cases hd : dlen K B T = 0
    · have e : T.arity = (shrink K B k T).arity := by omega
      rw [e, hd]
      simp
    · have h3 := h2 hd
      have ha' : 2 ≤ (shrink K B k T).arity := by omega
      have ha : 2 ≤ T.arity := by omega
      simp only [ha, ha', ↓reduceIte]
      refine ⟨by omega, fun _ => by omega⟩
  | neg T ih =>
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    obtain ⟨h1, h2⟩ := ih hT.2 (by omega) k
    simp only [shrink, dlen, cutPt, Term.arity, Term.size]
    refine ⟨h1, fun hd => ?_⟩
    have := h2 hd
    omega
  | join S T ihS ihT =>
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    obtain ⟨h1S, h2S⟩ := ihS hT.2.1 (by omega) k
    obtain ⟨h1T, h2T⟩ := ihT hT.2.2 (by omega) (k + S.size)
    simp only [shrink, dlen, cutPt, Term.arity, Term.size]
    refine ⟨by omega, fun hd => ?_⟩
    split_ifs with hT0
    · have := h2S (by omega)
      omega
    · have := h2T hT0
      omega
  | proj T ih =>
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    obtain ⟨h1, h2⟩ := ih hT.2 (by omega) k
    simp only [shrink, dlen, cutPt, Term.arity, Term.size]
    by_cases hd : dlen K B T = 0
    · rw [hd] at h1 ⊢
      exact ⟨by omega, fun h' => absurd rfl h'⟩
    · have h3 := h2 hd
      refine ⟨by omega, fun _ => by omega⟩
  | cyl S T _ _ => exact (not_uses_cyl hT).elim
  | inter S T _ _ => exact (not_uses_inter hT).elim
  | test S T _ _ => exact (not_uses_test hT).elim

theorem cutPt_le {K B : ℕ} (hKB : K ≤ B) (T : Term τ) (hT : T.Uses rotOps) (hs : T.size ≤ K)
    (k : ℕ) : cutPt K B k T ≤ (shrink K B k T).arity := by
  by_cases hd : dlen K B T = 0
  · rw [cutPt_zero T hT hd]
    omega
  · have := (shrink_inv hKB T hT hs k).2 hd
    omega

/-- Below an operator, at least two reduced coordinates follow the cut point once something is
deleted. -/
theorem room_two {K B : ℕ} (hKB : K ≤ B) (T : Term τ) (hT : T.Uses rotOps) (hs : T.size + 1 ≤ K)
    (k : ℕ) (hd : dlen K B T ≠ 0) : cutPt K B k T + 2 ≤ (shrink K B k T).arity := by
  have := (shrink_inv hKB T hT (by omega) k).2 hd
  omega

/-! ### The reduced term defines the slices -/

/-- **Slices.** If `J` interprets the reduced symbols as the slices of `I` at the deleted blocks
`P`, then a tuple of the reduced arity satisfies the reduced term exactly when the tuple with the
blocks inserted satisfies the original term. -/
theorem holds_shrink {K B : ℕ} (hKB : K ≤ B) {A : Type} (I : τ.Interp A)
    (J : (bvoc τ K).Interp A) (P : ℕ → τ.Sym → List A) :
    ∀ (T : Term τ), T.Uses rotOps → T.size ≤ K → ∀ k, Compat K B I J P k T → Fits K B P k T →
      ∀ l : List A, l.length = (shrink K B k T).arity →
        (Holds J (shrink K B k T) l ↔ Holds I T (ins K B P k T l)) := by
  intro T
  induction T with
  | atom R =>
    intro _ _ k hC _ l hl
    simp only [Compat] at hC
    by_cases h : τ.arity R ≤ B
    · simp only [shrink, ins, h, ↓reduceIte]
      exact hC.1 h l
    · simp only [shrink, ins, h, ↓reduceIte] at hl ⊢
      exact hC.2 (by omega) l hl
  | diag =>
    intro _ _ k _ _ l _
    exact Iff.rfl
  | swap T ih =>
    intro hT hs k hC hF l hl
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    simp only [Compat] at hC
    simp only [Fits] at hF
    obtain ⟨h1, -⟩ := shrink_inv hKB T hT.2 (by omega) k
    simp only [shrink, Term.arity] at hl
    simp only [shrink, ins]
    by_cases ha : 2 ≤ (shrink K B k T).arity
    · have hc : cutPt K B k T + 2 ≤ (shrink K B k T).arity := by
        by_cases hd : dlen K B T = 0
        · rw [cutPt_zero T hT.2 hd]
          omega
        · exact room_two hKB T hT.2 (by omega) k hd
      obtain ⟨x, a, b, rfl⟩ := exists_append_pair (show 2 ≤ l.length by omega)
      have hx : cutPt K B k T ≤ x.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        omega
      rw [holds_swap_snoc ha, ih hT.2 (by omega) k hC hF (x ++ [b, a]) (by
          simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
          omega),
        ins_append P hKB T hT.2 k x [b, a] hx, ins_append P hKB T hT.2 k x [a, b] hx,
        holds_swap_snoc (T := T) (by omega)]
    · have hd : dlen K B T = 0 := by
        by_contra hd
        have := room_two hKB T hT.2 (by omega) k hd
        omega
      rw [holds_swap_of_lt (T := shrink K B k T) (by omega), ih hT.2 (by omega) k hC hF l hl,
        ins_id P hKB T hT.2 hd, holds_swap_of_lt (T := T) (by omega)]
  | eq T _ =>
    intro hT
    exact (not_uses_eq hT).elim
  | subst T ih =>
    intro hT hs k hC hF l hl
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    simp only [Compat] at hC
    simp only [Fits] at hF
    obtain ⟨h1, -⟩ := shrink_inv hKB T hT.2 (by omega) k
    simp only [shrink, Term.arity] at hl
    simp only [shrink, ins]
    by_cases ha : 2 ≤ (shrink K B k T).arity
    · have hc : cutPt K B k T + 2 ≤ (shrink K B k T).arity := by
        by_cases hd : dlen K B T = 0
        · rw [cutPt_zero T hT.2 hd]
          omega
        · exact room_two hKB T hT.2 (by omega) k hd
      simp only [ha, ↓reduceIte] at hl
      rcases eq_nil_or_snoc l with rfl | ⟨x, a, rfl⟩
      · simp only [List.length_nil] at hl
        omega
      have hx : cutPt K B k T ≤ x.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        omega
      rw [holds_subst_snoc ha, ih hT.2 (by omega) k hC hF (x ++ [a, a]) (by
          simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
          omega),
        ins_append P hKB T hT.2 k x [a, a] hx, ins_append P hKB T hT.2 k x [a] hx,
        holds_subst_snoc (T := T) (by omega)]
    · have hd : dlen K B T = 0 := by
        by_contra hd
        have := room_two hKB T hT.2 (by omega) k hd
        omega
      simp only [ha, ↓reduceIte] at hl
      rw [holds_subst_of_lt (T := shrink K B k T) (by omega), ih hT.2 (by omega) k hC hF l hl,
        ins_id P hKB T hT.2 hd, holds_subst_of_lt (T := T) (by omega)]
  | neg T ih =>
    intro hT hs k hC hF l hl
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    simp only [Compat] at hC
    simp only [Fits] at hF
    obtain ⟨h1, -⟩ := shrink_inv hKB T hT.2 (by omega) k
    simp only [shrink, Term.arity] at hl
    simp only [shrink, ins]
    rw [holds_neg_iff hl, holds_neg_iff (T := T) (l := ins K B P k T l)
        (by rw [length_ins P T hT.2 k hF, hl]; omega),
      ih hT.2 (by omega) k hC hF l hl]
  | join S T ihS ihT =>
    intro hT hs k hC hF l hl
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    simp only [Compat] at hC
    simp only [Fits] at hF
    obtain ⟨h1S, -⟩ := shrink_inv hKB S hT.2.1 (by omega) k
    simp only [shrink, Term.arity] at hl
    simp only [shrink, ins]
    obtain ⟨x, y, rfl, hx⟩ : ∃ x y, l = x ++ y ∧ x.length = (shrink K B k S).arity :=
      ⟨l.take (shrink K B k S).arity, l.drop (shrink K B k S).arity,
        (List.take_append_drop _ _).symm, by simp only [List.length_take]; omega⟩
    have hy : y.length = (shrink K B (k + S.size) T).arity := by
      simp only [List.length_append] at hl
      omega
    rw [List.take_left' hx, List.drop_left' hx, holds_join hx,
      holds_join (S := S) (l₁ := ins K B P k S x)
        (by rw [length_ins P S hT.2.1 k hF.1, hx]; omega),
      ihS hT.2.1 (by omega) k hC.1 hF.1 x hx, ihT hT.2.2 (by omega) _ hC.2 hF.2 y hy]
  | proj T ih =>
    intro hT hs k hC hF l hl
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    simp only [Compat] at hC
    simp only [Fits] at hF
    obtain ⟨h1, -⟩ := shrink_inv hKB T hT.2 (by omega) k
    simp only [shrink, Term.arity] at hl
    simp only [shrink, ins]
    by_cases ha : 1 ≤ (shrink K B k T).arity
    · have hc : cutPt K B k T + 1 ≤ (shrink K B k T).arity := by
        by_cases hd : dlen K B T = 0
        · rw [cutPt_zero T hT.2 hd]
          omega
        · have := room_two hKB T hT.2 (by omega) k hd
          omega
      rw [holds_proj_of_pos ha, holds_proj_of_pos (T := T) (by omega)]
      apply exists_congr
      intro a
      rw [ih hT.2 (by omega) k hC hF (l ++ [a]) (by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega),
        ins_append P hKB T hT.2 k l [a] (by omega)]
    · have hd : dlen K B T = 0 := by
        by_contra hd
        have := room_two hKB T hT.2 (by omega) k hd
        omega
      rw [holds_proj_of_zero (T := shrink K B k T) (by omega),
        ih hT.2 (by omega) k hC hF l (by omega), ins_id P hKB T hT.2 hd,
        holds_proj_of_zero (T := T) (by omega)]
  | cyl S T _ _ =>
    intro hT
    exact (not_uses_cyl hT).elim
  | inter S T _ _ =>
    intro hT
    exact (not_uses_inter hT).elim
  | test S T _ _ =>
    intro hT
    exact (not_uses_test hT).elim

/-- **Decomposition.** A tuple that is long enough arises by inserting deleted blocks of the right
lengths into a tuple of the reduced term. -/
theorem exists_ins {K B : ℕ} (hKB : K ≤ B) {A : Type} :
    ∀ (T : Term τ), T.Uses rotOps → T.size ≤ K → ∀ (k : ℕ) (l : List A),
      cutPt K B k T + dlen K B T ≤ l.length →
        ∃ (P : ℕ → τ.Sym → List A) (l' : List A), Fits K B P k T ∧ l = ins K B P k T l' := by
  intro T
  induction T with
  | atom R =>
    intro _ _ k l hl
    by_cases h : τ.arity R ≤ B
    · refine ⟨fun _ _ => [], l, ?_, ?_⟩
      · simp only [Fits]
        intro h'
        omega
      · simp only [ins, h, ↓reduceIte]
    · simp only [cutPt, dlen, h, ↓reduceIte] at hl
      refine ⟨fun _ _ => l.take (τ.arity R - K), l.drop (τ.arity R - K), ?_, ?_⟩
      · simp only [Fits]
        intro _
        simp only [List.length_take]
        omega
      · simp only [ins, h, ↓reduceIte, List.take_append_drop]
  | diag =>
    intro _ _ k l _
    exact ⟨fun _ _ => [], l, trivial, rfl⟩
  | swap T ih =>
    intro hT hs k l hl
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    exact ih hT.2 (by omega) k l hl
  | eq T _ =>
    intro hT
    exact (not_uses_eq hT).elim
  | subst T ih =>
    intro hT hs k l hl
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    exact ih hT.2 (by omega) k l hl
  | neg T ih =>
    intro hT hs k l hl
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    exact ih hT.2 (by omega) k l hl
  | join S T ihS ihT =>
    intro hT hs k l hl
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    have hcS := cutPt_le hKB S hT.2.1 (by omega) k
    simp only [cutPt, dlen] at hl
    by_cases hd : dlen K B T = 0
    · simp only [hd, ↓reduceIte] at hl
      obtain ⟨P, x', hF, hx⟩ := ihS hT.2.1 (by omega) k
        (l.take ((shrink K B k S).arity + dlen K B S)) (by simp only [List.length_take]; omega)
      have hlen := length_ins P S hT.2.1 k hF x'
      rw [← hx, List.length_take] at hlen
      refine ⟨P, x' ++ l.drop ((shrink K B k S).arity + dlen K B S),
        ⟨hF, fits_of_dlen P hKB T hT.2.2 hd _⟩, ?_⟩
      simp only [ins]
      rw [ins_id P hKB T hT.2.2 hd]
      by_cases hlong : (shrink K B k S).arity + dlen K B S ≤ l.length
      · have hx'a : x'.length = (shrink K B k S).arity := by omega
        rw [List.take_left' hx'a, List.drop_left' hx'a, ← hx, List.take_append_drop]
      · have hdrop : l.drop ((shrink K B k S).arity + dlen K B S) = [] :=
          List.drop_of_length_le (by omega)
        have htake : l.take ((shrink K B k S).arity + dlen K B S) = l :=
          List.take_of_length_le (by omega)
        rw [hdrop, List.append_nil, List.take_of_length_le (by omega),
          List.drop_of_length_le (by omega), List.append_nil, ← hx, htake]
    · simp only [hd, ↓reduceIte] at hl
      obtain ⟨PS, x', hFS, hx⟩ := ihS hT.2.1 (by omega) k
        (l.take ((shrink K B k S).arity + dlen K B S)) (by simp only [List.length_take]; omega)
      obtain ⟨PT, y', hFT, hy⟩ := ihT hT.2.2 (by omega) (k + S.size)
        (l.drop ((shrink K B k S).arity + dlen K B S)) (by simp only [List.length_drop]; omega)
      have hlen := length_ins PS S hT.2.1 k hFS x'
      rw [← hx, List.length_take] at hlen
      have hx'a : x'.length = (shrink K B k S).arity := by omega
      obtain ⟨P, hP⟩ : ∃ P : ℕ → τ.Sym → List A,
          ∀ i R, P i R = if i < k + S.size then PS i R else PT i R := ⟨_, fun _ _ => rfl⟩
      have hPS : ∀ i R, k ≤ i → i < k + S.size → P i R = PS i R := by
        intro i R _ h
        simp only [hP, h, ↓reduceIte]
      have hPT : ∀ i R, k + S.size ≤ i → i < k + S.size + T.size → P i R = PT i R := by
        intro i R h _
        have h' : ¬ i < k + S.size := by omega
        simp only [hP, h', ↓reduceIte]
      refine ⟨P, x' ++ y', ⟨(fits_congr P PS S k hPS).mpr hFS,
        (fits_congr P PT T _ hPT).mpr hFT⟩, ?_⟩
      simp only [ins]
      rw [List.take_left' hx'a, List.drop_left' hx'a, ins_congr P PS S k hPS,
        ins_congr P PT T _ hPT, ← hx, ← hy, List.take_append_drop]
  | proj T ih =>
    intro hT hs k l hl
    simp only [Term.Uses] at hT
    simp only [Term.size] at hs
    exact ih hT.2 (by omega) k l hl
  | cyl S T _ _ =>
    intro hT
    exact (not_uses_cyl hT).elim
  | inter S T _ _ =>
    intro hT
    exact (not_uses_inter hT).elim
  | test S T _ _ =>
    intro hT
    exact (not_uses_test hT).elim

/-! ### Both directions -/

theorem holds_atom_ofList {σ : Vocab} {A : Type} (Q : σ.Sym → List A → Prop) (S : σ.Sym)
    (l : List A) :
    Holds (fun S v => Q S (List.ofFn v) : σ.Interp A) (atom S) l ↔
      l.length = σ.arity S ∧ Q S l := by
  constructor
  · rintro ⟨h, hQ⟩
    exact ⟨h, (congrArg (Q S) (GRA.ofFn_get_cast h)).mp hQ⟩
  · rintro ⟨h, hQ⟩
    exact ⟨h, (congrArg (Q S) (GRA.ofFn_get_cast h)).mpr hQ⟩

/-- The slices of the input relations at the blocks `P`. -/
def sliceRel {A : Type} (I : τ.Interp A) (P : ℕ → τ.Sym → List A) : BSym τ → List A → Prop
  | .small R, l => Holds I (atom R) l
  | .big o R, l => Holds I (atom R) (P o R ++ l)

theorem compat_slice {K B : ℕ} {A : Type} (I : τ.Interp A) (P : ℕ → τ.Sym → List A) :
    ∀ (T : Term τ) (k : ℕ),
      Compat K B I (fun S v => sliceRel I P S (List.ofFn v) : (bvoc τ K).Interp A) P k T := by
  intro T
  induction T with
  | atom R =>
    intro k
    refine ⟨fun _ l => ?_, fun _ l hl => ?_⟩
    · exact (holds_atom_ofList (σ := bvoc τ K) (sliceRel I P) (BSym.small R) l).trans
        ⟨fun h => h.2, fun h => ⟨holds_length _ h, h⟩⟩
    · exact (holds_atom_ofList (σ := bvoc τ K) (sliceRel I P) (BSym.big k R) l).trans
        ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩
  | diag => intro k; exact True.intro
  | swap T ih => exact ih
  | eq T _ => intro k; exact True.intro
  | subst T ih => exact ih
  | neg T ih => exact ih
  | join S T ihS ihT => intro k; exact ⟨ihS k, ihT _⟩
  | proj T ih => exact ih
  | cyl S T _ _ => intro k; exact True.intro
  | inter S T _ _ => intro k; exact True.intro
  | test S T _ _ => intro k; exact True.intro

/-- **Forward direction.** A model of `T` gives a model of the reduced term on the same domain. -/
theorem shrink_of_holds {K B : ℕ} (hKB : K ≤ B) (T : Term τ) (hT : T.Uses rotOps)
    (hs : T.size ≤ K) {A : Type} (I : τ.Interp A) (l : List A) (h : Holds I T l) :
    ∃ (J : (bvoc τ K).Interp A) (l' : List A), Holds J (shrink K B 0 T) l' := by
  obtain ⟨h1, -⟩ := shrink_inv hKB T hT hs 0
  have hc := cutPt_le hKB T hT hs 0
  have hlen := holds_length _ h
  obtain ⟨P, l', hF, rfl⟩ := exists_ins hKB T hT hs 0 l (by omega)
  have hl' : l'.length = (shrink K B 0 T).arity := by
    have := length_ins P T hT 0 hF l'
    omega
  exact ⟨_, l', (holds_shrink hKB I _ P T hT hs 0 (compat_slice I P T 0) hF l' hl').mpr h⟩

/-- A block of length `ℓ` over two elements: `a` at position `i`, `b` elsewhere. -/
def pref {A : Type} (a b : A) (ℓ i : ℕ) : List A :=
  List.ofFn (fun j : Fin ℓ => if (j : ℕ) = i then a else b)

theorem length_pref {A : Type} (a b : A) (ℓ i : ℕ) : (pref a b ℓ i).length = ℓ :=
  List.length_ofFn

theorem pref_inj {A : Type} {a b : A} (hab : a ≠ b) {ℓ i i' : ℕ} (hi : i < ℓ)
    (h : pref a b ℓ i = pref a b ℓ i') : i = i' := by
  by_contra hne
  have := congrArg (fun l => l[i]?) h
  simp [pref, hi, hne, hab] at this

/-- The input relations rebuilt from a model `J` of the reduced term: a relation of large arity
holds at a tuple whose first coordinates form the block of an occurrence `i < N` exactly when the
fresh symbol of that occurrence holds at the rest of the tuple. -/
def backRel (K B N : ℕ) {A : Type} (J : (bvoc τ K).Interp A) (a b : A) (R : τ.Sym)
    (l : List A) : Prop :=
  if τ.arity R ≤ B then Holds J (atom (BSym.small R)) l
  else ∃ i < N, l.take (τ.arity R - K) = pref a b (τ.arity R - K) i ∧
    Holds J (atom (BSym.big i R)) (l.drop (τ.arity R - K))

theorem compat_back {K B N : ℕ} (hKB : K ≤ B) (hN : N + K ≤ B + 1) {A : Type}
    (J : (bvoc τ K).Interp A) {a b : A} (hab : a ≠ b) :
    ∀ (T : Term τ) (k : ℕ), k + T.size ≤ N →
      Compat K B (fun R v => backRel K B N J a b R (List.ofFn v) : τ.Interp A) J
        (fun i R => pref a b (τ.arity R - K) i) k T := by
  intro T
  induction T with
  | atom R =>
    intro k hk
    simp only [Term.size] at hk
    refine ⟨fun h l => ?_, fun h l hl => ?_⟩
    · rw [holds_atom_ofList (backRel K B N J a b)]
      simp only [backRel, h, ↓reduceIte]
      exact ⟨fun h' => ⟨holds_length _ h', h'⟩, fun h' => h'.2⟩
    · rw [holds_atom_ofList (backRel K B N J a b)]
      have hnot : ¬ τ.arity R ≤ B := by omega
      simp only [backRel, hnot, ↓reduceIte]
      have hlen : (pref a b (τ.arity R - K) k).length = τ.arity R - K := length_pref a b _ k
      rw [List.take_left' hlen, List.drop_left' hlen, List.length_append, hlen, hl]
      constructor
      · intro h'
        exact ⟨by omega, k, by omega, rfl, h'⟩
      · rintro ⟨-, i, _, he, h'⟩
        have := pref_inj hab (show k < τ.arity R - K by omega) he
        subst this
        exact h'
  | diag => intro k _; trivial
  | swap T ih =>
    intro k hk
    simp only [Term.size] at hk
    exact ih k (by omega)
  | eq T _ => intro k _; trivial
  | subst T ih =>
    intro k hk
    simp only [Term.size] at hk
    exact ih k (by omega)
  | neg T ih =>
    intro k hk
    simp only [Term.size] at hk
    exact ih k (by omega)
  | join S T ihS ihT =>
    intro k hk
    simp only [Term.size] at hk
    exact ⟨ihS k (by omega), ihT _ (by omega)⟩
  | proj T ih =>
    intro k hk
    simp only [Term.size] at hk
    exact ih k (by omega)
  | cyl S T _ _ => intro k _; trivial
  | inter S T _ _ => intro k _; trivial
  | test S T _ _ => intro k _; trivial

theorem fits_pref {K B : ℕ} (hKB : K ≤ B) {A : Type} (a b : A) :
    ∀ (T : Term τ) (k : ℕ), Fits K B (fun i R => pref a b (τ.arity R - K) i) k T := by
  intro T
  induction T with
  | atom R =>
    intro k h
    simp only [length_pref]
    omega
  | diag => intro k; trivial
  | swap T ih => exact ih
  | eq T _ => intro k; trivial
  | subst T ih => exact ih
  | neg T ih => exact ih
  | join S T ihS ihT => intro k; exact ⟨ihS k, ihT _⟩
  | proj T ih => exact ih
  | cyl S T _ _ => intro k; trivial
  | inter S T _ _ => intro k; trivial
  | test S T _ _ => intro k; trivial

/-- **Backward direction.** On a domain with two distinct elements, a model of the reduced term
gives a model of `T` on the same domain. -/
theorem holds_of_shrink {K B : ℕ} (hKB : K ≤ B) (T : Term τ) (hT : T.Uses rotOps)
    (hs : T.size ≤ K) (hN : T.size + K ≤ B + 1) {A : Type} {a b : A} (hab : a ≠ b)
    (J : (bvoc τ K).Interp A) (l' : List A) (h : Holds J (shrink K B 0 T) l') :
    ∃ (I : τ.Interp A) (l : List A), Holds I T l :=
  ⟨_, _, (holds_shrink hKB _ J _ T hT hs 0 (compat_back hKB hN J hab T 0 (by omega))
    (fits_pref hKB a b T 0) l' (holds_length _ h)).mp h⟩

/-! ### The bound in the number of nodes -/

/-- `∃∃¬e`: the domain has two distinct elements. -/
def twoT (σ : Vocab) : Term σ := proj (proj (neg diag))

theorem holds_twoT {σ : Vocab} {A : Type} (J : σ.Interp A) (l : List A) :
    Holds J (twoT σ) l ↔ l = [] ∧ ∃ x y : A, x ≠ y := by
  have h1 : (1 : ℕ) ≤ (proj (neg (diag : Term σ))).arity := by simp [Term.arity]
  have h2 : (1 : ℕ) ≤ (neg (diag : Term σ)).arity := by simp [Term.arity]
  unfold twoT
  rw [holds_proj_of_pos h1]
  constructor
  · rintro ⟨x, hx⟩
    rw [holds_proj_of_pos h2] at hx
    obtain ⟨y, hlen, hy⟩ := hx
    simp only [List.length_append, List.length_cons, List.length_nil, Term.arity] at hlen
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst hl
    refine ⟨rfl, x, y, fun hxy => hy ?_⟩
    subst hxy
    exact ⟨x, rfl⟩
  · rintro ⟨rfl, x, y, hxy⟩
    refine ⟨x, ?_⟩
    rw [holds_proj_of_pos h2]
    refine ⟨y, by simp [Term.arity], fun hd => hxy ?_⟩
    have hd' : Holds J (diag : Term σ) [x, y] := hd
    exact holds_diag.mp hd'

/-- All atoms have arity at most `M`. -/
def AtomsLe {σ : Vocab} (M : ℕ) : Term σ → Prop
  | atom R => σ.arity R ≤ M
  | diag => True
  | swap T => AtomsLe M T
  | eq T => AtomsLe M T
  | subst T => AtomsLe M T
  | neg T => AtomsLe M T
  | join S T => AtomsLe M S ∧ AtomsLe M T
  | proj T => AtomsLe M T
  | cyl S T => AtomsLe M S ∧ AtomsLe M T
  | inter S T => AtomsLe M S ∧ AtomsLe M T
  | test S T => AtomsLe M S ∧ AtomsLe M T

theorem explicitLen_le_of_atomsLe {σ : Vocab} {M : ℕ} (T : Term σ) (h : AtomsLe M T) :
    explicitLen T ≤ (M + 1) * T.size := by
  induction T with
  | atom R =>
    simp only [AtomsLe] at h
    simp only [explicitLen, Term.size]
    omega
  | diag =>
    simp only [explicitLen, Term.size]
    omega
  | swap T ih =>
    have := ih h
    simp only [explicitLen, Term.size, Nat.mul_add_one]
    omega
  | eq T ih =>
    have := ih h
    simp only [explicitLen, Term.size, Nat.mul_add_one]
    omega
  | subst T ih =>
    have := ih h
    simp only [explicitLen, Term.size, Nat.mul_add_one]
    omega
  | neg T ih =>
    have := ih h
    simp only [explicitLen, Term.size, Nat.mul_add_one]
    omega
  | join S T ihS ihT =>
    simp only [AtomsLe] at h
    have h1 := ihS h.1
    have h2 := ihT h.2
    simp only [explicitLen, Term.size, Nat.mul_add_one, Nat.mul_add]
    omega
  | proj T ih =>
    have := ih h
    simp only [explicitLen, Term.size, Nat.mul_add_one]
    omega
  | cyl S T ihS ihT =>
    simp only [AtomsLe] at h
    have h1 := ihS h.1
    have h2 := ihT h.2
    simp only [explicitLen, Term.size, Nat.mul_add_one, Nat.mul_add]
    omega
  | inter S T ihS ihT =>
    simp only [AtomsLe] at h
    have h1 := ihS h.1
    have h2 := ihT h.2
    simp only [explicitLen, Term.size, Nat.mul_add_one, Nat.mul_add]
    omega
  | test S T ihS ihT =>
    simp only [AtomsLe] at h
    have h1 := ihS h.1
    have h2 := ihT h.2
    simp only [explicitLen, Term.size, Nat.mul_add_one, Nat.mul_add]
    omega

theorem atomsLe_shrink {K B : ℕ} (hKB : K ≤ B) :
    ∀ (T : Term τ) (k : ℕ), AtomsLe B (shrink K B k T) := by
  intro T
  induction T with
  | atom R =>
    intro k
    by_cases h : τ.arity R ≤ B
    · simp only [shrink, h, ↓reduceIte]
      exact h
    · simp only [shrink, h, ↓reduceIte]
      exact hKB
  | diag => intro k; trivial
  | swap T ih => exact ih
  | eq T ih => exact ih
  | subst T ih => exact ih
  | neg T ih => exact ih
  | join S T ihS ihT => intro k; exact ⟨ihS k, ihT _⟩
  | proj T ih => exact ih
  | cyl S T ihS ihT => intro k; exact ⟨ihS k, ihT _⟩
  | inter S T ihS ihT => intro k; exact ⟨ihS k, ihT _⟩
  | test S T ihS ihT => intro k; exact ⟨ihS k, ihT _⟩

theorem arith_nodes (n m : ℕ) (hm : m ≤ 2 * ((2 * n + 2 + 1) * (n + 5))) :
    2 ^ 43 * (n + 5 + m + 1) ^ 8 ≤ 2 ^ 59 * (n + 5) ^ 16 := by
  have h1 : n + 5 + m + 1 ≤ 4 * (n + 5) ^ 2 := by nlinarith
  calc 2 ^ 43 * (n + 5 + m + 1) ^ 8 ≤ 2 ^ 43 * (4 * (n + 5) ^ 2) ^ 8 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left h1 8
    _ = 2 ^ 59 * (n + 5) ^ 16 := by ring

/-- **Binary arity declarations.** A satisfiable term `T` of `G(e, s, I, ¬, J, ∃)` has a model with
at most `2 ^ (2 ^ 59 * (T.size + 5) ^ 16)` elements: the bound depends only on the number of syntax
nodes, not on the arities of the atoms. -/
theorem upper_bound_nodes (T : Term τ) (hT : T.Uses rotOps) (hsat : Sat T) :
    HasModelOfSize T (2 ^ (2 ^ 59 * (T.size + 5) ^ 16)) := by
  obtain ⟨A, hA, I, l, hl⟩ := hsat
  by_cases h2 : ∃ a b : A, a ≠ b
  · obtain ⟨a, b, hab⟩ := h2
    have hKB : T.size + 2 ≤ 2 * T.size + 2 := by omega
    obtain ⟨J, l', hJ⟩ := shrink_of_holds hKB T hT (by omega) I l hl
    have hsat' : Sat (join (shrink (T.size + 2) (2 * T.size + 2) 0 T)
        (twoT (bvoc τ (T.size + 2)))) :=
      ⟨A, hA, J, l' ++ [], (holds_join (holds_length _ hJ)).mpr
        ⟨hJ, (holds_twoT J []).mpr ⟨rfl, a, b, hab⟩⟩⟩
    have huses : (join (shrink (T.size + 2) (2 * T.size + 2) 0 T)
        (twoT (bvoc τ (T.size + 2)))).Uses rotOps := by
      refine ⟨by simp [rotOps], uses_shrink _ _ T hT 0, ?_⟩
      simp [twoT, Term.Uses, rotOps]
    obtain ⟨m, hm, hmn, J', l'', hl''⟩ := upper_bound _ huses hsat'
    obtain ⟨l₁, l₂, -, h1, h2⟩ : ∃ l₁ l₂, l'' = l₁ ++ l₂ ∧
        Holds J' (shrink (T.size + 2) (2 * T.size + 2) 0 T) l₁ ∧
        Holds J' (twoT (bvoc τ (T.size + 2))) l₂ := hl''
    obtain ⟨-, x, y, hxy⟩ := (holds_twoT J' l₂).mp h2
    obtain ⟨I', l₀, hI'⟩ := holds_of_shrink hKB T hT (by omega) (by omega) hxy J' l₁ h1
    refine ⟨m, hm, hmn.trans ?_, I', l₀, hI'⟩
    apply Nat.pow_le_pow_right (by norm_num)
    have hsz : (join (shrink (T.size + 2) (2 * T.size + 2) 0 T)
        (twoT (bvoc τ (T.size + 2)))).size = T.size + 5 := by
      simp only [Term.size, size_shrink, twoT]
    have hat : AtomsLe (2 * T.size + 2) (join (shrink (T.size + 2) (2 * T.size + 2) 0 T)
        (twoT (bvoc τ (T.size + 2)))) := ⟨atomsLe_shrink hKB T 0, trivial⟩
    have hmax := maxAr_le_explicitLen (join (shrink (T.size + 2) (2 * T.size + 2) 0 T)
        (twoT (bvoc τ (T.size + 2))))
    have hexp := explicitLen_le_of_atomsLe _ hat
    rw [hsz] at hexp ⊢
    exact arith_nodes T.size _ (by omega)
  · push Not at h2
    have hsub : Subsingleton A := ⟨h2⟩
    have : Fintype A := Fintype.ofSubsingleton hA.some
    apply hasModelOfSize_mono (hasModelOfSize_of_fintype I l hl
      (Fintype.card_le_one_iff_subsingleton.mpr hsub))
    exact Nat.one_le_two_pow

/-- The length of a term with binary arity declarations: one symbol for every node, and the binary
digits of the arity of every atom. -/
def binLen : Term τ → ℕ
  | atom R => (Nat.log2 (τ.arity R) + 1) + 1
  | diag => 1
  | swap T => binLen T + 1
  | eq T => binLen T + 1
  | subst T => binLen T + 1
  | neg T => binLen T + 1
  | join S T => binLen S + binLen T + 1
  | proj T => binLen T + 1
  | cyl S T => binLen S + binLen T + 1
  | inter S T => binLen S + binLen T + 1
  | test S T => binLen S + binLen T + 1

theorem size_le_binLen (T : Term τ) : T.size ≤ binLen T := by
  induction T <;> simp only [Term.size, binLen] <;> omega

/-- **Theorem `rot:thm`, upper bound, with binary arity declarations.** A satisfiable term `T` of
`G(e, s, I, ¬, J, ∃)` whose length with binary arities is `n = binLen T` has a model with at most
`2 ^ (2 ^ 59 * (n + 5) ^ 16)` elements. -/
theorem upper_bound_binLen (T : Term τ) (hT : T.Uses rotOps) (hsat : Sat T) :
    HasModelOfSize T (2 ^ (2 ^ 59 * (binLen T + 5) ^ 16)) := by
  apply hasModelOfSize_mono (upper_bound_nodes T hT hsat)
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := size_le_binLen T
  omega

end NoCyclic

end OpenProblems
