import OpenProblems.PBML.EqTruth

/-!
# Soundness of the certificates of Theorem `mod:th:eq`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:eq`, soundness: take
the names and copies of the surviving descriptions, assign the prescribed diagrams on supports
with at most one unnamed element, use fresh copies for the unnamed entries of the witnesses and
their chosen diagrams, and choose admissible diagrams on the remaining supports (Lemma
`mod:lem:hall` and the exclusions of step 1).

Let names `N` pass step 1, and let `A` be a set of candidate descriptions such that every
description in `A` has witnesses for its true diamonds and the final checks hold (`Good N A`).
The model lives on the points `Pt N A`: the names, a root copy of every description in `A`, and,
for every point `u`, diamond `k`, description `D ∈ A` and tag, a fresh copy `child u k D tag`.
The fresh copies form a tree; the manuscript enumerates the obligations instead. The chosen
witness of the obligation `(u, k)` (`wit`) is realized by `pos u k`: the source entry goes to
`u`, names to names, and fresh entries to children of `u` for `k`.

The facts about the tuples with entry set `S` (`Fact S`) are
1. the facts among the names, if `S` contains no unnamed point;
2. the facts of the description of the unique unnamed point of `S`, if there is one;
3. the facts of the witness of the obligation `(u, k)`, if `S` contains two unnamed points and is
   the support of `(u, k)`; the support determines the obligation (`supp_unique`);
4. otherwise, chosen admissible facts, which exist by Lemma `mod:lem:hall` and the exclusions
   (`exists_adm`).

The facts on every entry set are admissible (`adm_fact`) and every true diamond is witnessed
(`realized`), so the truth lemma applies (`sound`).
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model swapLast)

namespace EqUp

open _root_.OpenProblems.PBML.Small (subs self_mem_subs)

variable {σ : Sig} {φ : Fml σ} {a : ℕ}

/-- The points of the model built from a certificate: the names, a root copy of every available
description, and fresh copies of available descriptions for the witnesses of the obligations. -/
inductive Pt (N : Names φ a) (A : Finset (Desc φ N.c)) : Type
  | name (n : Fin N.c)
  | root (D : A)
  | child (u : Pt N A) (k : Fin (nD φ)) (D : A) (tag : Fin a)

namespace Pt

variable {N : Names φ a} {A : Finset (Desc φ N.c)}

/-- The depth of a point in the tree of copies. -/
def depth : Pt N A → ℕ
  | name _ => 0
  | root _ => 0
  | child u _ _ _ => u.depth + 1

/-- The Boolean type of a point. -/
def ty : Pt N A → BType φ
  | name n => N.nt n
  | root D => D.1.1
  | child _ _ D _ => D.1.1

/-- The description of a point (meaningful for unnamed points). -/
def desc : Pt N A → Desc φ N.c
  | name n => (N.nt n, fun _ _ => false)
  | root D => D.1
  | child _ _ D _ => D.1

/-- A point is unnamed. -/
def un : Pt N A → Prop
  | name _ => False
  | root _ => True
  | child _ _ _ _ => True

/-- Points as names, with all unnamed points sent to `none`. -/
def lift : Pt N A → Option (Fin N.c)
  | name n => some n
  | root _ => none
  | child _ _ _ _ => none

theorem ty_of_un : ∀ {v : Pt N A}, v.un → v.ty = v.desc.1
  | name _, h => False.elim h
  | root _, _ => rfl
  | child _ _ _ _, _ => rfl

theorem desc_mem : ∀ {v : Pt N A}, v.un → v.desc ∈ A
  | name _, h => False.elim h
  | root D, _ => D.2
  | child _ _ D _, _ => D.2

theorem lift_eq_none : ∀ {v : Pt N A}, v.un → v.lift = none
  | name _, h => False.elim h
  | root _, _ => rfl
  | child _ _ _ _, _ => rfl

theorem eq_name_of_not_un : ∀ {v : Pt N A}, ¬ v.un → ∃ n, v = name n
  | name n, _ => ⟨n, rfl⟩
  | root _, h => absurd trivial h
  | child _ _ _ _, h => absurd trivial h

theorem name_injective : Function.Injective (name : Fin N.c → Pt N A) := fun _ _ h => name.inj h

theorem child_ne (u : Pt N A) (k : Fin (nD φ)) (D : A) (tag : Fin a) : child u k D tag ≠ u :=
  fun h => by
    have := congrArg depth h
    simp [depth] at this

theorem child_child_ne (u : Pt N A) (k k' : Fin (nD φ)) (D D' : A) (tag tag' : Fin a) :
    child (child u k D tag) k' D' tag' ≠ u := fun h => by
  have := congrArg depth h
  simp only [depth] at this
  omega

end Pt

variable [Fintype σ.Sym]

section Model

open Classical

variable (N : Names φ a) (A : Finset (Desc φ N.c))

/-- The witness condition of step 3 at a point. -/
def WitP : Pt N A → (k : Fin (nD φ)) → (Fin (((dias φ).get k).1 + 2) → Entry N) → Facts N → Prop
  | .name n, k, t, F => WitNP N ↑A n k t F
  | .root D, k, t, F => WitDP N ↑A D.1 k t F
  | .child _ _ D _, k, t, F => WitDP N ↑A D.1 k t F

/-- The chosen witness of the obligation `(u, k)`. -/
noncomputable def wit (u : Pt N A) (k : Fin (nD φ)) :
    (Fin (((dias φ).get k).1 + 2) → Entry N) × Facts N :=
  Classical.epsilon fun p => WitP N A u k p.1 p.2

/-- The point realizing an entry of the witness of the obligation `(u, k)`. -/
noncomputable def pos (u : Pt N A) (k : Fin (nD φ)) : Entry N → Pt N A
  | none => u
  | some (.inl n) => .name n
  | some (.inr p) => if h : p.1 ∈ A then .child u k ⟨p.1, h⟩ p.2 else u

/-- The support of the witness of the obligation `(u, k)`. -/
noncomputable def supp (u : Pt N A) (k : Fin (nD φ)) : Set (Pt N A) :=
  pos N A u k '' Set.range (wit N A u k).1

/-- The facts of the witness of the obligation `(u, k)`. -/
noncomputable def ofact (u : Pt N A) (k : Fin (nD φ)) (R : σ.Sym)
    (h : Fin (σ.nargs R + 2) → Pt N A) : Prop :=
  ∃ h' : Fin (σ.nargs R + 2) → Entry N, Set.range h' = Set.range (wit N A u k).1 ∧
    h = pos N A u k ∘ h' ∧ (wit N A u k).2 R h' = true

/-- Admissible facts chosen on an entry set. -/
noncomputable def fourth (S : Set (Pt N A)) :
    ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Pt N A) → Prop :=
  Classical.epsilon fun f => AdmOn φ S Pt.ty f

/-- The facts about the tuples with entry set `S`. -/
noncomputable def Fact (S : Set (Pt N A)) (R : σ.Sym) (h : Fin (σ.nargs R + 2) → Pt N A) : Prop :=
  if ∀ v ∈ S, ¬ v.un then
    ∃ h' : Fin (σ.nargs R + 2) → Fin N.c, h = Pt.name ∘ h' ∧ N.NR R h' = true
  else if ∃ v ∈ S, v.un ∧ ∀ w ∈ S, w.un → w = v then
    ∃ v ∈ S, v.un ∧ v.desc.2 R (Pt.lift ∘ h) = true
  else if ∃ (u : Pt N A) (k : Fin (nD φ)), holds φ u.ty (diaOf φ k) ∧ supp N A u k = S then
    ∃ (u : Pt N A) (k : Fin (nD φ)), holds φ u.ty (diaOf φ k) ∧ supp N A u k = S ∧
      ofact N A u k R h
  else fourth N A S R h

/-- The hypotheses of soundness: names passing step 1 and a set of candidate descriptions closed
under witnesses that passes the final checks. -/
structure Good : Prop where
  valid : Valid1 φ a N
  cand : A ⊆ Cand N
  sup : ∀ D ∈ A, Supported N ↑A D
  fin : FinalN N ↑A

variable {N A}

/-- At least two unnamed points. -/
def TwoUn (S : Set (Pt N A)) : Prop := ∃ v w, v ∈ S ∧ w ∈ S ∧ v.un ∧ w.un ∧ v ≠ w

/-! ### Witnesses and their supports -/

theorem wit_spec (hG : Good N A) {u : Pt N A} {k : Fin (nD φ)} (hk : holds φ u.ty (diaOf φ k)) :
    WitP N A u k (wit N A u k).1 (wit N A u k).2 := by
  have hex : ∃ p : (Fin (((dias φ).get k).1 + 2) → Entry N) × Facts N, WitP N A u k p.1 p.2 := by
    cases u with
    | name n =>
      obtain ⟨t, F, h⟩ := hG.fin.1 n k hk
      exact ⟨(t, F), h⟩
    | root D =>
      obtain ⟨t, F, h⟩ := hG.sup D.1 D.2 k hk
      exact ⟨(t, F), h⟩
    | child v k' D tag =>
      obtain ⟨t, F, h⟩ := hG.sup D.1 D.2 k hk
      exact ⟨(t, F), h⟩
  exact Classical.epsilon_spec hex

omit [Fintype σ.Sym] in
theorem WitP.cases {u : Pt N A} {k : Fin (nD φ)} {t : Fin (((dias φ).get k).1 + 2) → Entry N}
    {F : Facts N} (hW : WitP N A u k t F) :
    (∃ n, u = .name n ∧ WitNP N ↑A n k t F) ∨ (u.un ∧ WitDP N ↑A u.desc k t F) := by
  cases u with
  | name n => exact Or.inl ⟨n, rfl, hW⟩
  | root D => exact Or.inr ⟨trivial, hW⟩
  | child v k' D tag => exact Or.inr ⟨trivial, hW⟩

omit [Fintype σ.Sym] in
theorem WitP.basic {u : Pt N A} {k : Fin (nD φ)} {t : Fin (((dias φ).get k).1 + 2) → Entry N}
    {F : Facts N} (hW : WitP N A u k t F) :
    t 0 = none ∧ (∀ j p, t j = some (.inr p) → p.1 ∈ A) ∧
      ∀ l, holds φ (tyE N u.ty (t l.succ)) (((dias φ).get k).2.2 l) := by
  rcases hW.cases with ⟨n, rfl, h⟩ | ⟨hu, h⟩
  · exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  · rw [Pt.ty_of_un hu]
    exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem pos_inr {u : Pt N A} {k : Fin (nD φ)} {p : Desc φ N.c × Fin a} (hp : p.1 ∈ A) :
    pos N A u k (some (.inr p)) = .child u k ⟨p.1, hp⟩ p.2 :=
  dite_eq_left hp

theorem pos_inr_not {u : Pt N A} {k : Fin (nD φ)} {p : Desc φ N.c × Fin a} (hp : p.1 ∉ A) :
    pos N A u k (some (.inr p)) = u :=
  dite_eq_right hp

theorem pos_injOn {u : Pt N A} {k : Fin (nD φ)} {t : Fin (((dias φ).get k).1 + 2) → Entry N}
    {F : Facts N} (hW : WitP N A u k t F) : Set.InjOn (pos N A u k) (Set.range t) := by
  obtain ⟨_, hfr, _⟩ := hW.basic
  have hnm : ∀ j n, t j = some (.inl n) → u ≠ .name n := by
    intro j n hj hu
    rcases hW.cases with ⟨n', rfl, h⟩ | ⟨hu', _⟩
    · exact h.2.1 j n hj (Pt.name.inj hu).symm
    · rw [hu] at hu'
      exact hu'
  rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ h
  rcases hj : t j with _ | (n | p)
  · rcases hj' : t j' with _ | (n' | p')
    · rfl
    · rw [hj, hj'] at h
      change u = Pt.name n' at h
      exact absurd h (hnm j' n' hj')
    · rw [hj, hj', pos_inr (hfr j' p' hj')] at h
      change u = _ at h
      exact absurd h.symm (Pt.child_ne _ _ _ _)
  · rcases hj' : t j' with _ | (n' | p')
    · rw [hj, hj'] at h
      change Pt.name n = u at h
      exact absurd h.symm (hnm j n hj)
    · rw [hj, hj'] at h
      change Pt.name n = Pt.name n' at h
      rw [Pt.name.inj h]
    · rw [hj, hj', pos_inr (hfr j' p' hj')] at h
      change Pt.name n = _ at h
      cases h
  · rcases hj' : t j' with _ | (n' | p')
    · rw [hj, hj', pos_inr (hfr j p hj)] at h
      change _ = u at h
      exact absurd h (Pt.child_ne _ _ _ _)
    · rw [hj, hj', pos_inr (hfr j p hj)] at h
      change _ = Pt.name n' at h
      cases h
    · rw [hj, hj', pos_inr (hfr j p hj), pos_inr (hfr j' p' hj')] at h
      obtain ⟨_, _, hD, htag⟩ := Pt.child.inj h
      have : p = p' := Prod.ext (congrArg Subtype.val hD) htag
      rw [this]

theorem ty_pos {u : Pt N A} {k : Fin (nD φ)} {t : Fin (((dias φ).get k).1 + 2) → Entry N}
    {F : Facts N} (hW : WitP N A u k t F) :
    ∀ e ∈ Set.range t, (pos N A u k e).ty = tyE N u.ty e := by
  obtain ⟨_, hfr, _⟩ := hW.basic
  rintro _ ⟨j, rfl⟩
  rcases hj : t j with _ | (n | p)
  · rfl
  · rfl
  · rw [pos_inr (hfr j p hj)]
    rfl

theorem mem_supp {u : Pt N A} {k : Fin (nD φ)} {v : Pt N A} (hv : v ∈ supp N A u k) :
    v = u ∨ (∃ n, v = .name n) ∨ ∃ D tag, v = .child u k D tag := by
  obtain ⟨e, _, rfl⟩ := hv
  rcases e with _ | (n | p)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨n, rfl⟩)
  · by_cases hp : p.1 ∈ A
    · rw [pos_inr hp]
      exact Or.inr (Or.inr ⟨_, _, rfl⟩)
    · rw [pos_inr_not hp]
      exact Or.inl rfl

theorem exists_child {u : Pt N A} {k : Fin (nD φ)} (h2 : TwoUn (supp N A u k)) :
    ∃ D tag, Pt.child u k D tag ∈ supp N A u k := by
  obtain ⟨v, w, hv, hw, hvu, hwu, hne⟩ := h2
  have key : ∀ x ∈ supp N A u k, x.un → x ≠ u → ∃ D tag, Pt.child u k D tag ∈ supp N A u k := by
    intro x hx hxu hxne
    rcases mem_supp hx with h | ⟨n, rfl⟩ | ⟨D, tag, rfl⟩
    · exact absurd h hxne
    · exact False.elim hxu
    · exact ⟨D, tag, hx⟩
  by_cases hvu' : v = u
  · exact key w hw hwu fun h => hne (hvu'.trans h.symm)
  · exact key v hv hvu hvu'

/-- **A support with two unnamed points determines its obligation.** -/
theorem supp_unique {u u' : Pt N A} {k k' : Fin (nD φ)} (h2 : TwoUn (supp N A u k))
    (heq : supp N A u k = supp N A u' k') : u = u' ∧ k = k' := by
  obtain ⟨D, tag, hc⟩ := exists_child h2
  obtain ⟨D', tag', hc'⟩ := exists_child (heq ▸ h2 : TwoUn (supp N A u' k'))
  rw [heq] at hc
  rw [← heq] at hc'
  rcases mem_supp hc with h | ⟨n, h⟩ | ⟨D₁, tag₁, h⟩
  · subst h
    rcases mem_supp hc' with h' | ⟨n, h'⟩ | ⟨D₂, tag₂, h'⟩
    · exact absurd h' (Pt.child_child_ne _ _ _ _ _ _ _)
    · cases h'
    · obtain ⟨h'', _⟩ := Pt.child.inj h'
      exact absurd h'' (Pt.child_ne _ _ _ _)
  · cases h
  · obtain ⟨h₁, h₂, _⟩ := Pt.child.inj h
    exact ⟨h₁, h₂⟩

theorem un_of_empty {u : Pt N A} {k : Fin (nD φ)} (hf : freshSet (wit N A u k).1 = ∅) :
    ∀ v ∈ supp N A u k, v.un → v = u := by
  rintro v ⟨e, ⟨j, hj⟩, rfl⟩ hvu
  rcases e with _ | (n | p)
  · rfl
  · exact False.elim hvu
  · exact absurd (hf ▸ mem_freshSet hj) (Set.notMem_empty _)

theorem un_of_single {u : Pt N A} {k : Fin (nD φ)} {p : Desc φ N.c × Fin a}
    (hf : freshSet (wit N A u k).1 = {some (.inr p)}) :
    ∀ v ∈ supp N A u k, v.un → v = u ∨ v = pos N A u k (some (.inr p)) := by
  rintro v ⟨e, ⟨j, hj⟩, rfl⟩ hvu
  rcases e with _ | (n | p')
  · exact Or.inl rfl
  · exact False.elim hvu
  · have hm := mem_freshSet hj
    rw [hf, Set.mem_singleton_iff] at hm
    rw [hm]
    exact Or.inr rfl

theorem two_of_many {u : Pt N A} {k : Fin (nD φ)}
    (hW : WitP N A u k (wit N A u k).1 (wit N A u k).2)
    (hf : 1 < (freshSet (wit N A u k).1).encard) : TwoUn (supp N A u k) := by
  obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := Set.one_lt_encard_iff.1 hf
  obtain ⟨⟨j₁, hj₁⟩, p₁, rfl⟩ := he₁
  obtain ⟨⟨j₂, hj₂⟩, p₂, rfl⟩ := he₂
  have hinj := pos_injOn hW
  obtain ⟨_, hfr, _⟩ := hW.basic
  refine ⟨pos N A u k (some (.inr p₁)), pos N A u k (some (.inr p₂)), ⟨_, ⟨j₁, hj₁⟩, rfl⟩,
    ⟨_, ⟨j₂, hj₂⟩, rfl⟩, ?_, ?_, fun h => hne (hinj ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h)⟩
  · rw [pos_inr (hfr j₁ p₁ hj₁)]
    trivial
  · rw [pos_inr (hfr j₂ p₂ hj₂)]
    trivial

theorem two_of_nonempty {u : Pt N A} {k : Fin (nD φ)}
    (hW : WitP N A u k (wit N A u k).1 (wit N A u k).2) (hu : u.un)
    (hf : (freshSet (wit N A u k).1).Nonempty) : TwoUn (supp N A u k) := by
  obtain ⟨_, ⟨j, hj⟩, p, rfl⟩ := hf
  obtain ⟨h0, hfr, _⟩ := hW.basic
  refine ⟨u, pos N A u k (some (.inr p)), ⟨none, ⟨0, h0⟩, rfl⟩, ⟨_, ⟨j, hj⟩, rfl⟩, hu, ?_, ?_⟩
  · rw [pos_inr (hfr j p hj)]
    trivial
  · rw [pos_inr (hfr j p hj)]
    exact (Pt.child_ne _ _ _ _).symm

/-- A witness whose support contains two unnamed points uses chosen admissible facts. -/
theorem chosen_of_two (hG : Good N A) {u : Pt N A} {k : Fin (nD φ)}
    (hk : holds φ u.ty (diaOf φ k)) (h2 : TwoUn (supp N A u k)) :
    fsem (ffact (wit N A u k).2) ((dias φ).get k).2.1 (wit N A u k).1 ∧
      AdmOn φ (Set.range (wit N A u k).1) (tyE N u.ty) (ffact (wit N A u k).2) := by
  have hW := wit_spec hG hk
  rcases hW.cases with ⟨n, rfl, h⟩ | ⟨hu, h⟩
  · rcases h.2.2.2.2 with ⟨hf, _⟩ | ⟨p, hf, _⟩ | ⟨_, hT, hadm⟩
    · exfalso
      obtain ⟨v, _, hv, _, hvu, _, _⟩ := h2
      have := un_of_empty hf v hv hvu
      rw [this] at hvu
      exact hvu
    · exfalso
      obtain ⟨v, w, hv, hw, hvu, hwu, hne⟩ := h2
      have hv' : v = pos N A (Pt.name n) k (some (.inr p)) := by
        rcases un_of_single hf v hv hvu with h1 | h1
        · rw [h1] at hvu
          exact False.elim hvu
        · exact h1
      have hw' : w = pos N A (Pt.name n) k (some (.inr p)) := by
        rcases un_of_single hf w hw hwu with h1 | h1
        · rw [h1] at hwu
          exact False.elim hwu
        · exact h1
      exact hne (hv'.trans hw'.symm)
    · exact ⟨hT, hadm⟩
  · rcases h.2.2.2 with ⟨hf, _⟩ | ⟨_, hT, hadm⟩
    · exfalso
      obtain ⟨v, w, hv, hw, hvu, hwu, hne⟩ := h2
      exact hne ((un_of_empty hf v hv hvu).trans (un_of_empty hf w hw hwu).symm)
    · rw [Pt.ty_of_un hu]
      exact ⟨hT, hadm⟩

/-! ### The four kinds of facts -/

theorem fact_one {S : Set (Pt N A)} (h1 : ∀ v ∈ S, ¬ v.un) (R : σ.Sym)
    (h : Fin (σ.nargs R + 2) → Pt N A) :
    Fact N A S R h ↔ ∃ h' : Fin (σ.nargs R + 2) → Fin N.c, h = Pt.name ∘ h' ∧ N.NR R h' = true := by
  unfold Fact
  rw [ite_eq_left h1]

theorem fact_two {S : Set (Pt N A)} {v : Pt N A} (hv : v ∈ S) (hu : v.un)
    (hone : ∀ w ∈ S, w.un → w = v) (R : σ.Sym) (h : Fin (σ.nargs R + 2) → Pt N A) :
    Fact N A S R h ↔ v.desc.2 R (Pt.lift ∘ h) = true := by
  have h1 : ¬ ∀ w ∈ S, ¬ w.un := fun h' => h' v hv hu
  have h2 : ∃ w ∈ S, w.un ∧ ∀ x ∈ S, x.un → x = w := ⟨v, hv, hu, hone⟩
  unfold Fact
  rw [ite_eq_right h1, ite_eq_left h2]
  constructor
  · rintro ⟨w, hw, hwu, hd⟩
    rwa [hone w hw hwu] at hd
  · intro hd
    exact ⟨v, hv, hu, hd⟩

omit [Fintype σ.Sym] in
theorem not_one_of_two {S : Set (Pt N A)} (h2 : TwoUn S) : ¬ ∀ v ∈ S, ¬ v.un := by
  obtain ⟨v, _, hv, _, hvu, _, _⟩ := h2
  exact fun h => h v hv hvu

omit [Fintype σ.Sym] in
theorem not_unique_of_two {S : Set (Pt N A)} (h2 : TwoUn S) :
    ¬ ∃ v ∈ S, v.un ∧ ∀ w ∈ S, w.un → w = v := by
  obtain ⟨v, w, hv, hw, hvu, hwu, hne⟩ := h2
  rintro ⟨x, _, _, hx⟩
  exact hne ((hx v hv hvu).trans (hx w hw hwu).symm)

theorem fact_three {S : Set (Pt N A)} {u : Pt N A} {k : Fin (nD φ)} (h2 : TwoUn S)
    (hk : holds φ u.ty (diaOf φ k)) (hS : supp N A u k = S) (R : σ.Sym)
    (h : Fin (σ.nargs R + 2) → Pt N A) : Fact N A S R h ↔ ofact N A u k R h := by
  have h3 : ∃ (u : Pt N A) (k : Fin (nD φ)), holds φ u.ty (diaOf φ k) ∧ supp N A u k = S :=
    ⟨u, k, hk, hS⟩
  unfold Fact
  rw [ite_eq_right (not_one_of_two h2), ite_eq_right (not_unique_of_two h2), ite_eq_left h3]
  constructor
  · rintro ⟨u', k', _, hS', ho⟩
    obtain ⟨rfl, rfl⟩ := supp_unique (hS ▸ h2 : TwoUn (supp N A u k)) (hS.trans hS'.symm)
    exact ho
  · intro ho
    exact ⟨u, k, hk, hS, ho⟩

theorem fact_four {S : Set (Pt N A)} (h2 : TwoUn S)
    (h3 : ¬ ∃ (u : Pt N A) (k : Fin (nD φ)), holds φ u.ty (diaOf φ k) ∧ supp N A u k = S) :
    Fact N A S = fourth N A S := by
  funext R h
  unfold Fact
  rw [ite_eq_right (not_one_of_two h2), ite_eq_right (not_unique_of_two h2), ite_eq_right h3]

theorem ofact_pos {u : Pt N A} {k : Fin (nD φ)}
    (hinj : Set.InjOn (pos N A u k) (Set.range (wit N A u k).1)) {R : σ.Sym}
    {h' : Fin (σ.nargs R + 2) → Entry N} (hr : Set.range h' = Set.range (wit N A u k).1) :
    ofact N A u k R (pos N A u k ∘ h') ↔ (wit N A u k).2 R h' = true := by
  have hm : ∀ i, h' i ∈ Set.range (wit N A u k).1 := fun i => hr ▸ Set.mem_range_self i
  constructor
  · rintro ⟨h'', hr'', heq, hF⟩
    have hm' : ∀ i, h'' i ∈ Set.range (wit N A u k).1 := fun i => hr'' ▸ Set.mem_range_self i
    have : h' = h'' := funext fun i => hinj (hm i) (hm' i) (congrFun heq i)
    rw [this]
    exact hF
  · intro hF
    exact ⟨h', hr, rfl, hF⟩

/-! ### Admissible facts exist on every entry set -/

/-- **Lemma `mod:lem:hall` and the exclusions of step 1**: every entry set has admissible facts. -/
theorem exists_adm (ha : ∀ k : Fin (nD φ), ((dias φ).get k).1 + 2 ≤ a) (hG : Good N A)
    (S : Set (Pt N A)) :
    ∃ f : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → Pt N A) → Prop, AdmOn φ S Pt.ty f := by
  by_cases hS : ∃ (k : Fin (nD φ)) (t : Fin (((dias φ).get k).1 + 2) → Pt N A), Set.range t = S
  swap
  · exact ⟨fun _ _ => False, fun k t hr => absurd ⟨k, t, hr⟩ hS⟩
  obtain ⟨k₀, t₀, hr₀⟩ := hS
  have hfin : S.Finite := hr₀ ▸ Set.finite_range t₀
  have hcard : hfin.toFinset.card ≤ a := by
    have h1 : hfin.toFinset = Finset.univ.image t₀ := by
      ext x
      simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and, ← hr₀,
        Set.mem_range]
    rw [h1]
    calc (Finset.univ.image t₀).card
        ≤ (Finset.univ : Finset (Fin (((dias φ).get k₀).1 + 2))).card := Finset.card_image_le
      _ = ((dias φ).get k₀).1 + 2 := by simp
      _ ≤ a := ha k₀
  set s := hfin.toFinset with hs
  let e : Fin s.card → Pt N A := fun j => (s.equivFin.symm j).1
  have he : Function.Injective e := fun j j' h => s.equivFin.symm.injective (Subtype.ext h)
  have hre : e '' Set.univ = S := by
    ext x
    constructor
    · rintro ⟨j, _, rfl⟩
      exact hfin.mem_toFinset.1 (s.equivFin.symm j).2
    · intro hx
      refine ⟨s.equivFin ⟨x, hfin.mem_toFinset.2 hx⟩, Set.mem_univ _, ?_⟩
      simp [e]
  have hdg : ∃ dg, Admissible φ (Pt.ty ∘ e) dg := by
    by_contra hno
    obtain ⟨sel, hsel, hβ⟩ := (hall_family (Pt.ty ∘ e)).1 hno
    have hlt : s.card < a + 1 := by omega
    obtain ⟨hJne, hJlt⟩ := hG.valid.hallJ ⟨s.card, hlt⟩ sel hsel
    have hname : ∀ j : Fin s.card, j ∈ N.J ⟨s.card, hlt⟩ sel → ∃ n, e j = Pt.name n := by
      intro j hj
      by_contra hn
      have hu : (e j).un := by
        by_contra hu'
        exact hn (Pt.eq_name_of_not_un hu')
      have hok : DescOK N (e j).desc := (Finset.mem_filter.1 (hG.cand (Pt.desc_mem hu))).2
      apply hok.excl ⟨s.card, hlt⟩ sel hsel
      refine ⟨j, hj, ?_⟩
      have := hβ j
      rw [Function.comp_apply, Pt.ty_of_un hu] at this
      exact this
    obtain ⟨j₀, hj₀⟩ := hJne
    obtain ⟨n₀, _⟩ := hname j₀ hj₀
    have : Nonempty (Fin N.c) := ⟨n₀⟩
    choose! g hg using hname
    refine absurd hJlt (not_lt.2 (Finset.card_le_card_of_injOn g (fun j hj => ?_)
      (fun j hj j' hj' hgg => ?_)))
    · rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, j, hj, ?_⟩
      have := hβ j
      rw [Function.comp_apply, hg j hj] at this
      exact this
    · apply he
      rw [hg j hj, hg j' hj', hgg]
  obtain ⟨dg, hdg⟩ := hdg
  have hfact : ∀ R (h' : Fin (σ.nargs R + 2) → Fin s.card), Set.range h' = Set.univ →
      ((∃ h'' : Fin (σ.nargs R + 2) → Fin s.card, e ∘ h' = e ∘ h'' ∧ dg R h'' = true) ↔
        dgFact dg R h') := by
    intro R h' _
    constructor
    · rintro ⟨h'', heq, hd⟩
      have : h' = h'' := funext fun i => he (congrFun heq i)
      rw [this]
      exact hd
    · intro hd
      exact ⟨h', rfl, hd⟩
  have := AdmOn.map (ty := Pt.ty ∘ e) (fact := dgFact dg) (ty' := Pt.ty)
    (fact' := fun R h => ∃ h'' : Fin (σ.nargs R + 2) → Fin s.card, h = e ∘ h'' ∧ dg R h'' = true)
    e he.injOn (fun _ _ => rfl) hfact ((admissible_iff _ _).1 hdg)
  rw [hre] at this
  exact ⟨_, this⟩

/-- **Admissibility.** The facts on every entry set are admissible. -/
theorem adm_fact (ha : ∀ k : Fin (nD φ), ((dias φ).get k).1 + 2 ≤ a) (hG : Good N A)
    (S : Set (Pt N A)) : AdmOn φ S Pt.ty (Fact N A S) := by
  by_cases h1 : ∀ v ∈ S, ¬ v.un
  · have hS : Pt.name '' {n : Fin N.c | Pt.name n ∈ S} = S := by
      ext v
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact hn
      · intro hv
        obtain ⟨n, rfl⟩ := Pt.eq_name_of_not_un (h1 v hv)
        exact ⟨n, hv, rfl⟩
    have hfact : ∀ R (h' : Fin (σ.nargs R + 2) → Fin N.c),
        Set.range h' = {n : Fin N.c | Pt.name n ∈ S} →
        (Fact N A S R (Pt.name ∘ h') ↔ nfact N R h') := by
      intro R h' _
      rw [fact_one h1]
      constructor
      · rintro ⟨h'', heq, hNR⟩
        have : h' = h'' := funext fun i => Pt.name.inj (congrFun heq i)
        rw [this]
        exact hNR
      · intro hNR
        exact ⟨h', rfl, hNR⟩
    have := AdmOn.map (ty := N.nt) (ty' := Pt.ty) Pt.name Pt.name_injective.injOn
      (fun _ _ => rfl) hfact (hG.valid.adm _)
    rwa [hS] at this
  by_cases h2 : ∃ v ∈ S, v.un ∧ ∀ w ∈ S, w.un → w = v
  · obtain ⟨v, hv, hu, hone⟩ := h2
    have hdesc : DescOK N v.desc := (Finset.mem_filter.1 (hG.cand (Pt.desc_mem hu))).2
    have hinj : Set.InjOn Pt.lift S := by
      intro x hx y hy hxy
      by_cases hxu : x.un
      · have hyu : y.un := by
          by_contra hyu
          obtain ⟨n, rfl⟩ := Pt.eq_name_of_not_un hyu
          rw [Pt.lift_eq_none hxu] at hxy
          cases hxy
        rw [hone x hx hxu, hone y hy hyu]
      · obtain ⟨n, rfl⟩ := Pt.eq_name_of_not_un hxu
        by_cases hyu : y.un
        · rw [Pt.lift_eq_none hyu] at hxy
          cases hxy
        · obtain ⟨n', rfl⟩ := Pt.eq_name_of_not_un hyu
          cases hxy
          rfl
    have hty : ∀ x ∈ S, tyX N v.desc x.lift = x.ty := by
      intro x hx
      by_cases hxu : x.un
      · rw [hone x hx hxu, Pt.lift_eq_none hu, Pt.ty_of_un hu]
        rfl
      · obtain ⟨n, rfl⟩ := Pt.eq_name_of_not_un hxu
        rfl
    have hnone : none ∈ Pt.lift '' S := ⟨v, hv, Pt.lift_eq_none hu⟩
    exact AdmOn.comp (ty' := tyX N v.desc) (fact' := xfact v.desc) Pt.lift hinj hty
      (fun R h' _ => (fact_two hv hu hone R h').symm) (hdesc.adm _ hnone)
  have h2' : TwoUn S := by
    obtain ⟨v, hv, hvu⟩ : ∃ v ∈ S, v.un := by
      by_contra h
      push_neg at h
      exact h1 h
    have : ∃ w ∈ S, w.un ∧ w ≠ v := by
      by_contra h
      push_neg at h
      exact h2 ⟨v, hv, hvu, fun w hw hwu => h w hw hwu⟩
    obtain ⟨w, hw, hwu, hne⟩ := this
    exact ⟨v, w, hv, hw, hvu, hwu, hne.symm⟩
  by_cases h3 : ∃ (u : Pt N A) (k : Fin (nD φ)), holds φ u.ty (diaOf φ k) ∧ supp N A u k = S
  · obtain ⟨u, k, hk, rfl⟩ := h3
    have hW := wit_spec hG hk
    obtain ⟨_, hadm⟩ := chosen_of_two hG hk h2'
    have hfact : ∀ R (h' : Fin (σ.nargs R + 2) → Entry N),
        Set.range h' = Set.range (wit N A u k).1 →
        (Fact N A (supp N A u k) R (pos N A u k ∘ h') ↔ ffact (wit N A u k).2 R h') := by
      intro R h' hr
      rw [fact_three h2' hk rfl]
      exact ofact_pos (pos_injOn hW) hr
    exact AdmOn.map (pos N A u k) (pos_injOn hW) (ty_pos hW) hfact hadm
  · rw [fact_four h2' h3]
    exact Classical.epsilon_spec (exists_adm ha hG S)

/-! ### Witnesses for true diamonds -/

theorem fsem_supp (hG : Good N A) {u : Pt N A} {k : Fin (nD φ)}
    (hk : holds φ u.ty (diaOf φ k)) :
    fsem (Fact N A (supp N A u k)) ((dias φ).get k).2.1 (pos N A u k ∘ (wit N A u k).1) := by
  have hW := wit_spec hG hk
  have hinj := pos_injOn hW
  obtain ⟨h0, hfr, _⟩ := hW.basic
  by_cases h2 : TwoUn (supp N A u k)
  · obtain ⟨hT, _⟩ := chosen_of_two hG hk h2
    refine (fsem_comp (fact := ffact (wit N A u k).2) (fact' := Fact N A (supp N A u k))
      (pos N A u k) _ _ hinj fun R h' hr => ?_).2 hT
    rw [fact_three h2 hk rfl]
    exact ofact_pos hinj hr
  rcases hW.cases with ⟨n, rfl, h⟩ | ⟨hu, h⟩
  · rcases h.2.2.2.2 with ⟨hf, hT⟩ | ⟨p, hf, hT⟩ | ⟨hf, _, _⟩
    · have h1 : ∀ v ∈ supp N A (Pt.name n) k, ¬ v.un := fun v hv hvu => by
        have := un_of_empty hf v hv hvu
        rw [this] at hvu
        exact hvu
      refine (fsem_comp (fact := pfN0 N n) (fact' := Fact N A (supp N A (Pt.name n) k))
        (pos N A (Pt.name n) k) _ _ hinj fun R h' hr => ?_).2 hT
      rw [fact_one h1]
      have hcomp : pos N A (Pt.name n) k ∘ h' = Pt.name ∘ (nameOf N n ∘ h') := by
        funext i
        obtain ⟨j, hj⟩ : h' i ∈ Set.range (wit N A (Pt.name n) k).1 :=
          hr ▸ Set.mem_range_self i
        simp only [Function.comp]
        rw [← hj]
        rcases he : (wit N A (Pt.name n) k).1 j with _ | (n' | p)
        · rfl
        · rfl
        · exact absurd (hf ▸ mem_freshSet he) (Set.notMem_empty _)
      rw [hcomp]
      constructor
      · rintro ⟨h'', heq, hNR⟩
        have : nameOf N n ∘ h' = h'' := funext fun i => Pt.name.inj (congrFun heq i)
        show N.NR R (nameOf N n ∘ h') = true
        rw [this]
        exact hNR
      · intro hNR
        exact ⟨_, rfl, hNR⟩
    · obtain ⟨⟨j, hj⟩, _⟩ : some (.inr p) ∈ freshSet (wit N A (Pt.name n) k).1 :=
        hf ▸ Set.mem_singleton _
      have hp := hfr j p hj
      have hv : pos N A (Pt.name n) k (some (.inr p)) ∈ supp N A (Pt.name n) k :=
        ⟨_, ⟨j, hj⟩, rfl⟩
      have hvu : (pos N A (Pt.name n) k (some (.inr p))).un := by
        rw [pos_inr hp]
        trivial
      have hone : ∀ w ∈ supp N A (Pt.name n) k, w.un →
          w = pos N A (Pt.name n) k (some (.inr p)) := by
        intro w hw hwu
        rcases un_of_single hf w hw hwu with h1 | h1
        · rw [h1] at hwu
          exact False.elim hwu
        · exact h1
      refine (fsem_comp (fact := pfN1 N n p.1) (fact' := Fact N A (supp N A (Pt.name n) k))
        (pos N A (Pt.name n) k) _ _ hinj fun R h' hr => ?_).2 hT
      rw [fact_two hv hvu hone, pos_inr hp]
      have hcomp : Pt.lift ∘ (pos N A (Pt.name n) k ∘ h') = liftN N n ∘ h' := by
        funext i
        obtain ⟨j', hj'⟩ : h' i ∈ Set.range (wit N A (Pt.name n) k).1 :=
          hr ▸ Set.mem_range_self i
        simp only [Function.comp]
        rw [← hj']
        rcases he : (wit N A (Pt.name n) k).1 j' with _ | (n' | p')
        · rfl
        · rfl
        · rw [pos_inr (hfr j' p' he)]
          rfl
      rw [hcomp]
      rfl
    · exact absurd (two_of_many hW hf) h2
  · rcases h.2.2.2 with ⟨hf, hT⟩ | ⟨hf, _, _⟩
    · have hv : u ∈ supp N A u k := ⟨none, ⟨0, h0⟩, rfl⟩
      refine (fsem_comp (fact := pfD N u.desc) (fact' := Fact N A (supp N A u k))
        (pos N A u k) _ _ hinj fun R h' hr => ?_).2 hT
      rw [fact_two hv hu (un_of_empty hf)]
      have hcomp : Pt.lift ∘ (pos N A u k ∘ h') = liftD N ∘ h' := by
        funext i
        obtain ⟨j', hj'⟩ : h' i ∈ Set.range (wit N A u k).1 := hr ▸ Set.mem_range_self i
        simp only [Function.comp]
        rw [← hj']
        rcases he : (wit N A u k).1 j' with _ | (n' | p')
        · exact Pt.lift_eq_none hu
        · rfl
        · exact absurd (hf ▸ mem_freshSet he) (Set.notMem_empty _)
      rw [hcomp]
      rfl
    · exact absurd (two_of_nonempty hW hu hf) h2

/-- **Witnesses.** Every true diamond is realized by the witness of its obligation. -/
theorem realized (hG : Good N A) (u : Pt N A) (k : Fin (nD φ)) (hk : holds φ u.ty (diaOf φ k)) :
    Realized Pt.ty (Fact N A) u ((dias φ).get k) := by
  have hW := wit_spec hG hk
  obtain ⟨h0, _, hl⟩ := hW.basic
  refine ⟨pos N A u k ∘ (wit N A u k).1, ?_, ?_, fun l => ?_⟩
  · simp only [Function.comp, h0]
    rfl
  · rw [Set.range_comp]
    exact fsem_supp hG hk
  · simp only [Function.comp]
    rw [ty_pos hW _ ⟨l.succ, rfl⟩]
    exact hl l

end Model

open Classical in
/-- **Soundness of the certificates.** If the names pass step 1 and some set of candidate
descriptions is closed under witnesses and passes the final checks, then `φ` is satisfiable. -/
theorem sound (ha : ∀ k : Fin (nD φ), ((dias φ).get k).1 + 2 ≤ a) {N : Names φ a}
    (hV : Valid1 φ a N) (hP : Passes N) : Satisfiable.{u} φ := by
  obtain ⟨A, hA, hsup, hF⟩ := hP
  have hG : Good N A := ⟨hV, hA, hsup, hF⟩
  have hcons : ∀ x : Pt N A, Consistent φ x.ty := by
    intro x
    cases x with
    | name n => exact hV.cons n
    | root D => exact (Finset.mem_filter.1 (hA D.2)).2.cons
    | child v k D tag => exact (Finset.mem_filter.1 (hA D.2)).2.cons
  have htruth := truth_of Pt.ty hcons (Fact N A) (adm_fact ha hG) fun x k hk => realized hG x k hk
  rcases hF.2 with ⟨n, hn⟩ | ⟨D, hD, hDφ⟩
  · exact satisfiable_ulift ⟨Pt N A, ⟨.name n⟩, factModel Pt.ty (Fact N A), .name n,
      (htruth φ (self_mem_subs φ) _).2 hn⟩
  · exact satisfiable_ulift ⟨Pt N A, ⟨.root ⟨D, hD⟩⟩, factModel Pt.ty (Fact N A), .root ⟨D, hD⟩,
      (htruth φ (self_mem_subs φ) _).2 hDφ⟩

end EqUp

end PBML

end OpenProblems
