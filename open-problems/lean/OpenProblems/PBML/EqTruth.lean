import OpenProblems.PBML.EqCert

/-!
# Truth in structures assembled from admissible facts

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:eq`, the closing
sentences of the soundness argument: "Admissibility protects false diamonds and the construction
witnesses true ones. Induction now realizes the labels."

Let every element `x` of a domain carry a consistent Boolean type `ty x`, and let `Fact S` give
the atomic facts about the tuples whose entry set is `S`. The model `factModel` puts a tuple `h`
into `R` iff `Fact (range h) R h`. If the facts on every entry set are admissible at the given
types and every true diamond at `x` has a tuple starting at `x` on which the term holds and whose
argument positions carry the required labels, then every listed subformula is true at `x` iff it
belongs to `ty x` (`truth_of`).

The file also contains `AdmOn.map`, the transport of admissibility to the image of a map
injective on the entry set, and the case distinction `fresh_cases` on the fresh entries of a
witness tuple.
-/

universe u v w

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model swapLast)

namespace EqUp

open _root_.OpenProblems.PBML.Small (subs self_mem_subs)

variable {σ : Sig} {φ : Fml σ}

/-- Transport of admissibility to the image of a map injective on the entry set. -/
theorem AdmOn.map {E : Type v} {E' : Type w} {S : Set E} {ty : E → BType φ}
    {ty' : E' → BType φ} {fact : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → E) → Prop}
    {fact' : ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → E') → Prop} (g : E → E')
    (hg : Set.InjOn g S) (hty : ∀ x ∈ S, ty' (g x) = ty x)
    (hfact : ∀ R (h' : Fin (σ.nargs R + 2) → E), Set.range h' = S →
      (fact' R (g ∘ h') ↔ fact R h'))
    (h : AdmOn φ S ty fact) : AdmOn φ (g '' S) ty' fact' := by
  intro k t' hr hT
  have hex : ∀ i, ∃ x ∈ S, g x = t' i := fun i => by
    have : t' i ∈ g '' S := hr ▸ ⟨i, rfl⟩
    exact this
  choose t ht hgt using hex
  have hcomp : g ∘ t = t' := funext hgt
  have hrt : Set.range t = S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact ht i
    · intro x hx
      have : g x ∈ Set.range t' := hr ▸ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hg (ht i) hx ((hgt i).trans hi)⟩
  have hT' : fsem fact ((dias φ).get k).2.1 t := by
    rw [← fsem_comp g _ t (by rw [hrt]; exact hg) fun R h' hh => hfact R h' (hh.trans hrt),
      hcomp]
    exact hT
  intro hn
  apply h k t hrt hT'
  have h0 : ty' (t' 0) = ty (t 0) := by rw [← hgt 0]; exact hty _ (ht 0)
  refine ⟨by rw [← h0]; exact hn.1, fun l => ?_⟩
  have hl : ty' (t' l.succ) = ty (t l.succ) := by rw [← hgt l.succ]; exact hty _ (ht _)
  rw [← hl]
  exact hn.2 l

/-- The fresh entries of a tuple: none, exactly one, or at least two. -/
theorem fresh_cases {a : ℕ} {n : ℕ} {N : Names φ a} (t : Fin n → Entry N) :
    freshSet t = ∅ ∨ (∃ p, freshSet t = {some (.inr p)}) ∨ 1 < (freshSet t).encard := by
  rcases Set.eq_empty_or_nonempty (freshSet t) with h | h
  · exact Or.inl h
  rcases h.exists_eq_singleton_or_nontrivial with ⟨x, hx⟩ | hnt
  · have hxm : x ∈ freshSet t := hx ▸ Set.mem_singleton x
    obtain ⟨p, rfl⟩ := hxm.2
    exact Or.inr (Or.inl ⟨p, hx⟩)
  · exact Or.inr (Or.inr (Set.one_lt_encard_iff_nontrivial.2 hnt))

theorem mem_freshSet {a : ℕ} {n : ℕ} {N : Names φ a} {t : Fin n → Entry N} {j : Fin n}
    {p : Desc φ N.c × Fin a} (h : t j = some (.inr p)) : some (.inr p) ∈ freshSet t :=
  ⟨⟨j, h⟩, p, rfl⟩

section Truth

variable {D : Type v}

/-- The model given by facts on entry sets and by Boolean types. -/
def factModel (ty : D → BType φ)
    (Fact : Set D → ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → D) → Prop) : Model σ D where
  rel R := {h | Fact (Set.range h) R h}
  val P := {x | holds φ (ty x) (.prop P)}

/-- A diamond record is realized at `x`: some tuple starting at `x` satisfies its term with the
given facts and carries its arguments. -/
def Realized (ty : D → BType φ) (Fact : Set D → ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → D) → Prop)
    (x : D) (r : DiaRec σ) : Prop :=
  ∃ t : Fin (r.1 + 2) → D, t 0 = x ∧ fsem (Fact (Set.range t)) r.2.1 t ∧
    ∀ l, holds φ (ty (t l.succ)) (r.2.2 l)

theorem diaOf_eq {k : Fin (nD φ)} {m : ℕ} {T : Term σ m} {args : Fin (m + 1) → Fml σ}
    (hk : (dias φ).get k = ⟨m, T, args⟩) : diaOf φ k = Fml.dia T args := by
  unfold diaOf
  rw [hk]

/-- **Truth lemma.** In the model given by admissible facts in which all true diamonds are
witnessed, a listed subformula is true at `x` iff it belongs to the type of `x`. -/
theorem truth_of (ty : D → BType φ) (hcons : ∀ x, Consistent φ (ty x))
    (Fact : Set D → ∀ R : σ.Sym, (Fin (σ.nargs R + 2) → D) → Prop)
    (hadm : ∀ S, AdmOn φ S ty (Fact S))
    (hwit : ∀ x (k : Fin (nD φ)), holds φ (ty x) (diaOf φ k) →
      Realized ty Fact x ((dias φ).get k)) :
    ∀ ψ : Fml σ, ψ ∈ subs φ → ∀ x, ψ.Sat (factModel ty Fact) x ↔ holds φ (ty x) ψ := by
  have hsem : ∀ {m : ℕ} (T : Term σ m) (b : Fin (m + 2) → D),
      b ∈ T.sem (factModel ty Fact) ↔ fsem (Fact (Set.range b)) T b := by
    intro m T b
    rw [sem_iff_fsem]
    exact fsem_congr T b fun R h' hr => by
      show Fact (Set.range h') R h' ↔ _
      rw [hr]
  intro ψ
  induction ψ with
  | prop P => intro _ x; exact Iff.rfl
  | neg ψ ih =>
    intro hmem x
    rw [holds_neg (hcons x) hmem]
    exact not_congr (ih (Small.mem_subs_neg hmem) x)
  | conj ψ χ ihψ ihχ =>
    intro hmem x
    rw [holds_conj (hcons x) hmem]
    exact and_congr (ihψ (Small.mem_subs_conj_left hmem) x)
      (ihχ (Small.mem_subs_conj_right hmem) x)
  | dia T args ih =>
    intro hmem x
    have harg : ∀ j, args j ∈ subs φ := fun j => Small.mem_subs_arg hmem j
    constructor
    · rintro ⟨b, hb, h0, hargs⟩
      rw [← h0]
      exact AdmOn.holds_at (hadm _) hmem b rfl ((hsem T b).1 hb)
        fun l => (ih l (harg l) _).1 (hargs l)
    · intro hx
      obtain ⟨k, hk⟩ := exists_dia_index hmem
      have hx' : holds φ (ty x) (diaOf φ k) := by rw [diaOf_eq hk]; exact hx
      have hr := hwit x k hx'
      rw [hk] at hr
      obtain ⟨t, h0, hT, hl⟩ := hr
      exact ⟨t, (hsem T t).2 hT, h0, fun j => (ih j (harg j) _).2 (hl j)⟩

end Truth

end EqUp

end PBML

end OpenProblems
