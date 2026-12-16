module

public import FLTPA.Contact.Triple
public import FLTPA.Conditional

/-!
# Six fixed contact exponents suffice

The six values are also necessary for any uniform cover of all exponents
by the two numerical inequalities defining a block profile. This is a
restriction on this method, with no assertion of logical independence.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Profile

open Signed

/-- A smaller set of contact exponents than the interval in §13.1. -/
def Allowed (e : ℕ) : Prop := e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 10

lemma small_cover : ∀ n : Fin 50, 4 ≤ n.val → ∃ e : Fin 11,
    Allowed e.val ∧ e.val ≤ n.val ∧ n.val * 3 ≤ n.val / e.val * (e.val - 1) * 4 := by
  unfold Allowed
  decide

lemma small_six {r : V} (hr : 4 ≤ r) (hs : r < 50) :
    ∃ p : Profile r, Allowed p.e := by
  obtain ⟨n, rfl⟩ := eq_nat_of_le_nat (n := 50) (by exact_mod_cast hs.le)
  obtain ⟨⟨e, he⟩, he₁, he₂, hgain⟩ :=
    small_cover ⟨n, by exact_mod_cast hs⟩ (by exact_mod_cast hr)
  change Allowed e at he₁
  change e ≤ n at he₂
  change n * 3 ≤ n / e * (e - 1) * 4 at hgain
  have he' : 4 ≤ e := by unfold Allowed at he₁; omega
  have hj : 0 < n / e := Nat.div_pos he₂ (by omega)
  refine ⟨⟨((n / e : ℕ) : V), e, by exact_mod_cast hj, he', by omega, ?_, ?_⟩, he₁⟩
  · exact_mod_cast Nat.div_mul_le_self n e
  · exact_mod_cast hgain

lemma large_ten {r : V} (hr : 50 ≤ r) :
    ∃ p : Profile r, p.e = 10 := by
  let j := r / 10
  have hl : j * 10 ≤ r := div_mul_le r _
  have hu : r < 10 * (j + 1) := lt_mul_div_succ _ (by norm_num)
  have hj : 5 ≤ j := by
    apply lt_succ_iff_le.mp
    apply Arithmetic.lt_of_mul_lt_mul_left (a := 10)
    exact lt_of_le_of_lt (by norm_num; exact hr) hu
  refine ⟨⟨j, 10, lt_of_lt_of_le (by norm_num) hj, by decide, by decide, ?_, ?_⟩, rfl⟩
  · simpa only [Nat.cast_ofNat] using hl
  · norm_num
    apply inc_le.mp
    have hu' := inc_lt.mpr hu
    have hj' := inc_le.mpr hj
    simp only [map_mul, map_add, map_one, map_ofNat] at hu' hj' ⊢
    linarith

theorem six {r : V} (hr : 4 ≤ r) : ∃ p : Profile r, Allowed p.e := by
  rcases lt_or_ge r 50 with hl | hl
  · exact small_six hr hl
  · obtain ⟨p, hp⟩ := large_ten hl
    exact ⟨p, by rw [hp]; unfold Allowed; decide⟩

end Profile

namespace Profile

/-- This lower bound concerns only the block construction. It does not bound the
number of cases needed by other possible arguments for FLT. -/
theorem six_required (S : Finset ℕ)
    (cover : ∀ n : ℕ, 4 ≤ n → ∃ e ∈ S, ∃ j : ℕ, 4 ≤ e ∧ 0 < j ∧
      j * e ≤ n ∧ n * 3 ≤ j * (e-1) * 4) : 6 ≤ S.card := by
  have force (n : ℕ) (hn : 4 ≤ n) (hu : n ≤ 11) (hex : n ≠ 8 ∧ n ≠ 10) :
      ∃ e ∈ S, 4 ≤ e ∧ e ≤ n ∧ n * 3 ≤ (e-1) * 4 := by
    obtain ⟨e, he, j, he₁, hj, hj₁, hj₂⟩ := cover n hn
    have huj : j * 4 ≤ n := (Nat.mul_le_mul_left j he₁).trans hj₁
    have hj' : j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl
    · exact ⟨e, he, he₁, by simpa using hj₁, by simpa using hj₂⟩
    · omega
  obtain ⟨a, ha, ha'⟩ := force 4 (by decide) (by decide) (by decide)
  obtain ⟨b, hb, hb'⟩ := force 5 (by decide) (by decide) (by decide)
  obtain ⟨c, hc, hc'⟩ := force 6 (by decide) (by decide) (by decide)
  obtain ⟨d, hd, hd'⟩ := force 7 (by decide) (by decide) (by decide)
  obtain ⟨e, he, he'⟩ := force 9 (by decide) (by decide) (by decide)
  obtain ⟨f, hf, hf'⟩ := force 11 (by decide) (by decide) (by decide)
  have sub : ({a,b,c,d,e,f} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a,b,c,d,e,f} : Finset ℕ).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp; omega
  exact hcard ▸ Finset.card_le_card sub

end Profile

/-- This asks about contact triples, with a single standard exponent fixed in
advance. There is no quantification over an original Fermat exponent. -/
def ContactsExcluded (e : ℕ) : Prop :=
  ∀ (V : Type) [Countable V] [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
    ∀ s : ContactTriple V, s.e = e → False

theorem height_obstruction_of_six (h : ∀ e, Profile.Allowed e → ContactsExcluded e) :
    HeightObstruction := by
  intro V _ _ _ s
  obtain ⟨p, hp⟩ := Profile.six s.hr
  exact h p.e hp V (s.contacts p) rfl

theorem decides_of_six_contacts (h : ∀ e, Profile.Allowed e → ContactsExcluded e) :
    (𝗣𝗔 ⊢ flt) ∨ (𝗣𝗔 ⊢ ∼flt) :=
  decides_of_height_obstruction (height_obstruction_of_six h)

end FLTPA
