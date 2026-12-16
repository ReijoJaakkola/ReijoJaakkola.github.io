module

public import FLTPA.Contact.Six
public import FLTPA.FormulaBound

/-!
# Six polynomial bounding problems

For each fixed contact exponent `e`, all three terms have the form `g^e * u`
with `u³ ≤ g^(e-4)`. The power of a variable here is a term of arithmetic
with a fixed number of multiplications. The remaining height problem has
a sufficient condition involving no variable exponent or logarithm.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Contact

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Signed

/-- A fixed power as a term made of multiplications and one. -/
def monomial {k : ℕ} (u : ArithmeticSemiterm Empty k) : ℕ → ArithmeticSemiterm Empty k
  | 0 => ‘1’
  | n+1 => ‘!!(monomial u n) * !!u’

@[simp] lemma val_monomial {k : ℕ} (u : ArithmeticSemiterm Empty k) (n : ℕ)
    (v : Fin k → V) : (monomial u n).val v Empty.elim = (u.val v Empty.elim) ^ n := by
  induction n with
  | zero => simp [monomial]
  | succ n ih => simp [monomial, ih, _root_.pow_succ]

/-- Four nonnegative coefficients express a signed Bézout identity. -/
def relativelyPrime : ArithmeticSemisentence 2 :=
  “x y. ∃ i j k l, i * x + j * y = 1 + (k * x + l * y)”

@[simp] lemma eval_relativelyPrime {x y : V} :
    relativelyPrime.Evalb ![x, y] ↔ IsCoprime (inc x) (inc y) := by
  simp [relativelyPrime]
  constructor
  · rintro ⟨i, j, k, l, he⟩
    refine ⟨inc i - inc k, inc j - inc l, ?_⟩
    have hh := congrArg inc he
    simp only [map_add, map_mul, map_one] at hh
    linarith
  · rintro ⟨u, v, huv⟩
    obtain ⟨i, k, rfl⟩ := exists_diff u
    obtain ⟨j, l, rfl⟩ := exists_diff v
    refine ⟨i, j, k, l, inc_inj.mp ?_⟩
    simp only [map_add, map_mul, map_one]
    linarith

def factor (e : ℕ) : ArithmeticSemisentence 3 :=
  “a g u. a = !!(monomial #1 e) * u ∧ u * u * u ≤ !!(monomial #1 (e-4))”

@[simp] lemma eval_factor {a g u : V} {e : ℕ} :
    (factor e).Evalb ![a, g, u] ↔ a = g ^ e * u ∧ u ^ 3 ≤ g ^ (e-4) := by
  simp [factor, Arithmetic.pow_three]

def term (e : ℕ) : ArithmeticSemisentence 2 :=
  “a g. 0 < a ∧ 0 < g ∧ ∃ u, !(factor e) a g u”

lemma factor_criterion {g : V} (hg : 0 < g) (u : V) {e : ℕ} (he : 4 ≤ e) :
    pow (g ^ e * u) 3 ≤ pow g (((e - 1 : ℕ) : V) * 4) ↔ u ^ 3 ≤ g ^ (e-4) := by
  have heq : (((e - 1 : ℕ) : V) * 4) = ((e * 3 + (e-4) : ℕ) : V) := by
    exact_mod_cast (show (e-1) * 4 = e * 3 + (e-4) by omega)
  rw [pow_three_eq, heq, pow_standard_exponent, mul_pow, ← pow_mul, pow_add]
  exact ⟨fun h ↦ le_of_mul_le_mul_left h (pow_pos hg _),
    fun h ↦ mul_le_mul_of_nonneg_left h (by simp)⟩

lemma eval_term {a g : V} {e : ℕ} (he : 4 ≤ e) :
    (term e).Evalb ![a, g] ↔ ContactTerm a g e := by
  simp [term]
  constructor
  · rintro ⟨ha, hg, u, rfl, hu⟩
    exact ⟨ha, hg, by rw [pow_standard_exponent]; exact dvd_mul_right _ _,
      (factor_criterion hg u he).mpr hu⟩
  · rintro ⟨ha, hg, hd, hl⟩
    rw [pow_standard_exponent] at hd
    obtain ⟨u, rfl⟩ := hd
    exact ⟨ha, hg, u, rfl, (factor_criterion hg u he).mp hl⟩

/-- The arithmetic formula for the output `c` of a contact triple.
After expanding the fixed powers, only sums, products, order, equality and
existential quantifiers occur. -/
def output (e : ℕ) : ArithmeticSemisentence 1 :=
  “c. ∃ a b x y z, a + b = c ∧ !(term e) a x ∧ !(term e) b y ∧ !(term e) c z ∧
     !relativelyPrime x y ∧ !relativelyPrime x z ∧ !relativelyPrime y z”

lemma eval_output {c : V} {e : ℕ} (he : 4 ≤ e) :
    (output e).Evalb ![c] ↔ ∃ a b x y z : V,
      a + b = c ∧ ContactTerm a x e ∧ ContactTerm b y e ∧ ContactTerm c z e ∧
      IsCoprime (inc x) (inc y) ∧ IsCoprime (inc x) (inc z) ∧ IsCoprime (inc y) (inc z) := by
  simp [output, eval_term he]

lemma high_iff {c h : V} (ht : Height c h) : Nonstandard c ↔ Nonstandard h := by
  constructor
  · intro hn n
    apply lt_of_not_ge
    intro hh
    have hu := ht.1.trans (pow_two_le.mpr hh)
    rw [pow_two_natCast] at hu
    exact not_lt_of_ge hu (hn _)
  · intro hn n
    have hh : h ≤ c := ht.le_of_upper (by rw [pow_two_exp]; exact (lt_exp c).le)
    exact (hn n).trans_le hh

/-- Fixed-exponent contact exclusion is equivalent to a PA-provable
bound on the output variable of an existential polynomial formula. -/
theorem bound_iff_excluded {e : ℕ} (hl : 4 ≤ e) (hu : e ≤ 15) :
    ProvesBound (output e) ↔ ContactsExcluded e := by
  rw [provesBound_iff]
  constructor
  · rintro h V _ _ _ s rfl
    apply h V s.c _ ((high_iff s.tight).mpr s.high)
    exact (eval_output s.lo).mpr ⟨s.a, s.b, s.g₁, s.g₂, s.g₃, s.equation,
      s.first, s.second, s.third, s.coprime⟩
  · intro h V _ _ _ c hc hn
    obtain ⟨a, b, x, y, z, heq, hx, hy, hz, hp⟩ := (eval_output hl).mp hc
    obtain ⟨t, ht⟩ := height_exists c
    exact h V ⟨a, b, c, x, y, z, e, hl, hu, heq, hx, hy, hz, hp, t, ht,
      (high_iff ht).mp hn⟩ rfl

def SixBounds : Prop := ∀ e, Profile.Allowed e → ProvesBound (output e)

theorem height_obstruction_of_six_bounds (h : SixBounds) : HeightObstruction := by
  apply height_obstruction_of_six
  intro e he
  apply (bound_iff_excluded (e := e) (by unfold Profile.Allowed at he; omega)
    (by unfold Profile.Allowed at he; omega)).mp
  exact h e he

theorem decides_of_six_bounds (h : SixBounds) : (𝗣𝗔 ⊢ flt) ∨ (𝗣𝗔 ⊢ ∼flt) :=
  decides_of_height_obstruction (height_obstruction_of_six_bounds h)

end FLTPA.Contact
