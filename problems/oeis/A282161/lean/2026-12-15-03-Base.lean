import Mathlib

/-!
# A282161: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x and (12*x)^2 + (5*y-10*z)^2 both squares, where x,y,z are nonnegative integers and w is a positive integer.

Source: https://oeis.org/A282161
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A282161 (Zhi-Wei Sun, Feb 07 2017), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 16^k*m (k = 0,1,2,... and m = 1, 23, 28, 79, 119, 191,
223, 263, 463, 703, 860, 1052).

Conventions:
* The sequence has offset 1 (data 1, 3, 2, 2, 5, 4, 2, 2, 4, 6, 4, 3, ...). `a n` is the number of
  quadruples (x, y, z, w) of natural numbers with w > 0, both x and (12*x)^2 + (5*y-10*z)^2
  squares, and n = x^2 + y^2 + z^2 + w^2, exactly as in the OEIS name.
* `a square` means the square of an integer (0 included), which is Mathlib's `IsSquare`.
* The quantity (12*x)^2 + (5*y-10*z)^2 is computed in `ℤ`, since 5*y - 10*z may be negative.
* Only part (i) of the conjecture is formalized; part (ii) concerns another form.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a282161

/-- The condition in the name of A282161 on a tuple, for a given n. -/
def P (n : ℕ) (x y z w : ℕ) : Prop :=
  0 < w ∧ IsSquare x ∧ IsSquare ((12 * (x : ℤ)) ^ 2 + (5 * (y : ℤ) - 10 * (z : ℤ)) ^ 2) ∧
  x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- A282161: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

end OMA.S_oeis_a282161
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean (Legendre three-square theorem)
namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, 0, 0, by rw [h0]; rfl⟩
    by_cases h4 : m % 4 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨u, v, w, h⟩ := ih k (by omega) (by
        rintro ⟨s, t, hst⟩
        exact hm ⟨s + 1, t, by rw [hk, hst]; ring⟩)
      exact ⟨2 * u, 2 * v, 2 * w, by rw [hk, ← h]; ring⟩
    · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
      have key : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
        by_cases he : m % 4 = 2
        · exact caseE m he
        · by_cases h3 : m % 8 = 3
          · exact caseO m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
          · exact caseO m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)
      obtain ⟨u, v, w, h⟩ := key
      refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
      apply Int.natCast_inj.mp
      push_cast [Int.natCast_natAbs, sq_abs]
      exact h

end ThreeSquares
namespace A282161
open OMA.S_oeis_a282161

abbrev Quad := ℕ × ℕ × ℕ × ℕ
def reps (n : ℕ) : Set Quad := {v | P n v.1 v.2.1 v.2.2.1 v.2.2.2}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0441e3862bd9656e2bd79e1929a1f1a6dc3c648c/reductions/oeis-a282161.R1.H2.R1.lean#L27-L35 (via LTS Wiki)
lemma finite_reps (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic ((n,n,n,n) : Quad)).subset
  rintro ⟨x, y, z, w⟩ ⟨_, _, _, e⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  dsimp at e
  have b (i : ℕ) : i ≤ i^2 := Nat.le_self_pow (by decide) _
  exact ⟨(b x).trans (by omega), (b y).trans (by omega),
    (b z).trans (by omega), (b w).trans (by omega)⟩

lemma square8 (a : ℕ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 8)
  interval_cases a % 8 <;> decide

lemma even_of_eight {x y z w : ℕ} (e : 8 ∣ x^2+y^2+z^2+w^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  have h (r : ℕ) (h : 2 ∣ r^2) : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow h
  have hx := square8 x
  have hy := square8 y
  have hz := square8 z
  have hw := square8 w
  exact ⟨h x (by omega), h y (by omega), h z (by omega), h w (by omega)⟩

lemma even_of_four {y z w : ℕ} (e : 4 ∣ y^2+z^2+w^2) :
    2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  have h (r : ℕ) (h : 2 ∣ r^2) : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow h
  have hy := square8 y
  have hz := square8 z
  have hw := square8 w
  exact ⟨h y (by omega), h z (by omega), h w (by omega)⟩

lemma cancel_sq16 {b : ℤ} (hb : IsSquare (16*b)) : IsSquare b := by
  obtain ⟨q, hq⟩ := hb
  obtain ⟨s, rfl⟩ := Int.prime_two.dvd_of_dvd_pow (a := q) (n := 2)
    (by rw [pow_two, ← hq]; omega)
  have e : s^2 = 4*b := by linarith
  obtain ⟨t, rfl⟩ := Int.prime_two.dvd_of_dvd_pow (a := s) (n := 2) (by rw [e]; omega)
  exact ⟨t, by linarith⟩

def scale (v : Quad) : Quad := (4*v.1, 4*v.2.1, 4*v.2.2.1, 4*v.2.2.2)

lemma scale_mem {n : ℕ} {v : Quad} (hv : v ∈ reps n) : scale v ∈ reps (16*n) := by
  obtain ⟨x,y,z,w⟩ := v
  change P n x y z w at hv
  obtain ⟨hw, ⟨t, rfl⟩, ⟨q, hq⟩, e⟩ := hv
  change P (16*n) (4*(t*t)) (4*y) (4*z) (4*w)
  refine ⟨by omega, ⟨2*t, by ring⟩, ⟨4*q, ?_⟩, by rw [← e]; ring⟩
  push_cast at *
  linear_combination 16*hq

lemma scale_surj {n : ℕ} {v : Quad} (hv : v ∈ reps (16*n)) :
    ∃ u ∈ reps n, scale u = v := by
  obtain ⟨x,y,z,w⟩ := v
  change P (16*n) x y z w at hv
  obtain ⟨hw, ⟨t, rfl⟩, hq, e⟩ := hv
  obtain ⟨ht, ⟨j,rfl⟩, ⟨k,rfl⟩, ⟨l,rfl⟩⟩ := even_of_eight (x := t*t)
    (y := y) (z := z) (w := w) (by rw [e]; omega)
  obtain ⟨r,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ t^2 by rwa [pow_two])
  have e' : 4 * (r*r)^2 + (j^2+k^2+l^2) = 4*n := by linarith
  obtain ⟨⟨y,rfl⟩, ⟨z,rfl⟩, ⟨w,rfl⟩⟩ := even_of_four (y := j) (z := k) (w := l) (by omega)
  refine ⟨(r*r,y,z,w), ?_, ?_⟩
  · change P n (r*r) y z w
    refine ⟨by omega, ⟨r,rfl⟩, cancel_sq16 ?_, by linarith⟩
    push_cast at hq ⊢
    convert hq using 1
    ring
  · simp only [scale, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

theorem count_scale (n : ℕ) : a (16*n) = a n := by
  change (reps (16*n)).ncard = (reps n).ncard
  symm
  apply Set.ncard_congr (fun v _ => scale v) (fun _ => scale_mem) _ (fun _ h => by obtain ⟨u,hu,e⟩ := scale_surj h; exact ⟨u,hu,e⟩)
  rintro ⟨x,y,z,w⟩ ⟨x',y',z',w'⟩ _ _ hh
  simpa [scale] using hh

def Hard (n : ℕ) : Prop := n % 8 = 7 ∨ n % 32 = 28

lemma no_three {r s u n : ℕ} (h : Hard n) (e : r^2+s^2+u^2=n) : False := by
  have bad (i j k : ℕ) (h7 : (i^2+j^2+k^2) % 8 = 7) : False := by
    have hi := square8 i
    have hj := square8 j
    have hk := square8 k
    omega
  rcases h with h | h
  · exact bad r s u (by omega)
  obtain ⟨⟨a,rfl⟩, ⟨b,rfl⟩, ⟨c,rfl⟩⟩ :=
    even_of_four (y := r) (z := s) (w := u) (by omega)
  have e' : 4*(a^2+b^2+c^2)=n := by linarith
  exact bad a b c (by omega)

lemma first_pos {n x y z w : ℕ} (h : Hard n) (p : P n x y z w) : 0 < x := by
  by_contra! e
  have h0 : x = 0 := by omega
  exact no_three (r := y) (s := z) (u := w) h (by simpa [h0] using p.2.2.2)

def Pair (t : ℕ) (d : ℤ) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a*b=144*(t:ℤ)^4 ∧ b-a=10*d

lemma pair_iff {t : ℕ} (ht : 0 < t) (d : ℤ) :
    Pair t d ↔ IsSquare ((12*(t:ℤ)^2)^2 + (5*d)^2) := by
  constructor
  · rintro ⟨a,b,_,_,h,e⟩
    refine ⟨a+5*d, ?_⟩
    linear_combination -h + a*e
  · rintro ⟨q,h⟩
    have hq : ((q.natAbs : ℤ))^2 = 144*(t:ℤ)^4 + 25*d^2 := by
      rw [Int.natAbs_sq]
      linarith
    have hl : 0 < (t:ℤ)^4 := by positivity
    have ha : 0 ≤ (q.natAbs : ℤ) := by positivity
    refine ⟨(q.natAbs:ℤ) - 5*d, (q.natAbs:ℤ) + 5*d, ?_, ?_, by linarith, by ring⟩
    · nlinarith
    · nlinarith

def shift (t : ℕ) (d : ℤ) : ℕ := 5*t^4 + d.natAbs^2

abbrev Code := ℕ × ℤ × ℕ × ℕ

def Good (n t : ℕ) (d : ℤ) (u w : ℕ) : Prop :=
  0 < t ∧ Pair t d ∧ 0 < w ∧ (u:ℤ) % 5 = (2*d) % 5 ∧
  0 ≤ 2*(u:ℤ)+d ∧ 2*d ≤ (u:ℤ) ∧ shift t d + (u^2 + 5*w^2) = 5*n

def codes (n : ℕ) : Set Code := {c | Good n c.1 c.2.1 c.2.2.1 c.2.2.2}

def encode (v : Quad) : Code :=
  (v.1.sqrt, (v.2.1 : ℤ) - 2*v.2.2.1, 2*v.2.1 + v.2.2.1, v.2.2.2)

lemma norm_iff {n t y z w u : ℕ} {d : ℤ} (hd : d=(y:ℤ)-2*z) (hu : u=2*y+z) :
    shift t d + (u^2 + 5*w^2) = 5*n ↔ (t*t)^2+y^2+z^2+w^2=n := by
  subst d u
  unfold shift
  rw [← Int.natCast_inj, ← Int.natCast_inj (m := (t*t)^2+y^2+z^2+w^2)]
  push_cast [sq_abs]
  constructor <;> intro h <;> linarith

lemma encode_mem {n : ℕ} (hn : Hard n) {v : Quad} (hv : v ∈ reps n) :
    encode v ∈ codes n := by
  obtain ⟨x,y,z,w⟩ := v
  change P n x y z w at hv
  have hx := first_pos hn hv
  obtain ⟨hw,⟨t,rfl⟩,hq,he⟩ := hv
  have ht : 0 < t := by by_contra! e; simp [show t = 0 by omega] at hx
  change Good n (t*t).sqrt ((y:ℤ)-2*z) (2*y+z) w
  rw [Nat.sqrt_eq]
  refine ⟨ht, (pair_iff ht _).mpr ?_, hw, by omega, by omega, by omega,
    (norm_iff rfl rfl).mpr he⟩
  push_cast at hq
  convert hq using 1
  ring

lemma encode_inj {n : ℕ} {v v' : Quad} (hv : v ∈ reps n) (hv' : v' ∈ reps n)
    (he : encode v = encode v') : v = v' := by
  obtain ⟨x,y,z,w⟩ := v
  obtain ⟨x',y',z',w'⟩ := v'
  change P n x y z w at hv
  change P n x' y' z' w' at hv'
  obtain ⟨a,rfl⟩ := hv.2.1
  obtain ⟨b,rfl⟩ := hv'.2.1
  simp only [encode, Nat.sqrt_eq, Prod.mk.injEq] at he
  obtain ⟨rfl,h1,h2,rfl⟩ := he
  simp only [Prod.mk.injEq]
  exact ⟨trivial, by omega, by omega, trivial⟩

lemma encode_surj {n : ℕ} {c : Code} (hc : c ∈ codes n) :
    ∃ v ∈ reps n, encode v = c := by
  obtain ⟨t,d,u,w⟩ := c
  change Good n t d u w at hc
  obtain ⟨ht, hp, hw, hm, hy, hz, he⟩ := hc
  let y := ((2*(u:ℤ)+d)/5).toNat
  let z := (((u:ℤ)-2*d)/5).toNat
  have hd : d = (y:ℤ)-2*z := by unfold y z; omega
  have hu : u = 2*y+z := by unfold y z; omega
  refine ⟨(t*t,y,z,w), ?_, ?_⟩
  · change P n (t*t) y z w
    refine ⟨hw, ⟨t,rfl⟩, ?_, (norm_iff hd hu).mp he⟩
    have hq := (pair_iff ht d).mp hp
    rw [hd] at hq
    push_cast
    convert hq using 1
    ring
  · simp only [encode, Nat.sqrt_eq, hd, hu]

theorem count_codes {n : ℕ} (hn : Hard n) : a n = (codes n).ncard := by
  change (reps n).ncard = _
  apply Set.ncard_congr (fun v _ => encode v) (fun _ => encode_mem hn)
    (fun _ _ => encode_inj)
  intro c hc
  obtain ⟨v, hv, he⟩ := encode_surj hc
  exact ⟨v, hv, he⟩

namespace Obstruction
open scoped NumberTheorySymbols
open ZMod

lemma inert {p : ℕ} (h : p % 20 = 11) : ¬IsSquare (-5 : ZMod p) := by
  suffices s : J(-(5 : ℤ) | p) = -1 by
    simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one s
  have hp : Odd p := Nat.odd_iff.mpr (by omega)
  have h5 : J((p : ℤ) | 5) = J(1 | 5) := by
    apply jacobiSym.mod_left'
    omega
  have he := jacobiSym.quadratic_reciprocity_one_mod_four
    (show 5 % 4 = 1 by decide) hp
  norm_num at he
  rw [jacobiSym.neg _ hp, χ₄_nat_three_mod_four (by omega), he, h5, jacobiSym.one_left]
  norm_num

lemma inert_dvd {p u w : ℕ} (hp : p.Prime) (h : p % 20 = 11)
    (e : p ∣ u^2+5*w^2) : p^2 ∣ u^2+5*w^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr e
  push_cast at hz
  have hw : (w : ZMod p) = 0 := by
    by_contra hne
    apply inert h
    refine ⟨(u:ZMod p)/w, ?_⟩
    field_simp
    linear_combination -hz
  have hu : (u : ZMod p) = 0 := by simpa [hw] using hz
  apply dvd_add
  · exact pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hu) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hw) _) _

lemma omit_shift {p s k : ℕ} (hp : p.Prime) (h : p % 20 = 11)
    (hk : k ≡ s + p [MOD p^2]) (u w : ℕ) : s + (u^2 + 5*w^2) ≠ k := by
  intro he
  rw [← he] at hk
  have hn : u^2 + 5*w^2 ≡ p [MOD p^2] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl s) hk
  have h1 := (hn.dvd_iff (by simp [sq])).mpr (dvd_refl p)
  have h2 := (hn.dvd_iff (dvd_refl _)).mp (inert_dvd hp h h1)
  exact (not_le_of_gt (show p < p^2 by nlinarith [hp.two_le])) (Nat.le_of_dvd hp.pos h2)

lemma avoid (S : Finset ℕ) (r : ℕ) :
    ∃ m a : ℕ, 0 < m ∧ ∀ k : ℕ, k ≡ a [MOD m] →
    k ≡ 5*r [MOD 160] ∧ ∀ s ∈ S, ∀ u w : ℕ, s + (u^2+5*w^2) ≠ k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨160,5*r,by decide,fun k h => ⟨h,by simp⟩⟩
  | @insert s S _ ih =>
    obtain ⟨m,a,hm,ha⟩ := ih
    obtain ⟨p,hp',hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq m
      (q := 20) (a := 11) (by decide) (by decide)
    have h : p % 20 = 11 := by rw [hmod]
    have co := (Nat.coprime_of_lt_prime hm.ne' hp' hp).symm.pow_right 2
    obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder co a (s+p)
    refine ⟨m*p^2,b,by have := hp.pos; positivity,?_⟩
    intro k hk
    obtain ⟨he,hs⟩ := ha k ((hk.of_dvd (dvd_mul_right _ _)).trans hb)
    refine ⟨he,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact omit_shift hp h ((hk.of_dvd (dvd_mul_left _ _)).trans hb')
    · exact hs t ht

lemma large_gap (B N r : ℕ) :
    ∃ n > N, n ≡ r [MOD 32] ∧ ∀ s ≤ B, ∀ u w : ℕ, s+(u^2+5*w^2) ≠ 5*n := by
  obtain ⟨m,a,hm,h⟩ := avoid (Finset.range (B+1)) r
  let k := a + (5*N+1)*m
  obtain ⟨hk,hs⟩ := h k (by simp [k])
  obtain ⟨n,hn⟩ := (hk.dvd_iff (show 5 ∣ 160 by decide)).mpr (dvd_mul_right 5 r)
  have hlt : 5*N < k := by unfold k; nlinarith
  rw [hn] at hk hs
  exact ⟨n,by omega,Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) hk,
    fun s hsb => hs s (Finset.mem_range.mpr (by omega))⟩

lemma shift_bound {t B : ℕ} {d : ℤ} (h : Pair t d) (ht : t*t ≤ B) :
    shift t d ≤ 5*B^2 + (144*B^2)^2 := by
  obtain ⟨a,b,ha,hb,e,ed⟩ := h
  have h4 : t^4 ≤ B^2 := by
    convert Nat.pow_le_pow_left ht 2 using 1
    ring
  have h4' : (t:ℤ)^4 ≤ (B:ℤ)^2 := by exact_mod_cast h4
  have h1 : a ≤ a*b := by nlinarith
  have h2 : b ≤ a*b := by nlinarith
  have hd : d.natAbs ≤ 144*B^2 := by
    have h3 : (d.natAbs:ℤ) ≤ 144*(B:ℤ)^2 := by omega
    exact_mod_cast h3
  unfold shift
  exact Nat.add_le_add (Nat.mul_le_mul_left 5 h4) (Nat.pow_le_pow_left hd 2)

theorem no_bounded_first (B N r : ℕ) (hr : Hard r) :
    ∃ n > N, n ≡ r [MOD 32] ∧ ∀ x y z w, P n x y z w → B < x := by
  obtain ⟨n,hn,hm,hs⟩ := large_gap (5*B^2+(144*B^2)^2) N r
  refine ⟨n,hn,hm,?_⟩
  have hh : Hard n := by unfold Hard at *; unfold Nat.ModEq at hm; omega
  rintro x y z w hv
  by_contra! h
  have hc := encode_mem hh (v := (x,y,z,w)) hv
  obtain ⟨t,rfl⟩ := hv.2.1
  change Good n (t*t).sqrt ((y:ℤ)-2*z) (2*y+z) w at hc
  rw [Nat.sqrt_eq] at hc
  obtain ⟨_,hp,_,_,_,_,he⟩ := hc
  exact hs _ (shift_bound hp h) _ _ he

end Obstruction
end A282161
