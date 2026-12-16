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

namespace A282161
open OMA.S_oeis_a282161

lemma ternary {r s t n : ℕ} (ht : 0 < t) (he : r^2+s^2+t^2=n) :
    (0,r,s,t) ∈ reps n := by
  change P n 0 r s t
  refine ⟨ht, ⟨0,by simp⟩, ⟨5*(r:ℤ)-10*s, by simp [pow_two]⟩, by simpa using he⟩

lemma unique_rep {n : ℕ} (h : a n = 1) {v v' : Quad} (hv : v ∈ reps n)
    (hv' : v' ∈ reps n) : v = v' := by
  change (reps n).ncard = 1 at h
  obtain ⟨u,hu⟩ := Set.ncard_eq_one.mp h
  rw [hu] at hv hv'
  exact (Set.mem_singleton_iff.mp hv).trans (Set.mem_singleton_iff.mp hv').symm

lemma pos_last {n : ℕ} (hn : 0 < n) (h : ∃ r s t : ℕ, r^2+s^2+t^2=n) :
    ∃ r s t : ℕ, 0 < t ∧ r^2+s^2+t^2=n := by
  obtain ⟨r,s,t,e⟩ := h
  by_cases ht : 0 < t
  · exact ⟨r,s,t,ht,e⟩
  by_cases hs : 0 < s
  · exact ⟨r,t,s,hs,by omega⟩
  exact ⟨s,t,r,by by_contra! h; simp_all, by omega⟩

lemma unique_shape {n r s t : ℕ} (h : a n = 1) (ht : 0 < t) (e : r^2+s^2+t^2=n) :
    ∃ k : ℕ, (k = 0 ∨ k = 1) ∧ n = (k*t)^2+(k*t)^2+t^2 := by
  have h1 := unique_rep h (ternary ht e) (ternary (r := s) (s := r) ht (by omega))
  have hrs : r = s := congrArg (fun v : Quad => v.2.1) h1
  subst s
  by_cases hr : r = 0
  · exact ⟨0, Or.inl rfl, by simpa [hr] using e.symm⟩
  have h2 := unique_rep h (ternary ht e)
    (ternary (r := t) (s := r) (Nat.pos_of_ne_zero hr) (by omega))
  have hrt : r = t := congrArg (fun v : Quad => v.2.1) h2
  exact ⟨1,Or.inr rfl,by simpa [hrt] using e.symm⟩

lemma unique_coord {n j t : ℕ} (h : a n = 1) (ht : 0 < t) (e : j^2+j^2+t^2=n)
    {x y z : ℕ} (hs : x^2+y^2+z^2=n) : x = j ∨ x = t := by
  by_cases hz : 0 < z
  · exact Or.inl (congrArg (fun v : Quad => v.2.1) (unique_rep h (ternary hz hs) (ternary ht e)))
  by_cases hy : 0 < y
  · exact Or.inl (congrArg (fun v : Quad => v.2.1) (unique_rep h
      (ternary (r := x) (s := z) hy (by omega)) (ternary ht e)))
  have hx : 0 < x := by
    by_contra! h0
    have hpos : 0 < t^2 := by positivity
    simp [show x=0 by omega, show y=0 by omega, show z=0 by omega] at hs
    omega
  exact Or.inr (congrArg (fun v : Quad => v.2.2.2) (unique_rep h
    (ternary (r := y) (s := z) hx (by omega)) (ternary ht e)))

lemma odd_factor {t : ℕ} (ht : 2 < t) (hd : ¬ 4 ∣ t) :
    ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 0 < m ∧ t = p*m := by
  have aux (s : ℕ) (hs : 1 < s) (ho : ¬2 ∣ s) (hst : s ∣ t) :
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 0 < m ∧ t = p*m := by
    obtain ⟨p,hp,he⟩ := Nat.exists_prime_and_dvd hs.ne'
    have hop := hp.odd_of_ne_two (by rintro rfl; exact ho he)
    obtain ⟨m,hm⟩ := he.trans hst
    exact ⟨p,m,hp,hop,by by_contra! h; simp [show m=0 by omega] at hm; omega,hm⟩
  by_cases he : 2 ∣ t
  · obtain ⟨s,h⟩ := he
    exact aux s (by omega) (by omega) ⟨2,by omega⟩
  exact aux t (by omega) he (dvd_refl _)

lemma vector {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ a b c : ℤ, a^2+b^2+c^2=2*p ∧ -(p:ℤ) < a^2-p ∧ a^2-p < p ∧ a^2-p ≠ 0 := by
  have h2 : 2*p % 4 = 2 := by rw [Nat.odd_iff] at ho; omega
  have hbad : ¬∃ i j : ℕ, 2*p = 4^i*(8*j+7) := by
    rintro ⟨i,j,h⟩
    cases i with
    | zero => omega
    | succ i => rw [pow_succ',mul_assoc] at h; omega
  obtain ⟨a,b,c,e⟩ := ThreeSquares.three_squares (2*p) hbad
  obtain ⟨b,c,a,ha,e⟩ := pos_last (by have := hp.pos; positivity : 0 < 2*p) ⟨a,b,c,e⟩
  have hlt : a^2 < 2*p := by have := square8 a; omega
  have hne : a^2 ≠ p := fun he => hp.prime.not_isSquare ⟨a,by rw [← he, pow_two]⟩
  have e' : (a:ℤ)^2+b^2+c^2=2*p := by exact_mod_cast (by omega : a^2+b^2+c^2=2*p)
  have hl : (a:ℤ)^2 < 2*p := by exact_mod_cast hlt
  have he : (a:ℤ)^2 ≠ p := by exact_mod_cast hne
  exact ⟨a,b,c,e',by have : 0 < (a:ℤ)^2 := (by positivity); omega, by omega, by omega⟩

lemma reflect {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) (hk01 : k=0 ∨ k=1) :
    ∃ x y z : ℕ, x^2+y^2+z^2=(k*p)^2+(k*p)^2+p^2 ∧ x ≠ k*p ∧ x ≠ p := by
  obtain ⟨a,b,c,e,h₁,h₂,h₃⟩ := vector hp ho
  let A := a^2-(p:ℤ)
  let B := a*(b+c)*k
  have choose : ∃ j : ℤ, j^2 = 1 ∧ (A*j+B).natAbs ≠ p := by
    by_cases h : (A*1+B).natAbs = p
    · refine ⟨-1, by decide, ?_⟩
      intro h'
      unfold A at *
      simp only [mul_one, mul_neg_one] at h h'
      omega
    · exact ⟨1,by decide,h⟩
  obtain ⟨j,hj,hjp⟩ := choose
  let d := a*j+b*k+c*k
  let X := a*d-(p:ℤ)*j
  let Y := b*d-(p:ℤ)*k
  let Z := c*d-(p:ℤ)*k
  have eX : X = A*j+B := by unfold X A B d; ring
  have en : X^2+Y^2+Z^2=((k:ℤ)*p)^2+(k*p:ℤ)^2+(p:ℤ)^2 := by
    unfold X Y Z d
    linear_combination (a*j+b*k+c*k)^2*e + (p:ℤ)^2*hj
  have en' : X.natAbs^2+Y.natAbs^2+Z.natAbs^2=(k*p)^2+(k*p)^2+p^2 := by
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    exact en
  refine ⟨X.natAbs,Y.natAbs,Z.natAbs,en',?_,by rw [eX]; exact hjp⟩
  intro h
  by_cases hk : k=0
  · have hx : X = 0 := by simp [hk] at h; exact h
    rw [eX,show B=0 by simp [B,hk],add_zero] at hx
    rcases mul_eq_zero.mp hx with h | h
    · exact h₃ h
    · simp [h] at hj
  · rw [eX, hk01.resolve_left hk, one_mul] at h
    exact hjp h

lemma unique_small {n t k : ℕ} (h : a n = 1) (ht : 0 < t)
    (hd : ¬16 ∣ n) (hk : k=0 ∨ k=1) (e : n=(k*t)^2+(k*t)^2+t^2) : n = 1 := by
  by_cases hle : t ≤ 2
  · have hn : n = 1 ∨ n = 3 ∨ n = 4 ∨ n = 12 := by
      have h' : t=1 ∨ t=2 := by omega
      rcases h' with rfl|rfl <;> rcases hk with rfl|rfl <;> norm_num at e <;> omega
    have hu (y z w i j l : ℕ) (hl : 0 < l) (he : i^2+j^2+l^2=n)
        (hp : P n 1 y z w) : False := by
      have heq := unique_rep h (v := (1,y,z,w)) hp (ternary hl he)
      simp at heq
    rcases hn with rfl|rfl|rfl|rfl
    · rfl
    · exact (hu 1 0 1 1 1 1 (by decide) (by decide)
        ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩).elim
    · exact (hu 1 1 1 0 0 2 (by decide) (by decide)
        ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩).elim
    · exact (hu 1 1 3 2 2 2 (by decide) (by decide)
        ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩).elim
  have h4 : ¬4 ∣ t := by
    rintro ⟨s,rfl⟩
    exact hd ⟨(k*s)^2+(k*s)^2+s^2,by rw [e]; ring⟩
  obtain ⟨p,m,hp,ho,hm,rfl⟩ := odd_factor (lt_of_not_ge hle) h4
  obtain ⟨x,y,z,hs,hx,hx'⟩ := reflect hp ho k hk
  have hs' : (x*m)^2+(y*m)^2+(z*m)^2=n := by
    rw [e]
    linear_combination m^2 * hs
  rcases unique_coord h ht e.symm hs' with he | he
  · rw [← mul_assoc] at he
    exact (hx (Nat.eq_of_mul_eq_mul_right hm he)).elim
  · exact (hx' (Nat.eq_of_mul_eq_mul_right hm he)).elim

theorem easy {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (h : ¬Hard n) :
    0 < a n ∧ (a n = 1 → n=1) := by
  have hgood : ¬∃ i j : ℕ, n = 4^i*(8*j+7) := by
    rintro ⟨i,j,rfl⟩
    unfold Hard at h
    match i with
    | 0 => omega
    | 1 => omega
    | i+2 => exact hd ⟨4^i*(8*j+7),by rw [pow_add];ring⟩
  obtain ⟨r,s,t,ht,e⟩ := pos_last hn (ThreeSquares.three_squares _ hgood)
  refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨_,ternary ht e⟩,?_⟩
  intro h1
  obtain ⟨k,hk,he⟩ := unique_shape h1 ht e
  exact unique_small h1 ht hd hk he

end A282161

namespace A282161
open OMA.S_oeis_a282161

def seeds : Finset ℕ := {1,23,28,79,119,191,223,263,463,703,860,1052}

def GoalAt (n : ℕ) : Prop :=
  0 < a n ∧ (a n = 1 → ∃ k m : ℕ, m ∈ seeds ∧ n=16^k*m)

lemma seed_pos {n : ℕ} (h : n ∈ seeds) : 0 < a n := by
  apply (Set.ncard_pos (finite_reps n)).mpr
  simp only [seeds, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(0,0,0,1),by decide,⟨0,by decide⟩,⟨0,by decide⟩,by decide⟩
  · exact ⟨(1,3,2,3),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(1,1,1,5),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(1,5,2,7),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(1,9,1,6),by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · exact ⟨(9,5,7,6),by decide,⟨3,by decide⟩,⟨117,by decide⟩,by decide⟩
  · exact ⟨(1,13,7,2),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(9,13,2,3),by decide,⟨3,by decide⟩,⟨117,by decide⟩,by decide⟩
  · exact ⟨(1,19,10,1),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(1,13,7,22),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(4,18,18,14),by decide,⟨2,by decide⟩,⟨102,by decide⟩,by decide⟩
  · exact ⟨(4,30,6,10),by decide,⟨2,by decide⟩,⟨102,by decide⟩,by decide⟩

lemma seed_goal {n : ℕ} (h : n ∈ seeds) : GoalAt n :=
  ⟨seed_pos h,fun _ => ⟨0,n,h,by simp⟩⟩

lemma scale_goal {n : ℕ} (h : GoalAt n) : GoalAt (16*n) := by
  unfold GoalAt
  rw [count_scale]
  refine ⟨h.1,?_⟩
  intro he
  obtain ⟨k,m,hm,em⟩ := h.2 he
  exact ⟨k+1,m,hm,by rw [em,pow_succ]; ring⟩

lemma easy_goal {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (he : ¬Hard n) : GoalAt n := by
  obtain ⟨pos,one⟩ := easy hn hd he
  exact ⟨pos,fun h => ⟨0,1,by decide,by simp [one h]⟩⟩

lemma finite_codes {n : ℕ} (_hn : Hard n) : (codes n).Finite := by
  apply ((finite_reps n).image encode).subset
  intro c hc
  exact encode_surj hc

def Coverage : Prop := ∀ n : ℕ, Hard n → n ∉ seeds →
  ∃ c ∈ codes n, ∃ c' ∈ codes n, c ≠ c'

theorem equivalence : (∀ n : ℕ, 0 < n → GoalAt n) ↔ Coverage := by
  constructor
  · intro h n hh hn
    have hpos : 0 < n := by unfold Hard at hh; omega
    obtain ⟨pos,one⟩ := h n hpos
    apply (Set.one_lt_ncard (finite_codes hh)).mp
    rw [← count_codes hh]
    by_contra! hle
    obtain ⟨k,m,hm,rfl⟩ := one (by omega)
    cases k with
    | zero => simpa using hn (by simpa using hm)
    | succ k => rw [pow_succ', mul_assoc] at hh; unfold Hard at hh; omega
  · intro hc n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hd : 16 ∣ n
      · obtain ⟨m,rfl⟩ := hd
        exact scale_goal (ih m (by omega) (by omega))
      by_cases hs : n ∈ seeds
      · exact seed_goal hs
      by_cases hh : Hard n
      · have h2 := (Set.one_lt_ncard (finite_codes hh)).mpr (hc n hh hs)
        rw [← count_codes hh] at h2
        exact ⟨by omega,fun he => (by omega : False).elim⟩
      exact easy_goal hn hd hh
end A282161

namespace A282161
open OMA.S_oeis_a282161

def Binary (a b c x y : ℤ) : ℤ := a*x^2+2*b*x*y+c*y^2

lemma binary_reduce (m : ℕ) (a b c x y : ℤ) (ha : 0 < a) (he : a*c-b^2=5)
    (hb : a ≤ m) :
    ∃ r s : ℤ, r^2+5*s^2=Binary a b c x y ∨ r^2+5*s^2=2*Binary a b c x y := by
  induction m generalizing a b c x y with
  | zero => omega
  | succ m ih =>
    let j := -((2*b+a)/(2*a))
    let d := b+a*j
    let f := c+2*b*j+a*j^2
    have hd : -a ≤ 2*d ∧ 2*d ≤ a := by
      have h1 := Int.emod_add_mul_ediv (2*b+a) (2*a)
      have h2 := Int.emod_nonneg (2*b+a) (by omega : 2*a ≠ 0)
      have h3 := Int.emod_lt_of_pos (2*b+a) (by omega : 0 < 2*a)
      unfold d j
      constructor <;> linarith
    have he' : a*f-d^2=5 := by unfold d f; linear_combination he
    have heq : Binary a b c x y = Binary f d a y (x-j*y) := by
      unfold Binary d f
      ring
    by_cases h : f < a
    · have hf : 0 < f := by nlinarith [sq_nonneg d]
      rw [heq]
      exact ih f d a y (x-j*y) hf (by linarith) (by omega)
    have hsmall : a = 1 ∨ a = 2 := by
      have h₀ : 4*d^2 ≤ a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (show 0 ≤ a+2*d by omega)]
      by_contra! hh
      have hh' : 3 ≤ a := by omega
      nlinarith
    have norm : (a*x+b*y)^2+5*y^2=a*Binary a b c x y := by
      unfold Binary
      linear_combination -y^2*he
    refine ⟨a*x+b*y,y,?_⟩
    rcases hsmall with h|h
    · left; rw [norm,h,one_mul]
    · right; rw [norm,h]

lemma residue5 (x : ℤ) : x^2 % 5 = 0 ∨ x^2 % 5 = 1 ∨ x^2 % 5 = 4 := by
  rw [pow_two,Int.mul_emod]
  have h := Int.emod_nonneg x (by decide : (5:ℤ) ≠ 0)
  have h' := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 5)
  interval_cases x % 5 <;> decide

def Root (k : ℕ) : Prop :=
  ∃ b : ℤ, (k:ℤ) ∣ b^2+5

lemma root_norm {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h : Root k) :
    ∃ r s : ℕ, r^2+5*s^2=k := by
  obtain ⟨b,c,hc⟩ := h
  obtain ⟨x,y,he⟩ := binary_reduce k k b c 1 0 (by omega) (by linarith) le_rfl
  simp only [Binary, one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero, add_zero] at he
  have hx := residue5 x
  have eq : x^2+5*y^2=(k:ℤ) := he.resolve_right (by omega)
  exact ⟨x.natAbs,y.natAbs,by apply Int.natCast_inj.mp; push_cast [sq_abs]; exact eq⟩

def RootUpToSquare (k : ℕ) : Prop :=
  ∃ g q : ℕ, k = q*g^2 ∧ Root q

lemma norm_of_root {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h : RootUpToSquare k) :
    ∃ r s : ℕ, r^2+5*s^2=k := by
  obtain ⟨g,q,rfl,b,c,hc⟩ := h
  have hq : 0 < q := by by_contra! h0; simp [show q=0 by omega] at h5
  obtain ⟨x,y,he⟩ := binary_reduce q q b c g 0 (by omega) (by linarith) le_rfl
  simp only [Binary, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
  have h5' : ((q:ℤ)*g^2)%5=1 ∨ ((q:ℤ)*g^2)%5=4 := by exact_mod_cast h5
  have hx := residue5 x
  have eq : x^2+5*y^2=(q:ℤ)*g^2 := he.resolve_right (by omega)
  exact ⟨x.natAbs,y.natAbs,by apply Int.natCast_inj.mp; push_cast [sq_abs]; exact eq⟩

lemma two_norms {k D : ℕ} (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6)
    (hb : 3*D^2 ≤ k) (h : ∃ r s : ℕ, r^2+5*s^2=k) :
    ∃ u w v z : ℕ, u^2+5*w^2=9*k ∧ v^2+5*z^2=9*k ∧
    0<w ∧ 0<z ∧ 2*D≤u ∧ 2*D≤v ∧ u≠v := by
  obtain ⟨r,s,rfl⟩ := h
  have hr : 0 < r := by by_contra! e; simp [show r=0 by omega] at h5
  have hs : 0 < s := by
    by_contra! e
    have := square8 r
    simp only [show s=0 by omega, zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h8
    omega
  have hne : r ≠ 5*s := by
    rintro rfl
    rw [show (5*s)^2+5*s^2=30*s^2 by ring] at h5
    omega
  have hdiff : 0 < ((r:ℤ)-2*s).natAbs := by
    by_contra! h0
    have e : r = 2*s := by omega
    have := square8 (3*s)
    rw [e,show (2*s)^2+5*s^2=(3*s)^2 by ring] at h8
    omega
  have hu : (2*r+5*s)^2+5*((r:ℤ)-2*s).natAbs^2=9*(r^2+5*s^2) := by
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    ring
  have hu' : 2*D ≤ 2*r+5*s := by nlinarith
  refine ⟨2*r+5*s,((r:ℤ)-2*s).natAbs,?_⟩
  by_cases h3 : 2*D ≤ 3*r
  · exact ⟨3*r,3*s,hu,by ring,hdiff,by omega,hu',h3,by omega⟩
  · have h4 : 2*D ≤ (2*(r:ℤ)-5*s).natAbs := by
      by_contra! h4
      have h5s : 3*s < 2*D := by omega
      nlinarith [Nat.pow_le_pow_left (le_of_not_ge h3) 2,
        Nat.pow_le_pow_left h5s.le 2]
    refine ⟨(2*(r:ℤ)-5*s).natAbs,r+2*s,hu,?_,hdiff,by omega,hu',h4,by omega⟩
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    ring

lemma choose_sign {n t D u w : ℕ} (ht : 0 < t) (hp : Pair t D) (hw : 0 < w)
    (hb : 2*D ≤ u) (he : 5*t^4+D^2+(u^2+5*w^2)=5*n) :
    ∃ d : ℤ, Good n t d u w := by
  have h5 : (5:ℤ) ∣ ((u:ℤ)-2*D)*((u:ℤ)+2*D) := by
    have e : 5*(t:ℤ)^4+D^2+(u^2+5*(w:ℤ)^2)=5*n := by exact_mod_cast he
    refine ⟨(n:ℤ)-t^4-w^2-D^2, ?_⟩
    linarith
  have hp5 : Prime (5:ℤ) := by norm_num
  rcases hp5.dvd_or_dvd h5 with h | h
  · exact ⟨D,ht,hp,hw,by omega,by omega,by omega,by simpa [shift] using he⟩
  · have hp' : Pair t (-(D:ℤ)) := by
      obtain ⟨a,b,ha,hb',hprod,hsub⟩ := hp
      exact ⟨b,a,hb',ha,by rw [mul_comm,hprod],by omega⟩
    exact ⟨-(D:ℤ),ht,hp',hw,by omega,by omega,by omega,by simpa [shift] using he⟩

lemma two_of_norm {n t D k : ℕ} (hn : Hard n) (ht : 0 < t) (hp : Pair t D)
    (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k)
    (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6)
    (h : ∃ r s : ℕ, r^2+5*s^2=k) : 1 < a n := by
  obtain ⟨u,w,v,z,hu,hv,hw,hz,hbu,hbv,hne⟩ := two_norms h5 h8 hb h
  obtain ⟨d,hd⟩ := choose_sign ht hp hw hbu (by rw [hu,he])
  obtain ⟨d',hd'⟩ := choose_sign ht hp hz hbv (by rw [hv,he])
  rw [count_codes hn]
  apply (Set.one_lt_ncard (finite_codes hn)).mpr
  exact ⟨(t,d,u,w),hd,(t,d',v,z),hd',fun e => hne (congrArg (fun c : Code => c.2.2.1) e)⟩

lemma odd_pow {t : ℕ} (ht : Odd t) : t^2%8=1 ∧ t^4%8=1 := by
  rw [Nat.odd_iff] at ht
  rw [Nat.pow_mod, Nat.pow_mod t 4]
  have h := Nat.mod_lt t (by decide : 0 < 8)
  interval_cases he : t % 8 <;> first | decide | omega

theorem sufficient {n t D k : ℕ} (hn : Hard n) (ht : Odd t) (hd : Odd D) (h5d : ¬5 ∣ D)
    (hp : Pair t D) (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k)
    (h : RootUpToSquare k) : 1 < a n := by
  have h5 : k%5=1 ∨ k%5=4 := by
    have hd' : D^2%5 ≠ 0 := fun e => h5d ((by decide : Nat.Prime 5).dvd_of_dvd_pow
      (Nat.dvd_of_mod_eq_zero e))
    have hs : D^2%5=0 ∨ D^2%5=1 ∨ D^2%5=4 := by exact_mod_cast residue5 D
    omega
  have h8 : k%8=5 ∨ k%8=6 := by
    have ht' := (odd_pow ht).2
    have hd' := (odd_pow hd).1
    unfold Hard at hn
    omega
  exact two_of_norm hn (by rw [Nat.odd_iff] at ht; omega) hp he hb h5 h8 (norm_of_root h5 h)
end A282161

namespace A282161
open OMA.S_oeis_a282161
open scoped NumberTheorySymbols

def Inert (p : ℕ) : Prop := p.Prime ∧ J(-5 | p) = -1

lemma symbol_one {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6) :
    J(-5 | k) = 1 := by
  rcases h8 with h|h
  · rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega))]
    change J(-5 | k%20)=1
    rcases (show k%20=1 ∨ k%20=9 by omega) with e|e <;> rw [e] <;> norm_num
  · obtain ⟨j,rfl⟩ : ∃ j, k=2*j := ⟨k/2,by omega⟩
    rw [jacobiSym.mul_right' _ (by decide) (by omega),
      jacobiSym.mod_right (-5) (Nat.odd_iff.mpr (show j%2=1 by omega))]
    change J(-5 | 2)*J(-5 | j%20)=1
    rcases (show j%20=3 ∨ j%20=7 by omega) with e|e <;> rw [e] <;> norm_num

lemma prime_root {p : ℕ} (hp : p.Prime) (h : ¬Inert p) : ∃ a : ℕ, p ∣ a^2+5 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare ((-5:ℤ) : ZMod p) := by
    by_contra hh
    exact h ⟨hp,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hh⟩
  obtain ⟨x,hx⟩ := hs
  refine ⟨x.val,(ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val, sq, ← hx]
  ring

lemma squarefree_root (m : ℕ) (hm : Squarefree m)
    (h : ∀ p : ℕ, Inert p → ¬p ∣ m) : ∃ b : ℕ, m ∣ b^2+5 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m=1
    · exact ⟨0,by simp [h1]⟩
    obtain ⟨p,hp,j,rfl⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨co,_,hj⟩ := Nat.squarefree_mul_iff.mp hm
    have hlt : j < p*j := by nlinarith [hp.two_le, Nat.pos_of_ne_zero hj.ne_zero]
    obtain ⟨a,ha⟩ := prime_root hp (fun hi => h p hi (dvd_mul_right _ _))
    obtain ⟨b,hb⟩ := ih _ hlt hj (fun q hq e => h q hq (dvd_mul_of_dvd_right e _))
    obtain ⟨c,hc,hc'⟩ := Nat.chineseRemainder co a b
    refine ⟨c, co.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
    · exact (((hc.pow 2).add_right 5).dvd_iff (dvd_refl p)).mpr ha
    · exact (((hc'.pow 2).add_right 5).dvd_iff (dvd_refl j)).mpr hb

lemma root_of_avoid {k : ℕ} (h : ∀ p : ℕ, Inert p → ¬p ∣ k) : RootUpToSquare k := by
  obtain ⟨a,b,rfl,ha⟩ := Nat.sq_mul_squarefree k
  obtain ⟨x,hx⟩ := squarefree_root a ha (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))
  exact ⟨b,a,mul_comm _ _,x,by exact_mod_cast hx⟩

lemma small_inert {k : ℕ} (hkpos : 0 < k) (hk : J(-5 | k) = 1) {p : ℕ} (hp : Inert p) (hd : p ∣ k) :
    ∃ q : ℕ, Inert q ∧ q ∣ k ∧ q^2 ≤ k := by
  by_cases h : p^2 ≤ k
  · exact ⟨p,hp,hd,h⟩
  obtain ⟨j,rfl⟩ := hd
  have hj : j ≠ 0 := by intro he; simp [he] at hkpos
  rw [jacobiSym.mul_right' _ hp.1.ne_zero hj,hp.2] at hk
  obtain ⟨q,hq,hqj,he⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (show J(-5 | j) = -1 by linarith)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hqj
  have hlt : j < p := by nlinarith
  exact ⟨q,⟨hq,he⟩,dvd_mul_of_dvd_right hqj _,by nlinarith⟩

lemma inert_large {p : ℕ} (hp : Inert p) : 5 < p := by
  by_contra! hle
  have h2 := hp.1.two_le
  have h := hp.2
  have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp.1
  rcases (show p=2 ∨ p=3 ∨ p=5 by omega) with rfl|rfl|rfl <;> norm_num at h

lemma no_inert_root {m : ℕ} (h : Root m) {p : ℕ} (hp : Inert p) : ¬p ∣ m := by
  intro hd
  obtain ⟨b,hb⟩ := h
  have ha := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    ((Int.natCast_dvd_natCast.mpr hd).trans hb)
  refine ZMod.nonsquare_of_jacobiSym_eq_neg_one hp.2 ⟨b, ?_⟩
  push_cast at ha ⊢
  linear_combination -ha

lemma prime_progression {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (N : ℕ)
    (h : ∀ p : ℕ, Inert p → p ∣ m → ¬p ∣ k) :
    ∃ j > N, ∀ p : ℕ, Inert p → p ∣ k + m*j → J(-5 | k+m*j) ≠ 1 := by
  let g := k.gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m hk
  have hk' : g*(k/g)=k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm' : g*(m/g)=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hm0 : m/g ≠ 0 := by intro e; rw [e,mul_zero] at hm'; omega
  obtain ⟨P,hP,hpr,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (k/g+(m/g)*N) hm0 (Nat.coprime_div_gcd_div_gcd hg)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega : k/g ≤ P)).mp hmod.symm
  have e : P = k/g + m/g*j := by omega
  have ej : N < j := by
    by_contra! hle
    have := Nat.mul_le_mul_left (m/g) hle
    omega
  have e' : k+m*j=g*P := by rw [e,mul_add, ← mul_assoc g (m/g),hm',hk']
  refine ⟨j,ej,?_⟩
  have hg' (p : ℕ) (hp : Inert p) (hd : p ∣ g) : False :=
    h p hp (hd.trans (Nat.gcd_dvd_right _ _)) (hd.trans (Nat.gcd_dvd_left _ _))
  intro p hp hd h1
  rw [e'] at hd h1
  have he : p=P := by
    have hd' := (hp.1.dvd_mul.mp hd).resolve_left (hg' p hp)
    exact (Nat.prime_dvd_prime_iff_eq hp.1 hpr).mp hd'
  subst p
  rw [jacobiSym.mul_right' _ hg.ne' hpr.ne_zero,hp.2] at h1
  obtain ⟨q,hq,hdq,heq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (show J(-5 | g) = -1 by linarith)
  exact hg' q ⟨hq,heq⟩ hdq
end A282161

namespace A282161
open OMA.S_oeis_a282161
open scoped NumberTheorySymbols

def Admissible (t D : ℕ) := Odd t ∧ Odd D ∧ ¬5 ∣ D ∧ Pair t D

lemma shifts9 (r : ℕ) :
    ∃ t D : ℕ, Admissible t D ∧ Root (5*t^4+D^2) ∧
    (5*t^4+D^2) % 9 = (5*r) % 9 := by
  rw [Nat.mul_mod 5 r]
  have h : r%9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases r%9
  · exact ⟨1,7,⟨⟨0,by decide⟩,⟨3,by decide⟩,by decide,
      ⟨2,72,by decide⟩⟩,⟨7,by decide⟩,by decide⟩
  · exact ⟨35,1071,⟨⟨17,by decide⟩,⟨535,by decide⟩,by decide,
      ⟨10290,21000,by decide⟩⟩,⟨714207,by decide⟩,by decide⟩
  · exact ⟨15,629,⟨⟨7,by decide⟩,⟨314,by decide⟩,by decide,
      ⟨1000,7290,by decide⟩⟩,⟨521899,by decide⟩,by decide⟩
  · exact ⟨1,1,⟨⟨0,by decide⟩,⟨0,by decide⟩,by decide,
      ⟨8,18,by decide⟩⟩,⟨1,by decide⟩,by decide⟩
  · exact ⟨5,63,⟨⟨2,by decide⟩,⟨31,by decide⟩,by decide,
      ⟨120,750,by decide⟩⟩,⟨6529,by decide⟩,by decide⟩
  · exact ⟨21,103,⟨⟨10,by decide⟩,⟨51,by decide⟩,by decide,
      ⟨4802,5832,by decide⟩⟩,⟨305381,by decide⟩,by decide⟩
  · exact ⟨5,91,⟨⟨2,by decide⟩,⟨45,by decide⟩,by decide,
      ⟨90,1000,by decide⟩⟩,⟨6391,by decide⟩,by decide⟩
  · exact ⟨7,189,⟨⟨3,by decide⟩,⟨94,by decide⟩,by decide,
      ⟨168,2058,by decide⟩⟩,⟨20597,by decide⟩,by decide⟩
  · exact ⟨3,583,⟨⟨1,by decide⟩,⟨291,by decide⟩,by decide,
      ⟨2,5832,by decide⟩⟩,⟨189117,by decide⟩,by decide⟩

lemma pair_scale {t D : ℕ} (h : Admissible t D) {c : ℕ} (hc : c ≡ 1 [MOD 90]) :
    Admissible (t*c) (D*c^2) := by
  obtain ⟨ht,hd,h5,a,b,ha,hb,he,hsub⟩ := h
  have hoc : Odd c := Nat.odd_iff.mpr (by unfold Nat.ModEq at hc; omega)
  have hc5 : ¬5 ∣ c := by unfold Nat.ModEq at hc; omega
  have hcpos : 0 < c := by omega
  refine ⟨ht.mul hoc,hd.mul hoc.pow,?_,a*(c:ℤ)^2,b*(c:ℤ)^2,
    by positivity,by positivity,?_,?_⟩
  · intro h
    exact hc5 ((by decide : Nat.Prime 5).dvd_of_dvd_pow
      ((((by decide : Nat.Prime 5).dvd_mul).mp h).resolve_left h5))
  · push_cast
    linear_combination (c:ℤ)^4 * he
  · push_cast
    linear_combination (c:ℤ)^2 * hsub

lemma inert90 {p : ℕ} (hp : Inert p) : ¬p ∣ 90 := by
  have h := inert_large hp
  have h1 : ¬p ∣ 2 := fun e => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) e)
  have h2 : ¬p ∣ 3 := fun e => (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) e)
  have h3 : ¬p ∣ 5 := fun e => (by omega : ¬p ≤ 5) (Nat.le_of_dvd (by decide) e)
  rw [show 90=2*(3*(3*5)) by decide]
  simp only [hp.1.dvd_mul,h1,h2,h3,or_self,not_false_eq_true]

lemma multiplier (M r : ℕ) (hM : 0 < M) :
    ∃ c : ℕ, c ≡ 1 [MOD 90] ∧ ∀ p : ℕ, Inert p → p ∣ M → (p ∣ c ↔ ¬p ∣ r) := by
  classical
  let S := M.primeFactors.filter (fun p => Inert p ∧ ¬p ∣ r)
  have co : (∏ p ∈ S, p).Coprime (90*r) := by
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨_,hi,hr⟩ := Finset.mem_filter.mp hp
    exact hi.1.coprime_iff_not_dvd.mpr (by simp [hi.1.dvd_mul,hr,inert90 hi])
  obtain ⟨c,hc,hc'⟩ := Nat.chineseRemainder co 0 1
  refine ⟨c,hc'.of_dvd (dvd_mul_right _ _),?_⟩
  intro p hp hpm
  constructor
  · intro hpc hpr
    have h1 := (hc'.dvd_iff (dvd_mul_of_dvd_right hpr 90)).mp hpc
    exact hp.1.not_dvd_one h1
  · intro hpr
    have hps : p ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp.1,hpm,hM.ne'⟩,hp,hpr⟩
    exact (Finset.dvd_prod_of_mem (fun x => x) hps).trans (Nat.modEq_zero_iff_dvd.mp hc)

lemma local_shift (M r : ℕ) (hM : 0 < M) :
    ∃ t D : ℕ, Admissible t D ∧ (5*t^4+D^2)%9=(5*r)%9 ∧
      ∀ p : ℕ, Inert p → p ∣ M → (p ∣ 5*t^4+D^2 ↔ ¬p ∣ r) := by
  obtain ⟨t,D,hp,hr,he⟩ := shifts9 r
  obtain ⟨c,hc,hpc⟩ := multiplier M r hM
  refine ⟨t*c,D*c^2,pair_scale hp hc,?_⟩
  rw [show 5*(t*c)^4+(D*c^2)^2=(5*t^4+D^2)*c^4 by ring]
  constructor
  · have h := ((hc.of_dvd (by decide : 9 ∣ 90)).pow 4).mul_left (5*t^4+D^2)
    rw [one_pow, mul_one] at h
    exact h.trans he
  intro p hi hd
  rw [hi.1.dvd_mul, or_iff_right (no_inert_root hr hi), ← hpc p hi hd]
  exact ⟨fun h => hi.1.dvd_of_dvd_pow h, fun h => dvd_pow h (by decide)⟩

lemma arrange (M r : ℕ) (hM : 0 < M) (hr : Hard r) :
    ∃ t D n k : ℕ, Admissible t D ∧ Hard n ∧ n ≡ r [MOD M] ∧
    5*t^4+D^2+9*k=5*n ∧ 3*D^2 ≤ k ∧ 0 < k ∧
    ∀ p : ℕ, Inert p → p ∣ 160*M → ¬p ∣ k := by
  obtain ⟨t,D,hp,he,hp'⟩ := local_shift (160*M) r (by positivity)
  let C := 5*t^4+D^2
  let L := C+27*D^2+1
  let n := r+288*(M*L)
  have hl : L ≤ M*L := by nlinarith
  have he' : C%9=(5*r)%9 := he
  have hs : C+27*D^2 < 5*n := by unfold n; unfold L at *; omega
  have hk : (5*n-C)%9=0 := by unfold n; omega
  obtain ⟨k,hk'⟩ := Nat.dvd_of_mod_eq_zero hk
  have hnk : C+9*k=5*n := by omega
  have hn : Hard n := by unfold n; unfold Hard at *; omega
  have hmod : n ≡ r [MOD M] := by
    rw [show n=r+288*L*M by unfold n; ring]
    simp
  refine ⟨t,D,n,k,hp,hn,hmod,hnk,by omega,by omega,?_⟩
  intro p hi hd hpk
  have hpm : p ∣ M := by
    rcases hi.1.dvd_mul.mp hd with h|h
    · have h2 : ¬p ∣ 2 := fun e => (by have := inert_large hi; omega : ¬p ≤ 2)
        (Nat.le_of_dvd (by decide) e)
      have h5 : ¬p ∣ 5 := fun e => (by have := inert_large hi; omega : ¬p ≤ 5)
        (Nat.le_of_dvd (by decide) e)
      rw [show 160 = 2^5*5 by decide] at h
      exact (h2 (hi.1.dvd_of_dvd_pow ((hi.1.dvd_mul.mp h).resolve_right h5))).elim
    · exact h
  have h5 : ¬p ∣ 5 := fun e => (by have := inert_large hi; omega : ¬p ≤ 5)
    (Nat.le_of_dvd (by decide) e)
  have hc : p ∣ C ↔ p ∣ r := by
    rw [Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpk 9),hnk,hi.1.dvd_mul,
      or_iff_right h5,hmod.dvd_iff hpm]
  exact iff_not_self (hc.symm.trans (hp' p hi hd))

lemma k_symbol {n t D k : ℕ} (hn : Hard n) (hp : Admissible t D)
    (he : 5*t^4+D^2+9*k=5*n) : J(-5 | k) = 1 := by
  obtain ⟨ht,hd,h5d,_⟩ := hp
  apply symbol_one
  · have hd' : D^2%5 ≠ 0 := fun e => h5d ((by decide : Nat.Prime 5).dvd_of_dvd_pow
      (Nat.dvd_of_mod_eq_zero e))
    have hs : D^2%5=0 ∨ D^2%5=1 ∨ D^2%5=4 := by exact_mod_cast residue5 D
    omega
  · have ht' := (odd_pow ht).2
    have hd' := (odd_pow hd).1
    unfold Hard at hn
    omega

theorem arbitrarily_large (M r N : ℕ) (hM : 0 < M) (hr : Hard r) :
    ∃ n > N, n ≡ r [MOD M] ∧ Hard n ∧ 1 < a n := by
  obtain ⟨t,D,n,k,hp,hn,hnr,he,hb,hk,ha⟩ := arrange M r hM hr
  obtain ⟨j,hj,havoid⟩ := prime_progression (m := 160*M) (by positivity) hk N ha
  let n' := n+288*(M*j)
  have hn' : Hard n' := by unfold n'; unfold Hard at *; omega
  have he' : 5*t^4+D^2+9*(k+160*M*j)=5*n' := by unfold n'; linarith
  have hs := k_symbol hn' hp he'
  have hroot := root_of_avoid (k := k+160*M*j) (fun p hi hd => havoid p hi hd hs)
  refine ⟨n',by have : j ≤ M*j := by nlinarith
                unfold n'; omega, ?_, hn', ?_⟩
  · rw [show n'=n+288*j*M by unfold n'; ring]
    simpa using hnr
  · exact sufficient hn' hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 he' (by omega) hroot

end A282161

namespace A282161.Check
open OMA.S_oeis_a282161

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a282161.R1.H1.lean (shifted positive squares)
abbrev Mask := ℕ × ℕ

def combine (a b : Mask) : Mask :=
  (a.1 ||| b.1, a.2 ||| b.2 ||| (a.1 &&& b.1))

def Sound (a : Mask) (P : Quad → Prop) : Prop :=
  ∀ n : ℕ, (a.1.testBit n = true → ∃ v ∈ reps n, P v) ∧
    (a.2.testBit n = true → 1 < OMA.S_oeis_a282161.a n)

lemma combine_sound {a b : Mask} {A B C : Quad → Prop}
    (ha : Sound a A) (hb : Sound b B)
    (hA : ∀ v, A v → C v) (hB : ∀ v, B v → C v) (hd : ∀ v, A v → B v → False) :
    Sound (combine a b) C := by
  intro n
  simp only [combine,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro (h|h)
    · obtain ⟨v,hv,hvv⟩ := (ha n).1 h
      exact ⟨v,hv,hA _ hvv⟩
    · obtain ⟨v,hv,hvv⟩ := (hb n).1 h
      exact ⟨v,hv,hB _ hvv⟩
  · rintro ((h|h)|⟨h,h'⟩)
    · exact (ha n).2 h
    · exact (hb n).2 h
    obtain ⟨v,hv,hvv⟩ := (ha n).1 h
    obtain ⟨w,hw,hww⟩ := (hb n).1 h'
    exact (Set.one_lt_ncard (finite_reps _)).mpr
      ⟨v,hv,w,hw,by rintro rfl; exact hd _ hvv hww⟩

def sqMask : ℕ → ℕ
  | 0 => 0
  | w+1 => (1 <<< (w+1)^2) ||| sqMask w

lemma sqBit {w n : ℕ} (h : (sqMask w).testBit n = true) :
    ∃ j : ℕ, 0 < j ∧ j^2=n := by
  induction w with
  | zero => simp [sqMask] at h
  | succ w ih =>
    simp only [sqMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨w+1,by omega,by omega⟩
    exact ih h

abbrev Line := ℕ × ℕ × ℕ × ℕ × ℕ

def key (v : Quad) := (v.1,(v.2.1:ℤ)-2*v.2.2.1)

def tag (l : Line) := (l.1*l.1,(l.2.1:ℤ)-2*l.2.2.1)

def ok (l : Line) : Bool :=
  decide ((12*((l.1*l.1:ℕ):ℤ))^2 + (5*(l.2.1:ℤ)-10*l.2.2.1)^2 = (l.2.2.2.1:ℤ)^2)

def onePoint (w : ℕ) (l : Line) (i : ℕ) : Mask :=
  (sqMask w <<< (l.1^4+(l.2.1+2*i)^2+(l.2.2.1+i)^2),0)

lemma point_sound {l : Line} (hl : ok l = true) (w i : ℕ) :
    Sound (onePoint w l i) (fun v => key v = tag l ∧ v.2.2.1 = l.2.2.1+i) := by
  obtain ⟨t,y,z,q,b⟩ := l
  have hq : (12*((t*t:ℕ):ℤ))^2 + (5*(y:ℤ)-10*z)^2=(q:ℤ)^2 := of_decide_eq_true hl
  intro n
  simp only [onePoint,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,by simp⟩
  rintro ⟨hle,h⟩
  obtain ⟨j,hj,he⟩ := sqBit h
  refine ⟨(t*t,y+2*i,z+i,j),?_,?_,rfl⟩
  · change P n (t*t) (y+2*i) (z+i) j
    refine ⟨hj,⟨t,rfl⟩,⟨q,?_⟩,?_⟩
    · push_cast at hq ⊢
      linear_combination hq
    · rw [show (t*t)^2=t^4 by ring]
      omega
  · simp only [key, tag, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩

def lineMask (w : ℕ) (l : Line) : ℕ → Mask
  | 0 => (0,0)
  | i+1 => combine (onePoint w l i) (lineMask w l i)

lemma line_sound {l : Line} (hl : ok l = true) (w i : ℕ) :
    Sound (lineMask w l i) (fun v => key v = tag l ∧ v.2.2.1 < l.2.2.1+i) := by
  induction i with
  | zero => intro n; simp [lineMask]
  | succ i ih =>
    apply combine_sound (point_sound hl w i) ih
    · exact fun v h => ⟨h.1,by omega⟩
    · exact fun v h => ⟨h.1,by omega⟩
    · intro v a b; omega

def cover (w : ℕ) : List Line → Mask
  | [] => (0,0)
  | l::ls => combine (lineMask w l l.2.2.2.2) (cover w ls)

lemma cover_sound (w : ℕ) {ls : List Line} (ho : ls.all ok = true)
    (hd : (ls.map tag).Nodup) : Sound (cover w ls) (fun v => key v ∈ ls.map tag) := by
  induction ls with
  | nil => intro n; simp [cover]
  | cons l ls ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ho
    simp only [List.map_cons,List.nodup_cons] at hd
    apply combine_sound (line_sound ho.1 w l.2.2.2.2) (ih ho.2 hd.2)
    · exact fun v h => List.mem_cons.mpr (.inl h.1)
    · exact fun v h => List.mem_cons.mpr (.inr h)
    · exact fun v a b => hd.1 (a.1 ▸ b)

def need : ℕ → ℕ
  | 0 => 0x90808080
  | b+1 => need b ||| (need b <<< (32*2^b))

lemma need_bit (b n : ℕ) (hn : n < 32*2^b) (hh : Hard n) :
    (need b).testBit n = true := by
  induction b generalizing n with
  | zero =>
    have h : n=7 ∨ n=15 ∨ n=23 ∨ n=28 ∨ n=31 := by unfold Hard at hh; omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  | succ b ih =>
    rw [pow_succ] at hn
    simp only [need,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : n < 32*2^b
    · exact .inl (ih n h hh)
    · exact .inr ⟨by omega,ih _ (by omega) (by unfold Hard at *; omega)⟩

def exempt : List ℕ → ℕ
  | [] => 0
  | m::ms => (1 <<< m) ||| exempt ms

lemma exempt_mem {ls : List ℕ} {n : ℕ} (h : (exempt ls).testBit n = true) : n ∈ ls := by
  induction ls with
  | nil => simp [exempt] at h
  | cons m ls ih =>
    simp only [exempt,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with h|h
    · exact List.mem_cons.mpr (.inl (by omega))
    · exact List.mem_cons.mpr (.inr (ih h))

def exceptions : List ℕ := [23,28,79,119,191,223,263,463,703,860,1052]

def Verified (b w : ℕ) (ls : List Line) : Prop :=
  ls.all ok = true ∧ (ls.map tag).Nodup ∧
    ((cover w ls).2 ||| exempt exceptions) &&& need b = need b

lemma verified_sound {b w : ℕ} {ls : List Line} (hc : Verified b w ls) (n : ℕ)
    (hn : n < 32*2^b) (hh : Hard n) (hs : n ∉ seeds) : 1 < a n := by
  obtain ⟨ho,hd,he⟩ := hc
  have h := congrArg (fun x => Nat.testBit x n) he
  simp only [Nat.testBit_and,Nat.testBit_or,need_bit b n hn hh,Bool.and_true,
    Bool.or_eq_true] at h
  rcases h with h | h
  · exact (cover_sound w ho hd n).2 h
  · have := exempt_mem h
    exact (hs (by simp [seeds]; right; simpa [exceptions] using this)).elim

end A282161.Check

namespace A282161.Check

def lines : List Line := [
  (1, 7, 0, 37, 322),
  (1, 1, 4, 37, 323),
  (1, 1, 0, 13, 324),
  (1, 1, 1, 13, 323),
  (1, 0, 0, 12, 324),
  (2, 18, 0, 102, 315),
  (2, 0, 9, 102, 322),
  (3, 583, 0, 2917, 68),
  (3, 1, 292, 2917, 244),
  (3, 145, 0, 733, 264),
  (3, 1, 73, 733, 307),
  (3, 96, 0, 492, 284),
  (3, 0, 48, 492, 308),
  (3, 63, 0, 333, 299),
  (3, 1, 32, 333, 314),
  (3, 9, 0, 117, 316),
  (3, 1, 5, 117, 315),
  (3, 0, 0, 108, 324),
  (5, 1, 450, 4505, 176),
  (5, 448, 0, 2260, 130),
  (5, 0, 224, 2260, 252),
  (5, 297, 0, 1515, 196),
  (5, 1, 149, 1515, 271),
  (5, 221, 0, 1145, 223),
  (5, 1, 111, 1145, 292),
  (5, 175, 0, 925, 228),
  (5, 1, 88, 925, 244),
  (5, 144, 0, 780, 232),
  (5, 0, 72, 780, 286),
  (5, 91, 0, 545, 260),
  (5, 1, 46, 545, 302),
  (5, 80, 0, 500, 262),
  (5, 0, 40, 500, 230),
  (5, 63, 0, 435, 239),
  (5, 1, 32, 435, 284),
  (5, 45, 0, 375, 215),
  (5, 1, 23, 375, 17),
  (5, 32, 0, 340, 172),
  (5, 0, 16, 340, 150),
  (5, 25, 0, 325, 116),
  (5, 1, 13, 325, 3),
  (5, 11, 0, 305, 258),
  (5, 1, 6, 305, 298),
  (5, 0, 0, 300, 138),
  (6, 0, 81, 918, 234),
  (6, 78, 0, 582, 199),
  (6, 0, 39, 582, 76),
  (7, 1, 410, 4137, 89),
  (7, 1, 237, 2437, 22),
  (7, 343, 0, 1813, 14),
  (7, 1, 172, 1813, 86),
  (7, 1, 25, 637, 66),
  (9, 1, 284, 2997, 6),
  (9, 1, 41, 1053, 85)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
lemma checked : Verified 14 724 lines := by
  unfold Verified
  decide +kernel

theorem interval (n : ℕ) (hn : n < 524288) (hh : Hard n) (hs : n ∉ seeds) :
    1 < OMA.S_oeis_a282161.a n :=
  verified_sound checked n hn hh hs

end A282161.Check

namespace A282161.Check
open OMA.S_oeis_a282161

def wBits (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => if (w+1)^2%32=d then (1 <<< ((w+1)^2/32)) ||| wBits d w else wBits d w

lemma wBits_sound {d w k : ℕ} (h : (wBits d w).testBit k = true) :
    ∃ j : ℕ, 0 < j ∧ j^2=32*k+d := by
  induction w with
  | zero => simp [wBits] at h
  | succ w ih =>
    rw [wBits] at h
    split at h
    · simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      rcases h with h|h
      · exact ⟨w+1,by omega,by omega⟩
      exact ih h
    exact ih h

def cached (d : ℕ) : ℕ :=
  if d = 0 then wBits 0 2896 else
  if d = 1 then wBits 1 2896 else
  if d = 4 then wBits 4 2896 else
  if d = 9 then wBits 9 2896 else
  if d = 16 then wBits 16 2896 else
  if d = 17 then wBits 17 2896 else
  if d = 25 then wBits 25 2896 else
  0

lemma cached_eq (d k : ℕ) (h : (cached d).testBit k = true) : (wBits d 2896).testBit k = true := by
  unfold cached at h
  split_ifs at h <;> first | subst d; assumption | simp at h

def unitBits (r b : ℕ) :=
  let d := (r+32-b%32)%32
  cached d <<< ((b+d)/32)

lemma unit_sound {r b k : ℕ} (hr : r < 32) (h : (unitBits r b).testBit k = true) :
    ∃ j : ℕ, 0 < j ∧ b+j^2=32*k+r := by
  simp only [unitBits,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨j,hj,he⟩ := wBits_sound (cached_eq _ _ h.2)
  exact ⟨j,hj,by omega⟩

def addOne (m : ℕ) (a : Mask) := if m=0 then a else combine (m,0) a

lemma addOne_eq (m : ℕ) (a : Mask) : addOne m a = combine (m,0) a := by
  by_cases h : m=0
  · simp [addOne,h,combine]
  · simp [addOne,h]

def pat (r b u : ℕ) : ℕ → Mask
  | 0 => (0,0)
  | i+1 => addOne (unitBits r (b+2*u*i+5*i^2)) (pat r b u i)

lemma pat_sound {r : ℕ} (hr : r < 32) (b u k i : ℕ) :
    let F := fun j : ℕ => ∃ w : ℕ, 0 < w ∧ b+2*u*j+5*j^2+w^2=32*k+r
    ((pat r b u i).1.testBit k = true → ∃ j < i, F j) ∧
    ((pat r b u i).2.testBit k = true → ∃ j < i, ∃ j' < i, j ≠ j' ∧ F j ∧ F j') := by
  induction i with
  | zero => simp [pat]
  | succ i ih =>
    dsimp only at *
    simp only [pat,addOne_eq,combine,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · exact ⟨i,by omega,unit_sound hr h⟩
      obtain ⟨j,hj,e⟩ := ih.1 h
      exact ⟨j,by omega,e⟩
    · rintro ((h|h)|⟨h,h'⟩)
      · simp at h
      · obtain ⟨j,hj,j',hj',hjj,e,e'⟩ := ih.2 h
        exact ⟨j,by omega,j',by omega,hjj,e,e'⟩
      · obtain ⟨j,hj,e⟩ := ih.1 h'
        exact ⟨i,by omega,j,by omega,by omega,unit_sound hr h,e⟩

def start (l : Line) := l.1^4+l.2.1^2+l.2.2.1^2

def slope (l : Line) := 2*l.2.1+l.2.2.1

def findPat (r b u : ℕ) : List (ℕ × ℕ) → Mask
  | [] => pat r b u 1176
  | (v,c)::rest => if u=v ∧ b=c then pat r c v 1176 else findPat r b u rest

lemma findPat_eq (r b u : ℕ) (ls : List (ℕ × ℕ)) : findPat r b u ls = pat r b u 1176 := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨v,c⟩ := p
    rw [findPat]
    split
    · next h => rw [h.1,h.2]
    · exact ih

def cacheKeys : List (ℕ × ℕ) := [
  (600, 1), (600, 4), (600, 6), (600, 14), (600, 17), (600, 30),
  (601, 1), (601, 11), (601, 14), (601, 19), (601, 27), (601, 30),
  (602, 2), (602, 5), (602, 10), (602, 24), (602, 26), (603, 9),
  (603, 11), (603, 19), (603, 22), (603, 27), (604, 1), (604, 6),
  (604, 14), (604, 17), (604, 20), (604, 30)]

def laneMask (r : ℕ) (l : Line) : Mask :=
  let a := findPat r (start l%32) (slope l) cacheKeys
  (a.1 <<< (start l/32), a.2 <<< (start l/32))

def laneCover (r : ℕ) : List Line → Mask
  | [] => (0,0)
  | l::ls => combine (laneMask r l) (laneCover r ls)

def At (r : ℕ) (a : Mask) (Q : Quad → Prop) : Prop :=
  ∀ k : ℕ, (a.1.testBit k = true → ∃ v ∈ reps (32*k+r), Q v) ∧
    (a.2.testBit k = true → 1 < OMA.S_oeis_a282161.a (32*k+r))

lemma lane_point {r k : ℕ} {l : Line} (hl : ok l = true)
    (hk : start l/32 ≤ k) {i : ℕ}
    (h : ∃ w : ℕ, 0 < w ∧ start l%32+2*slope l*i+5*i^2+w^2=32*(k-start l/32)+r) :
    ∃ v ∈ reps (32*k+r), key v = tag l ∧ v.2.2.1 = l.2.2.1+i := by
  obtain ⟨j,hj,he⟩ := h
  have e : start l+2*slope l*i+5*i^2+j^2=32*k+r := by omega
  obtain ⟨t,y,z,q,b⟩ := l
  have hq : (12*((t*t:ℕ):ℤ))^2 + (5*(y:ℤ)-10*z)^2=(q:ℤ)^2 := of_decide_eq_true hl
  refine ⟨(t*t,y+2*i,z+i,j),?_,?_,rfl⟩
  · change P (32*k+r) (t*t) (y+2*i) (z+i) j
    refine ⟨hj,⟨t,rfl⟩,⟨q,?_⟩,?_⟩
    · push_cast at hq ⊢
      linear_combination hq
    · simp only [start,slope] at e
      linear_combination e
  · simp only [key,tag,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

lemma lane_sound {r : ℕ} (hr : r < 32) {l : Line} (hl : ok l = true) :
    At r (laneMask r l) (fun v => key v = tag l) := by
  intro k
  simp only [laneMask,findPat_eq,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  have h := pat_sound hr (start l%32) (slope l) (k-start l/32) 1176
  constructor
  · rintro ⟨hk,hp⟩
    obtain ⟨i,_,hi⟩ := h.1 hp
    obtain ⟨v,hv,e,_⟩ := lane_point hl hk hi
    exact ⟨v,hv,e⟩
  · rintro ⟨hk,hp⟩
    obtain ⟨i,_,j,_,hne,hi,hj⟩ := h.2 hp
    obtain ⟨v,hv,_,ev⟩ := lane_point hl hk hi
    obtain ⟨w,hw,_,ew⟩ := lane_point hl hk hj
    exact (Set.one_lt_ncard (finite_reps _)).mpr
      ⟨v,hv,w,hw,by rintro rfl; omega⟩

lemma lane_cover_sound {r : ℕ} (hr : r < 32) {ls : List Line} (ho : ls.all ok = true)
    (hd : (ls.map tag).Nodup) : At r (laneCover r ls) (fun v => key v ∈ ls.map tag) := by
  induction ls with
  | nil => intro k; simp [laneCover]
  | cons l ls ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ho
    simp only [List.map_cons,List.nodup_cons] at hd
    intro k
    have ha := lane_sound hr ho.1 k
    have hb := ih ho.2 hd.2 k
    simp only [laneCover,combine,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · obtain ⟨v,hv,hvv⟩ := ha.1 h
        exact ⟨v,hv,List.mem_cons.mpr (.inl hvv)⟩
      · obtain ⟨v,hv,hvv⟩ := hb.1 h
        exact ⟨v,hv,List.mem_cons.mpr (.inr hvv)⟩
    · rintro ((h|h)|⟨h,h'⟩)
      · exact ha.2 h
      · exact hb.2 h
      obtain ⟨v,hv,hvv⟩ := ha.1 h
      obtain ⟨w,hw,hww⟩ := hb.1 h'
      exact (Set.one_lt_ncard (finite_reps _)).mpr
        ⟨v,hv,w,hw,by rintro rfl; exact hd.1 (hvv ▸ hww)⟩

lemma extract_bit {x k lo hi : ℕ} (hk : lo ≤ k) (hk' : k < hi)
    (e : (x ||| ((1 <<< lo)-1)) % (1 <<< hi) = (1 <<< hi)-1) :
    x.testBit k = true := by
  simp only [Nat.shiftLeft_eq, one_mul] at e
  have he := congrArg (fun z => Nat.testBit z k) e
  simpa [hk',Nat.not_lt.mpr hk] using he

lemma lane_interval {r : ℕ} {ls : List Line} (hr : r < 32)
    (cert : ls.all ok = true ∧ (ls.map tag).Nodup ∧
    ((laneCover r ls).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1)
    {k : ℕ} (hk : 16384 ≤ k) (hk' : k < 262144) : 1 < a (32*k+r) := by
  obtain ⟨ho,hd,e⟩ := cert
  apply (lane_cover_sound hr ho hd k).2
  exact extract_bit hk hk' e
end A282161.Check

namespace A282161.Check
def rows7 : List Line := [
  (1, 239, 123, 37, 0),
  (1, 241, 121, 13, 0),
  (1, 240, 120, 12, 0),
  (1, 241, 120, 13, 0),
  (1, 243, 118, 37, 0),
  (3, 211, 178, 733, 0),
  (3, 222, 159, 492, 0),
  (3, 229, 146, 333, 0),
  (3, 239, 124, 117, 0),
  (3, 240, 120, 108, 0),
  (3, 243, 117, 117, 0),
  (3, 253, 95, 333, 0),
  (3, 260, 82, 492, 0),
  (3, 269, 62, 733, 0),
  (5, 181, 239, 1515, 0),
  (5, 197, 209, 1145, 0),
  (5, 205, 190, 925, 0),
  (5, 212, 178, 780, 0),
  (5, 223, 157, 545, 0),
  (5, 224, 152, 500, 0),
  (5, 229, 146, 435, 0),
  (5, 231, 138, 375, 0),
  (5, 234, 133, 340, 0),
  (5, 235, 130, 325, 0),
  (5, 239, 125, 305, 0),
  (5, 240, 120, 300, 0),
  (5, 243, 116, 305, 0),
  (5, 245, 110, 325, 0),
  (5, 248, 108, 340, 0),
  (5, 249, 102, 375, 0),
  (5, 253, 95, 435, 0),
  (5, 256, 88, 500, 0),
  (5, 259, 84, 545, 0),
  (5, 270, 63, 780, 0),
  (5, 275, 50, 925, 0),
  (5, 285, 32, 1145, 0),
  (5, 301, 2, 1515, 0),
  (7, 203, 196, 1113, 0),
  (7, 218, 165, 812, 0),
  (7, 231, 140, 637, 0),
  (7, 240, 120, 588, 0),
  (7, 251, 101, 637, 0),
  (7, 264, 76, 812, 0),
  (7, 279, 45, 1113, 0),
  (9, 225, 153, 1053, 0),
  (9, 240, 120, 972, 0),
  (9, 257, 88, 1053, 0),
  (11, 203, 195, 1727, 0),
  (11, 217, 169, 1573, 0),
  (11, 240, 120, 1452, 0),
  (11, 265, 72, 1573, 0),
  (11, 279, 46, 1727, 0),
  (13, 207, 188, 2197, 0),
  (13, 240, 120, 2028, 0),
  (13, 275, 53, 2197, 0),
  (15, 184, 236, 3060, 0),
  (15, 195, 210, 2925, 0),
  (15, 221, 160, 2745, 0),
  (15, 229, 143, 2715, 0),
  (15, 240, 120, 2700, 0),
  (15, 253, 98, 2715, 0),
  (15, 261, 81, 2745, 0),
  (15, 285, 30, 2925, 0),
  (15, 298, 5, 3060, 0)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
lemma lane7 : rows7.all ok = true ∧ (rows7.map tag).Nodup ∧
    ((laneCover 7 rows7).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1 := by
  decide +kernel

def rows15 : List Line := [
  (1, 239, 123, 37, 0),
  (1, 241, 121, 13, 0),
  (1, 240, 120, 12, 0),
  (1, 241, 120, 13, 0),
  (1, 243, 118, 37, 0),
  (3, 211, 178, 733, 0),
  (3, 222, 159, 492, 0),
  (3, 229, 146, 333, 0),
  (3, 239, 124, 117, 0),
  (3, 240, 120, 108, 0),
  (3, 243, 117, 117, 0),
  (3, 253, 95, 333, 0),
  (3, 260, 82, 492, 0),
  (3, 269, 62, 733, 0),
  (5, 181, 239, 1515, 0),
  (5, 197, 209, 1145, 0),
  (5, 205, 190, 925, 0),
  (5, 212, 178, 780, 0),
  (5, 223, 157, 545, 0),
  (5, 224, 152, 500, 0),
  (5, 229, 146, 435, 0),
  (5, 231, 138, 375, 0),
  (5, 234, 133, 340, 0),
  (5, 235, 130, 325, 0),
  (5, 239, 125, 305, 0),
  (5, 240, 120, 300, 0),
  (5, 243, 116, 305, 0),
  (5, 245, 110, 325, 0),
  (5, 248, 108, 340, 0),
  (5, 249, 102, 375, 0),
  (5, 253, 95, 435, 0),
  (5, 256, 88, 500, 0),
  (5, 259, 84, 545, 0),
  (5, 270, 63, 780, 0),
  (5, 275, 50, 925, 0),
  (5, 285, 32, 1145, 0),
  (5, 301, 2, 1515, 0),
  (7, 203, 196, 1113, 0),
  (7, 218, 165, 812, 0),
  (7, 231, 140, 637, 0),
  (7, 240, 120, 588, 0),
  (7, 251, 101, 637, 0),
  (7, 264, 76, 812, 0),
  (7, 279, 45, 1113, 0),
  (9, 225, 153, 1053, 0),
  (9, 240, 120, 972, 0),
  (9, 257, 88, 1053, 0),
  (11, 203, 195, 1727, 0),
  (11, 217, 169, 1573, 0),
  (11, 240, 120, 1452, 0),
  (11, 265, 72, 1573, 0),
  (11, 279, 46, 1727, 0),
  (13, 207, 188, 2197, 0),
  (13, 240, 120, 2028, 0),
  (13, 275, 53, 2197, 0),
  (15, 184, 236, 3060, 0),
  (15, 195, 210, 2925, 0),
  (15, 221, 160, 2745, 0),
  (15, 229, 143, 2715, 0),
  (15, 240, 120, 2700, 0),
  (15, 253, 98, 2715, 0),
  (15, 261, 81, 2745, 0),
  (15, 285, 30, 2925, 0),
  (15, 298, 5, 3060, 0)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
lemma lane15 : rows15.all ok = true ∧ (rows15.map tag).Nodup ∧
    ((laneCover 15 rows15).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1 := by
  decide +kernel

def rows23 : List Line := [
  (1, 239, 123, 37, 0),
  (1, 241, 121, 13, 0),
  (1, 240, 120, 12, 0),
  (1, 241, 120, 13, 0),
  (1, 243, 118, 37, 0),
  (3, 211, 178, 733, 0),
  (3, 222, 159, 492, 0),
  (3, 229, 146, 333, 0),
  (3, 239, 124, 117, 0),
  (3, 240, 120, 108, 0),
  (3, 243, 117, 117, 0),
  (3, 253, 95, 333, 0),
  (3, 260, 82, 492, 0),
  (3, 269, 62, 733, 0),
  (5, 181, 239, 1515, 0),
  (5, 197, 209, 1145, 0),
  (5, 205, 190, 925, 0),
  (5, 212, 178, 780, 0),
  (5, 223, 157, 545, 0),
  (5, 224, 152, 500, 0),
  (5, 229, 146, 435, 0),
  (5, 231, 138, 375, 0),
  (5, 234, 133, 340, 0),
  (5, 235, 130, 325, 0),
  (5, 239, 125, 305, 0),
  (5, 240, 120, 300, 0),
  (5, 243, 116, 305, 0),
  (5, 245, 110, 325, 0),
  (5, 248, 108, 340, 0),
  (5, 249, 102, 375, 0),
  (5, 253, 95, 435, 0),
  (5, 256, 88, 500, 0),
  (5, 259, 84, 545, 0),
  (5, 270, 63, 780, 0),
  (5, 275, 50, 925, 0),
  (5, 285, 32, 1145, 0),
  (5, 301, 2, 1515, 0),
  (7, 203, 196, 1113, 0),
  (7, 218, 165, 812, 0),
  (7, 231, 140, 637, 0),
  (7, 240, 120, 588, 0),
  (7, 251, 101, 637, 0),
  (7, 264, 76, 812, 0),
  (7, 279, 45, 1113, 0),
  (9, 225, 153, 1053, 0),
  (9, 240, 120, 972, 0),
  (9, 257, 88, 1053, 0),
  (11, 203, 195, 1727, 0),
  (11, 217, 169, 1573, 0),
  (11, 240, 120, 1452, 0),
  (11, 265, 72, 1573, 0),
  (11, 279, 46, 1727, 0),
  (13, 207, 188, 2197, 0),
  (13, 240, 120, 2028, 0),
  (13, 275, 53, 2197, 0),
  (15, 184, 236, 3060, 0),
  (15, 195, 210, 2925, 0),
  (15, 221, 160, 2745, 0),
  (15, 229, 143, 2715, 0),
  (15, 240, 120, 2700, 0),
  (15, 253, 98, 2715, 0),
  (15, 261, 81, 2745, 0),
  (15, 285, 30, 2925, 0),
  (15, 298, 5, 3060, 0)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
lemma lane23 : rows23.all ok = true ∧ (rows23.map tag).Nodup ∧
    ((laneCover 23 rows23).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1 := by
  decide +kernel

def rows28 : List Line := [
  (1, 239, 123, 37, 0),
  (1, 241, 121, 13, 0),
  (1, 241, 120, 13, 0),
  (1, 243, 118, 37, 0),
  (2, 238, 128, 102, 0),
  (2, 244, 113, 102, 0),
  (3, 211, 178, 733, 0),
  (3, 229, 146, 333, 0),
  (3, 239, 124, 117, 0),
  (3, 243, 117, 117, 0),
  (3, 253, 95, 333, 0),
  (3, 269, 62, 733, 0),
  (5, 181, 239, 1515, 0),
  (5, 197, 209, 1145, 0),
  (5, 205, 190, 925, 0),
  (5, 223, 157, 545, 0),
  (5, 229, 146, 435, 0),
  (5, 231, 138, 375, 0),
  (5, 235, 130, 325, 0),
  (5, 239, 125, 305, 0),
  (5, 243, 116, 305, 0),
  (5, 245, 110, 325, 0),
  (5, 249, 102, 375, 0),
  (5, 253, 95, 435, 0),
  (5, 259, 84, 545, 0),
  (5, 275, 50, 925, 0),
  (5, 285, 32, 1145, 0),
  (5, 301, 2, 1515, 0),
  (6, 208, 185, 918, 0),
  (6, 226, 152, 582, 0),
  (6, 256, 89, 582, 0),
  (6, 274, 56, 918, 0),
  (7, 203, 196, 1113, 0),
  (7, 231, 140, 637, 0),
  (7, 251, 101, 637, 0),
  (7, 279, 45, 1113, 0),
  (9, 225, 153, 1053, 0),
  (9, 257, 88, 1053, 0),
  (10, 194, 216, 1690, 0),
  (10, 226, 148, 1250, 0),
  (10, 230, 142, 1230, 0),
  (10, 252, 99, 1230, 0),
  (10, 254, 92, 1250, 0),
  (10, 288, 25, 1690, 0),
  (11, 203, 195, 1727, 0),
  (11, 217, 169, 1573, 0),
  (11, 265, 72, 1573, 0),
  (11, 279, 46, 1727, 0),
  (13, 207, 188, 2197, 0),
  (13, 275, 53, 2197, 0),
  (14, 188, 227, 2702, 0),
  (14, 294, 14, 2702, 0),
  (15, 195, 210, 2925, 0),
  (15, 221, 160, 2745, 0),
  (15, 229, 143, 2715, 0),
  (15, 253, 98, 2715, 0),
  (15, 261, 81, 2745, 0),
  (15, 285, 30, 2925, 0)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
lemma lane28 : rows28.all ok = true ∧ (rows28.map tag).Nodup ∧
    ((laneCover 28 rows28).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1 := by
  decide +kernel

def rows31 : List Line := [
  (1, 239, 123, 37, 0),
  (1, 241, 121, 13, 0),
  (1, 240, 120, 12, 0),
  (1, 241, 120, 13, 0),
  (1, 243, 118, 37, 0),
  (3, 211, 178, 733, 0),
  (3, 222, 159, 492, 0),
  (3, 229, 146, 333, 0),
  (3, 239, 124, 117, 0),
  (3, 240, 120, 108, 0),
  (3, 243, 117, 117, 0),
  (3, 253, 95, 333, 0),
  (3, 260, 82, 492, 0),
  (3, 269, 62, 733, 0),
  (5, 181, 239, 1515, 0),
  (5, 197, 209, 1145, 0),
  (5, 205, 190, 925, 0),
  (5, 212, 178, 780, 0),
  (5, 223, 157, 545, 0),
  (5, 224, 152, 500, 0),
  (5, 229, 146, 435, 0),
  (5, 231, 138, 375, 0),
  (5, 234, 133, 340, 0),
  (5, 235, 130, 325, 0),
  (5, 239, 125, 305, 0),
  (5, 240, 120, 300, 0),
  (5, 243, 116, 305, 0),
  (5, 245, 110, 325, 0),
  (5, 248, 108, 340, 0),
  (5, 249, 102, 375, 0),
  (5, 253, 95, 435, 0),
  (5, 256, 88, 500, 0),
  (5, 259, 84, 545, 0),
  (5, 270, 63, 780, 0),
  (5, 275, 50, 925, 0),
  (5, 285, 32, 1145, 0),
  (5, 301, 2, 1515, 0),
  (7, 203, 196, 1113, 0),
  (7, 218, 165, 812, 0),
  (7, 231, 140, 637, 0),
  (7, 240, 120, 588, 0),
  (7, 251, 101, 637, 0),
  (7, 264, 76, 812, 0),
  (7, 279, 45, 1113, 0),
  (9, 225, 153, 1053, 0),
  (9, 240, 120, 972, 0),
  (9, 257, 88, 1053, 0),
  (11, 203, 195, 1727, 0),
  (11, 217, 169, 1573, 0),
  (11, 240, 120, 1452, 0),
  (11, 265, 72, 1573, 0),
  (11, 279, 46, 1727, 0),
  (13, 207, 188, 2197, 0),
  (13, 240, 120, 2028, 0),
  (13, 275, 53, 2197, 0),
  (15, 184, 236, 3060, 0),
  (15, 195, 210, 2925, 0),
  (15, 221, 160, 2745, 0),
  (15, 229, 143, 2715, 0),
  (15, 240, 120, 2700, 0),
  (15, 253, 98, 2715, 0),
  (15, 261, 81, 2745, 0),
  (15, 285, 30, 2925, 0),
  (15, 298, 5, 3060, 0)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
lemma lane31 : rows31.all ok = true ∧ (rows31.map tag).Nodup ∧
    ((laneCover 31 rows31).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1 := by
  decide +kernel


theorem big_interval {n : ℕ} (hh : Hard n) (hs : n ∉ seeds) (hn : n < 8388608) :
    1 < OMA.S_oeis_a282161.a n := by
  by_cases h : n < 524288
  · exact interval n h hh hs
  have hk : 16384 ≤ n/32 := by omega
  have hk' : n/32 < 262144 := by omega
  have hm : n%32=7 ∨ n%32=15 ∨ n%32=23 ∨ n%32=28 ∨ n%32=31 := by
    unfold Hard at hh
    omega
  rcases hm with he|he|he|he|he
  · simpa only [show 32*(n/32)+7=n by omega] using lane_interval (by decide : 7<32) lane7 hk hk'
  · simpa only [show 32*(n/32)+15=n by omega] using lane_interval (by decide : 15<32) lane15 hk hk'
  · simpa only [show 32*(n/32)+23=n by omega] using lane_interval (by decide : 23<32) lane23 hk hk'
  · simpa only [show 32*(n/32)+28=n by omega] using lane_interval (by decide : 28<32) lane28 hk hk'
  · simpa only [show 32*(n/32)+31=n by omega] using lane_interval (by decide : 31<32) lane31 hk hk'
end A282161.Check

namespace A282161
open OMA.S_oeis_a282161
open scoped NumberTheorySymbols

lemma available (n : ℕ) (hn : 8388608 ≤ n) :
    ∃ t D k : ℕ, Admissible t D ∧ 5*t^4+D^2+9*k=5*n ∧ 3*D^2 ≤ k ∧ 0 < k := by
  have h : n%9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases he : n%9
  · refine ⟨1,7,(5*n-54)/9,⟨⟨0,by decide⟩,⟨3,by decide⟩,by decide,
      ⟨2,72,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨35,1071,(5*n-8650166)/9,⟨⟨17,by decide⟩,⟨535,by decide⟩,by decide,
      ⟨10290,21000,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨15,629,(5*n-648766)/9,⟨⟨7,by decide⟩,⟨314,by decide⟩,by decide,
      ⟨1000,7290,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨1,1,(5*n-6)/9,⟨⟨0,by decide⟩,⟨0,by decide⟩,by decide,
      ⟨8,18,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨5,63,(5*n-7094)/9,⟨⟨2,by decide⟩,⟨31,by decide⟩,by decide,
      ⟨120,750,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨21,103,(5*n-983014)/9,⟨⟨10,by decide⟩,⟨51,by decide⟩,by decide,
      ⟨4802,5832,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨5,91,(5*n-11406)/9,⟨⟨2,by decide⟩,⟨45,by decide⟩,by decide,
      ⟨90,1000,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨7,189,(5*n-47726)/9,⟨⟨3,by decide⟩,⟨94,by decide⟩,by decide,
      ⟨168,2058,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨3,583,(5*n-340294)/9,⟨⟨1,by decide⟩,⟨291,by decide⟩,by decide,
      ⟨2,5832,by decide⟩⟩,?_⟩
    norm_num
    omega

lemma obstruction {n t D k : ℕ} (hh : Hard n) (h1 : a n ≤ 1)
    (hp : Admissible t D) (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k) (hk : 0 < k) :
    ∃ p : ℕ, Inert p ∧ p ∣ k ∧ p^2 ≤ k := by
  by_contra h
  have hroot : RootUpToSquare k :=
    root_of_avoid (fun _ hi hd => h (small_inert hk (k_symbol hh hp he) hi hd))
  exact (not_lt_of_ge h1) (sufficient hh hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 he hb hroot)
end A282161

namespace A282161
open OMA.S_oeis_a282161
open scoped NumberTheorySymbols

lemma many_goal {n : ℕ} (h : 1 < a n) : GoalAt n :=
  ⟨by omega,fun e => False.elim (by omega)⟩

theorem below (n : ℕ) (hn : 0 < n) (hu : n < 8388608) : GoalAt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact scale_goal (ih m (by omega) (by omega) (by omega))
    by_cases hh : Hard n
    · by_cases hs : n ∈ seeds
      · exact seed_goal hs
      exact many_goal (Check.big_interval hh hs hu)
    exact easy_goal hn hd hh

lemma not_seed {n : ℕ} (hn : 8388608 ≤ n) : n ∉ seeds := by
  simp [seeds]; omega

theorem tail_iff :
    (∀ n : ℕ, 0 < n → GoalAt n) ↔ (∀ n ≥ 8388608, Hard n → 1 < a n) := by
  rw [equivalence]
  constructor
  · intro h n hn hh
    rw [count_codes hh]
    exact (Set.one_lt_ncard (finite_codes hh)).mpr (h n hh (not_seed hn))
  · intro h n hh hs
    apply (Set.one_lt_ncard (finite_codes hh)).mp
    rw [← count_codes hh]
    by_cases hn : n < 8388608
    · exact Check.big_interval hh hs hn
    exact h n (by omega) hh

def Test (n t D k : ℕ) : Prop :=
  Admissible t D ∧ 5*t^4+D^2+9*k=5*n ∧ 3*D^2 ≤ k ∧ 0 < k

lemma two_bad_primes {q : ℕ} (hq : Squarefree q) (hj : J(-5 | q) = 1)
    (hb : ¬Root q) : ∃ p r : ℕ, Inert p ∧ Inert r ∧ p ≠ r ∧ p*r ∣ q := by
  obtain ⟨p,hp,hd⟩ : ∃ p : ℕ, Inert p ∧ p ∣ q := by
    by_contra! h
    obtain ⟨x,hx⟩ := squarefree_root q hq h
    exact hb ⟨x,by exact_mod_cast hx⟩
  obtain ⟨m,rfl⟩ := hd
  have hm := hq.of_mul_right.ne_zero
  rw [jacobiSym.mul_right' _ hp.1.ne_zero hm,hp.2] at hj
  obtain ⟨r,hr,hrm,he⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (show J(-5 | m) = -1 by linarith)
  refine ⟨p,r,hp,⟨hr,he⟩,?_,Nat.mul_dvd_mul_left p hrm⟩
  rintro rfl
  exact hp.1.coprime_iff_not_dvd.mp (Nat.squarefree_mul_iff.mp hq).1 hrm

def Blocked (k : ℕ) : Prop := ∃ g q p r : ℕ, k=g^2*q ∧ Squarefree q ∧
    Inert p ∧ Inert r ∧ p ≠ r ∧ p*r ∣ q

lemma must_be_blocked {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    {t D k : ℕ} (ht : Test n t D k) : Blocked k := by
  obtain ⟨hp,he,hb,hk⟩ := ht
  have hj := k_symbol hh hp he
  obtain ⟨q,g,rfl,hq⟩ := Nat.sq_mul_squarefree k
  have hqj : J(-5 | q) = 1 := by
    have hg : g ≠ 0 := by intro e; simp [e] at hk
    rw [jacobiSym.mul_right' _ (pow_ne_zero _ hg) hq.ne_zero,jacobiSym.pow_right] at hj
    rcases jacobiSym.trichotomy (-5) g with h|h|h
    · simp [h] at hj
    · simpa [h] using hj
    · simpa [h] using hj
  have hnr : ¬Root q := by
    intro h
    exact (not_lt_of_ge ha) (sufficient hh hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 he hb
      ⟨g,q,mul_comm _ _,h⟩)
  obtain ⟨p,r,h⟩ := two_bad_primes hq hqj hnr
  exact ⟨g,q,p,r,rfl,hq,h⟩

theorem reduce_to_blocked
    (h : ∀ n ≥ 8388608, Hard n →
      (∀ t D k, Test n t D k → Blocked k) → 1 < a n) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply tail_iff.mpr
  intro n hn hh
  by_contra! ha
  exact (not_lt_of_ge ha) (h n hn hh (fun _ _ _ => must_be_blocked hh ha))

end A282161

namespace A282161
open OMA.S_oeis_a282161
open scoped NumberTheorySymbols

def NoSmallInert (K : ℕ) : Prop := ∀ p : ℕ, Inert p → p^2 ≤ K → ¬p ∣ K

lemma root_test {K : ℕ} (h5 : K%5=1 ∨ K%5=4) (h8 : K%8=5 ∨ K%8=6)
    (h : ¬Blocked K) : RootUpToSquare K := by
  obtain ⟨q,g,rfl,hq⟩ := Nat.sq_mul_squarefree K
  have hj := symbol_one h5 h8
  have hg : g ≠ 0 := by intro e; simp [e] at h5
  rw [jacobiSym.mul_right' _ (pow_ne_zero _ hg) hq.ne_zero,jacobiSym.pow_right] at hj
  have hqj : J(-5 | q) = 1 := by
    rcases jacobiSym.trichotomy (-5) g with e|e|e
    · simp [e] at hj
    · simpa [e] using hj
    · simpa [e] using hj
  refine ⟨g,q,mul_comm _ _,?_⟩
  by_contra he
  obtain ⟨p,r,hpr⟩ := two_bad_primes hq hqj he
  exact h ⟨g,q,p,r,rfl,hq,hpr⟩

lemma not_blocked {K : ℕ} (hpos : 0 < K) (h : NoSmallInert K) : ¬Blocked K := by
  rintro ⟨g,q,p,r,hk,hq,hp,hr,_,hd⟩
  have hd' : p*r ∣ K := hk.symm ▸ dvd_mul_of_dvd_right hd _
  have hle := Nat.le_of_dvd hpos hd'
  rcases le_total p r with hpr|hrp
  · exact h p hp (by nlinarith) ((dvd_mul_right _ _).trans hd')
  · exact h r hr (by nlinarith) ((dvd_mul_left _ _).trans hd')

lemma pos_norm {K u w : ℕ} (h8 : K%8=5 ∨ K%8=6) (h : u^2+5*w^2=K) :
    0 < w := by
  by_contra! he
  have := square8 u
  simp [show w=0 by omega] at h
  omega

lemma wide_norm {K D : ℕ} (h5 : K%5=1 ∨ K%5=4)
    (hroot : RootUpToSquare K)
    (hwide : 5*(K/5).sqrt^2+4*D^2 ≤ K) :
    ∃ u w : ℕ, u^2+5*w^2=K ∧ 2*D ≤ u := by
  obtain ⟨u,w,he⟩ := norm_of_root h5 hroot
  have hw : w ≤ (K/5).sqrt := Nat.le_sqrt'.mpr (by omega)
  exact ⟨u,w,he,by nlinarith [Nat.pow_le_pow_left hw 2]⟩

lemma even_sum_norm {x y : ℕ} (h : 2 ∣ x^2+5*y^2) : x%2=y%2 := by
  have h1 : x^2%2=x%2 := by
    rw [Nat.pow_mod]; have := Nat.mod_lt x (by decide : 0<2)
    interval_cases x%2 <;> decide
  have h2 : y^2%2=y%2 := by
    rw [Nat.pow_mod]; have := Nat.mod_lt y (by decide : 0<2)
    interval_cases y%2 <;> decide
  omega

lemma parity {a b x y : ℕ} (hab : a%2=b%2) (hxy : x%2=y%2) :
    2 ∣ a*x+5*b*y ∧ 2 ∣ ((a:ℤ)*y-b*x).natAbs := by
  have hax : (a*x)%2=(b*y)%2 := by rw [Nat.mul_mod,hab,hxy,← Nat.mul_mod]
  have hay : (a*y)%2=(b*x)%2 := by rw [Nat.mul_mod,hab,← hxy,← Nat.mul_mod]
  have h' : (a:ℤ)*y-b*x=(↑(a*y:ℕ):ℤ)-↑(b*x:ℕ) := by push_cast; rfl
  rw [h',mul_assoc]
  omega

lemma product_norm {a b e m j D : ℕ} (he : e=1 ∨ e=2) (hm : a^2+5*b^2=e*m)
    (hwide : 4*D^2*e ≤ min (a^2) (5*b^2)*j)
    (h5 : (e*j)%5=1 ∨ (e*j)%5=4) (hroot : RootUpToSquare (e*j)) :
    ∃ u w : ℕ, u^2+5*w^2=m*j ∧ 2*D ≤ u := by
  obtain ⟨x,y,hn⟩ := norm_of_root h5 hroot
  have hd : e ∣ a*x+5*b*y ∧ e ∣ ((a:ℤ)*y-b*x).natAbs := by
    rcases he with rfl|rfl
    · simp
    exact parity (even_sum_norm ⟨m,hm⟩) (even_sum_norm ⟨j,hn⟩)
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩⟩ := hd
  have hprod : (a*x+5*b*y)^2+5*((a:ℤ)*y-b*x).natAbs^2 =
      (a^2+5*b^2)*(x^2+5*y^2) := by
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    ring
  have hp : 0 < e := by omega
  refine ⟨u,w,?_,?_⟩
  · rw [hm,hn,hu,hw] at hprod
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp 2)
    linear_combination hprod
  · let l := min (a^2) (5*b^2)
    have h1 : l*x^2 ≤ a^2*x^2 := Nat.mul_le_mul_right _ (min_le_left _ _)
    have h2 : l*(5*y^2) ≤ 5*b^2*(5*y^2) := Nat.mul_le_mul_right _ (min_le_right _ _)
    have h3 : l*(x^2+5*y^2) ≤ (a*x+5*b*y)^2 := by
      nlinarith [show 0 ≤ a*x*b*y by positivity]
    rw [hn,hu] at h3
    have h4 : e^2*(2*D)^2 ≤ e^2*u^2 := by
      change 4*D^2*e ≤ l*j at hwide
      nlinarith [Nat.mul_le_mul_left e hwide]
    have h5' := Nat.le_of_mul_le_mul_left h4 (pow_pos hp 2)
    nlinarith

def FactorTest (K D : ℕ) : Prop :=
  ∃ a b e m j : ℕ, K=m*j ∧ (e=1 ∨ e=2) ∧ a^2+5*b^2=e*m ∧
    4*D^2*e ≤ min (a^2) (5*b^2)*j ∧
    ((e*j)%5=1 ∨ (e*j)%5=4) ∧ RootUpToSquare (e*j)

def Pass (n t D : ℕ) : Prop :=
  0 < t ∧ Pair t D ∧ ∃ K : ℕ, 5*t^4+D^2+K=5*n ∧ (K%8=5 ∨ K%8=6) ∧
    (((K%5=1 ∨ K%5=4) ∧ ¬Blocked K ∧ 5*(K/5).sqrt^2+4*D^2 ≤ K) ∨ FactorTest K D)

lemma pass_code {n t D : ℕ} (h : Pass n t D) :
    ∃ c ∈ codes n, (c.1,c.2.1.natAbs)=(t,D) := by
  obtain ⟨ht,hp,K,he,h8,hc⟩ := h
  have hgood : ∃ u w : ℕ, u^2+5*w^2=K ∧ 2*D ≤ u := by
    rcases hc with ⟨h5,hb,hw⟩|⟨a,b,e,m,j,rfl,he,hm,hw,h5,hr⟩
    · exact wide_norm h5 (root_test h5 h8 hb) hw
    · exact product_norm he hm hw h5 hr
  obtain ⟨u,w,hu,hb⟩ := hgood
  obtain ⟨d,hd⟩ := choose_sign ht hp (pos_norm h8 hu) hb (by rw [hu,he])
  have he' := hd.2.2.2.2.2.2
  unfold shift at he'
  have hd' : d.natAbs = D := Nat.mul_self_inj.mp (by rw [← sq, ← sq]; omega)
  exact ⟨(t,d,u,w),hd,by simp [hd']⟩

lemma pass_two {n t D t' D' : ℕ} (hh : Hard n) (h : Pass n t D) (h' : Pass n t' D')
    (hne : (t,D) ≠ (t',D')) : 1 < a n := by
  obtain ⟨v,hv,hv'⟩ := pass_code h
  obtain ⟨w,hw,hw'⟩ := pass_code h'
  rw [count_codes hh]
  exact (Set.one_lt_ncard (finite_codes hh)).mpr
    ⟨v,hv,w,hw,by rintro rfl; exact hne (hv'.symm.trans hw')⟩

theorem reduce_to_two (h : ∀ n ≥ 8388608, Hard n →
    ∃ t D t' D' : ℕ, Pass n t D ∧ Pass n t' D' ∧ (t,D) ≠ (t',D')) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply tail_iff.mpr
  intro n hn hh
  obtain ⟨_,_,_,_,hp,hp',hne⟩ := h n hn hh
  exact pass_two hh hp hp' hne
end A282161

namespace A282161
open Polynomial
open scoped NumberTheorySymbols

def Few (f : ℕ → ℂ) (B : ℕ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (c z : ι → ℂ),
    s.card ≤ B ∧ ∀ i : ℕ, f i = ∑ j ∈ s, c j * z j ^ i

lemma exp_vanish {ι : Type} (s : Finset ι) (c z : ι → ℂ)
    (h : ∀ i < s.card, ∑ j ∈ s, c j * z j ^ i = 0) :
    ∀ i : ℕ, ∑ j ∈ s, c j * z j ^ i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    let f (i : ℕ) := ∑ j ∈ insert a s, c j * z j ^ i
    let d (j : ι) := c j * (z j - z a)
    have hf (i : ℕ) : f (i+1) - z a*f i = ∑ j ∈ s, d j * z j ^ i := by
      unfold f d
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha]
      have he : c a*z a^(i+1) - z a*(c a*z a^i) = 0 := by ring
      rw [he,zero_add]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hd : ∀ i < s.card, ∑ j ∈ s, d j * z j ^ i = 0 := by
      intro i hi
      rw [← hf]
      unfold f
      rw [Finset.card_insert_of_notMem ha] at h
      rw [h _ (by omega),h _ (by omega),mul_zero,sub_zero]
    have h0 := ih d hd
    intro i
    change f i = 0
    induction i with
    | zero => exact h _ (by simp [ha])
    | succ i hi =>
      have hh := hf i
      rw [hi,mul_zero,sub_zero,h0] at hh
      exact hh

lemma Few.nonzero {f : ℕ → ℂ} {B : ℕ} (h : Few f B) (h' : ∃ i, f i ≠ 0) :
    ∃ i < B, f i ≠ 0 := by
  obtain ⟨ι,s,c,z,hc,he⟩ := h
  obtain ⟨i,hi⟩ := h'
  by_contra! hz
  exact hi ((he i).trans (exp_vanish s c z (fun j hj =>
    (he j).symm.trans (hz j (by omega))) i))

lemma Few.mul {f g : ℕ → ℂ} {a b : ℕ} (hf : Few f a) (hg : Few g b) :
    Few (fun i => f i * g i) (a*b) := by
  obtain ⟨ι,s,c,z,hs,hf⟩ := hf
  obtain ⟨κ,t,d,w,ht,hg⟩ := hg
  refine ⟨ι × κ, s ×ˢ t,fun p => c p.1*d p.2,fun p => z p.1*w p.2,
    by rw [Finset.card_product]; exact Nat.mul_le_mul hs ht,?_⟩
  intro i
  dsimp only
  rw [hf,hg,Finset.sum_mul_sum,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  dsimp
  rw [mul_pow]
  ring

lemma few_eval (P : ℂ[X]) (h : P.natDegree ≤ 4) (z : ℂ) :
    Few (fun i => P.eval (z^(1+90*i))) 5 := by
  refine ⟨ℕ,Finset.range 5,fun j => P.coeff j*z^j,fun j => z^(90*j),by simp,?_⟩
  intro i
  dsimp only
  rw [eval_eq_sum_range' (show P.natDegree < 5 by omega)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  ring_nf

lemma roots_indicator {p : ℕ} (hp : p.Prime) (a : ZMod p) :
    ∃ f : ℕ → ℂ, Few f 5 ∧ ∀ i : ℕ, f i ≠ 0 ↔ ((↑(1+90*i:ℕ) : ZMod p)^4 ≠ a) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let S := nthRootsFinset 4 a
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑p)
  have hz : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  let P := ∏ x ∈ S, (X-C (z^x.val))
  have hdeg : P.natDegree ≤ 4 := by
    refine (natDegree_prod_le _ _).trans ?_
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact (@Multiset.toFinset_card_le _ (Classical.decEq _) _).trans (card_nthRoots 4 a)
  refine ⟨_,few_eval P hdeg z,?_⟩
  intro i
  have hinj (m : ℕ) (x : ZMod p) : z^m = z^x.val ↔ (m : ZMod p)=x := by
    have e : z^(m%p)=z^m := by
      conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hz.pow_eq_one,one_pow,mul_one]
    rw [← e]
    constructor
    · intro he
      exact ZMod.val_injective p (by rw [ZMod.val_natCast]; exact hz.pow_inj (Nat.mod_lt _ hp.pos) x.val_lt he)
    · intro he
      rw [← he,ZMod.val_natCast]
  dsimp only [P]
  simp only [eval_prod,eval_sub,eval_X,eval_C,Finset.prod_ne_zero_iff,sub_ne_zero,ne_eq,
    hinj]
  constructor
  · intro h he
    exact h _ ((mem_nthRootsFinset (by decide : 0 < 4) a).mpr he) rfl
  · intro h x hx he
    exact h (by rw [he]; exact (mem_nthRootsFinset (by decide : 0 < 4) a).mp hx)

lemma few_indicator (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (m n : ℕ) (hm : Root m) :
    ∃ f : ℕ → ℂ, Few f (5^s.card) ∧
      ∀ i : ℕ, f i ≠ 0 ↔ ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p]) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,⟨ℕ,{0},fun _ => 1,fun _ => 1,by simp,by simp⟩,by simp⟩
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    let : Fact p.Prime := ⟨hp.1⟩
    obtain ⟨f,hf,he⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    obtain ⟨g,hg,hg'⟩ := roots_indicator hp.1 ((↑(5*n:ℕ) : ZMod p)/m)
    rw [Finset.card_insert_of_notMem hps,pow_succ']
    refine ⟨_,hg.mul hf,?_⟩
    intro i
    have hm' : (m : ZMod p) ≠ 0 := fun e =>
      no_inert_root hm hp ((ZMod.natCast_eq_zero_iff _ _).mp e)
    rw [mul_ne_zero_iff,hg',he,Finset.forall_mem_insert]
    apply and_congr_left
    intro _
    rw [ne_eq,eq_div_iff hm',mul_comm,← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl

lemma finite_sieve (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (m n : ℕ) (hm : Root m) :
    ∃ i < 5^s.card, ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p]) := by
  obtain ⟨f,hf,he⟩ := few_indicator s hs m n hm
  suffices h : ∃ i, f i ≠ 0 by
    obtain ⟨i,hi,hfi⟩ := hf.nonzero h
    exact ⟨i,hi,(he i).mp hfi⟩
  have hmpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hs p hp).1.pos
  obtain ⟨c,hc,hpc⟩ := multiplier _ n hmpos
  obtain ⟨i,hi⟩ : ∃ i, c=1+90*i := ⟨c/90,by unfold Nat.ModEq at hc; omega⟩
  refine ⟨i,(he i).mpr ?_⟩
  intro p hp hcon
  have h := hs p hp
  have h5 : ¬p ∣ 5 := fun e => (by have := inert_large h; omega : ¬p ≤ 5)
    (Nat.le_of_dvd (by decide) e)
  rw [← hi] at hcon
  have heq := hcon.dvd_iff (dvd_refl p)
  have hcp := hpc p h (Finset.dvd_prod_of_mem (fun x => x) hp)
  rw [h.1.dvd_mul,or_iff_right (no_inert_root hm h),h.1.dvd_mul,or_iff_right h5] at heq
  by_cases hd : p ∣ n
  · exact hcp.mp (h.1.dvd_of_dvd_pow (heq.mpr hd)) hd
  exact hd (heq.mp (dvd_pow (hcp.mpr hd) (by decide)))

end A282161

namespace A282161
open OMA.S_oeis_a282161

lemma bounded_shifts (r : ℕ) :
    ∃ t D : ℕ, Admissible t D ∧ Root (5*t^4+D^2) ∧
    (5*t^4+D^2) % 9 = (5*r) % 9 ∧ 5*t^4 + 28*D^2 < 5*8388608 := by
  rw [Nat.mul_mod 5 r]
  have h : r%9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases r%9
  · exact ⟨1,7,⟨⟨0,by decide⟩,⟨3,by decide⟩,by decide,
      ⟨2,72,by decide⟩⟩,⟨7,by decide⟩,by decide⟩
  · exact ⟨35,1071,⟨⟨17,by decide⟩,⟨535,by decide⟩,by decide,
      ⟨10290,21000,by decide⟩⟩,⟨714207,by decide⟩,by decide⟩
  · exact ⟨15,629,⟨⟨7,by decide⟩,⟨314,by decide⟩,by decide,
      ⟨1000,7290,by decide⟩⟩,⟨521899,by decide⟩,by decide⟩
  · exact ⟨1,1,⟨⟨0,by decide⟩,⟨0,by decide⟩,by decide,
      ⟨8,18,by decide⟩⟩,⟨1,by decide⟩,by decide⟩
  · exact ⟨5,63,⟨⟨2,by decide⟩,⟨31,by decide⟩,by decide,
      ⟨120,750,by decide⟩⟩,⟨6529,by decide⟩,by decide⟩
  · exact ⟨21,103,⟨⟨10,by decide⟩,⟨51,by decide⟩,by decide,
      ⟨4802,5832,by decide⟩⟩,⟨305381,by decide⟩,by decide⟩
  · exact ⟨5,91,⟨⟨2,by decide⟩,⟨45,by decide⟩,by decide,
      ⟨90,1000,by decide⟩⟩,⟨6391,by decide⟩,by decide⟩
  · exact ⟨7,189,⟨⟨3,by decide⟩,⟨94,by decide⟩,by decide,
      ⟨168,2058,by decide⟩⟩,⟨20597,by decide⟩,by decide⟩
  · exact ⟨3,583,⟨⟨1,by decide⟩,⟨291,by decide⟩,by decide,
      ⟨2,5832,by decide⟩⟩,⟨189117,by decide⟩,by decide⟩

def threshold (h : ℕ) := 8388608 * (90*5^h-89)^4

theorem test_avoid {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (hn : threshold s.card ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k := by
  obtain ⟨t,D,ht,hm,h9,hb⟩ := bounded_shifts n
  obtain ⟨i,hi,hp⟩ := finite_sieve s hs _ n hm
  let c := 1+90*i
  have hc : c ≡ 1 [MOD 90] := by unfold c Nat.ModEq; omega
  have hpc : 0 < c := by unfold c; omega
  have hl : 8388608*c^4 ≤ n := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 4)) hn
    unfold c
    omega
  let m := 5*t^4+D^2
  have he : 5*(t*c)^4+(D*c^2)^2=m*c^4 := by unfold m; ring
  have hbd : m*c^4+27*(D*c^2)^2 < 5*n := by
    rw [show m*c^4+27*(D*c^2)^2=(5*t^4+28*D^2)*c^4 by unfold m; ring]
    have he' := Nat.mul_lt_mul_of_pos_right hb (pow_pos hpc 4)
    linarith
  have hmod : m*c^4 ≡ 5*n [MOD 9] := by
    have h := ((hc.of_dvd (by decide : 9 ∣ 90)).pow 4).mul_left m
    rw [one_pow,mul_one] at h
    exact h.trans h9
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : m*c^4 ≤ 5*n)).mp hmod
  have heq : m*c^4+9*k=5*n := by omega
  refine ⟨t*c,D*c^2,k,⟨pair_scale ht hc,by rw [he,heq],by omega,by omega⟩,?_⟩
  intro p hps hd
  apply hp p hps
  change m*c^4 ≡ 5*n [MOD p]
  rw [← heq]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 9)).symm.add_left (m*c^4)

theorem new_pair {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (hn : threshold s.card ≤ n) :
    ∃ p r : ℕ, Inert p ∧ Inert r ∧ p ≠ r ∧ p ∉ s ∧ r ∉ s ∧
      ∃ t D k, Test n t D k ∧ p*r ∣ k := by
  obtain ⟨t,D,k,ht,he⟩ := test_avoid s hs hn
  obtain ⟨g,q,p,r,hk,_,hp,hr,hne,hd⟩ := must_be_blocked hh ha ht
  have hpr : p*r ∣ k := by rw [hk]; exact dvd_mul_of_dvd_right hd _
  exact ⟨p,r,hp,hr,hne,fun e => he p e ((dvd_mul_right _ _).trans hpr),
    fun e => he r e ((dvd_mul_left _ _).trans hpr),t,D,k,ht,hpr⟩

def Obstructing (n p : ℕ) : Prop :=
  Inert p ∧ ∃ t D k r, Test n t D k ∧ Inert r ∧ r ≠ p ∧ p*r ∣ k

lemma threshold_mono : Monotone threshold := by
  intro i j h
  unfold threshold
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) _) _)

theorem many_obstructions {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (j : ℕ) (hn : threshold (2*j) ≤ n) :
    ∃ S : Finset ℕ, S.card=2*j+2 ∧ ∀ p ∈ S, Obstructing n p := by
  classical
  have extend (j : ℕ) (hn : threshold (2*j) ≤ n) (S : Finset ℕ) (hS : S.card=2*j) (h : ∀ p ∈ S, Obstructing n p) :
      ∃ T : Finset ℕ, T.card=2*j+2 ∧ ∀ p ∈ T, Obstructing n p := by
    obtain ⟨p,r,hp,hr,hpr,hpS,hrS,t,D,k,ht,hd⟩ :=
      new_pair hh ha S (fun q hq => (h q hq).1) (by rwa [hS])
    refine ⟨insert p (insert r S),?_,?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hpr,hpS]),
          Finset.card_insert_of_notMem hrS,hS]
    intro q hq
    simp only [Finset.mem_insert] at hq
    rcases hq with rfl|rfl|hq
    · exact ⟨hp,t,D,k,r,ht,hr,hpr.symm,hd⟩
    · exact ⟨hr,t,D,k,p,ht,hp,hpr,by rwa [mul_comm]⟩
    · exact h q hq
  suffices aux : ∀ l : ℕ, threshold (2*l) ≤ n →
      ∃ S : Finset ℕ, S.card=2*l+2 ∧ ∀ p ∈ S, Obstructing n p from aux j hn
  intro l
  induction l with
  | zero => exact fun hl => extend 0 hl ∅ (by simp) (by simp)
  | succ l ih =>
    intro hl
    obtain ⟨S,hS,h⟩ := ih ((threshold_mono (by omega : 2*l ≤ 2*(l+1))).trans hl)
    exact extend _ hl S (by omega) h

end A282161

namespace A282161
open OMA.S_oeis_a282161

lemma round_down (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop) (ha : P a)
    (N : ℕ) (hb : ∀ x : ℕ, P x → x ≤ N) :
    ∃ x : ℕ, x ≡ a [MOD d] ∧ P x ∧ ¬P (x+d) := by
  classical
  let Q := fun j => ¬P (a+j*d)
  have h : ∃ j, Q j := by
    refine ⟨N+1,fun e => ?_⟩
    have := hb _ e
    nlinarith
  let j := Nat.find h
  have h1 : ¬P (a+j*d) := Nat.find_spec h
  have h2 : 0 < j := by by_contra! e; simp [show j=0 by omega,ha] at h1
  have h3 : P (a+(j-1)*d) := not_not.mp (Nat.find_min h (by omega : j-1 < Nat.find h))
  refine ⟨a+(j-1)*d,by simp,h3,?_⟩
  rw [add_assoc,← Nat.succ_mul,show (j-1).succ=j by omega]
  exact h1

lemma round_up (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop)
    (N : ℕ) (hb : ∀ x : ℕ, N ≤ x → P x) :
    ∃ x : ℕ, x ≡ a [MOD d] ∧ P x ∧ (x=a ∨ ∃ y, x=y+d ∧ ¬P y) := by
  classical
  let Q := fun j => P (a+j*d)
  have h : ∃ j, Q j := ⟨N,hb _ (by nlinarith)⟩
  refine ⟨a+Nat.find h*d,by simp,Nat.find_spec h,?_⟩
  cases e : Nat.find h with
  | zero => left; simp
  | succ j =>
    right
    exact ⟨a+j*d,by ring,Nat.find_min h (by omega : j < Nat.find h)⟩

lemma residues (N : ℕ) (hn : Hard N) :
    ∃ a b : ℕ, a ≤ 4 ∧ b ≤ 7 ∧ (6+9*a^2+45*b^2) % 160 = (5*N) % 160 := by
  have h : N%32=7 ∨ N%32=15 ∨ N%32=23 ∨ N%32=28 ∨ N%32=31 := by
    unfold Hard at hn
    omega
  rcases h with h|h|h|h|h
  · exact ⟨1,2,by decide,by decide,by omega⟩
  · exact ⟨4,3,by decide,by decide,by omega⟩
  · exact ⟨4,7,by decide,by decide,by omega⟩
  · exact ⟨1,7,by decide,by decide,by omega⟩
  · exact ⟨4,5,by decide,by decide,by omega⟩

lemma residue_step {N a b r s t : ℕ} (he : (6+9*a^2+45*b^2) % 160 = (5*N) % 160)
    (hr : r ≡ a [MOD 80]) (hs : s ≡ b [MOD 16]) (ht : t ≡ 1 [MOD 40]) :
    (6*t^4+9*r^2+45*s^2) % 160 = (5*N) % 160 := by
  obtain ⟨i,hi⟩ : ∃ i : ℤ, (r:ℤ) = a+80*i := by
    unfold Nat.ModEq at hr; exact ⟨(r:ℤ)/80-(a:ℤ)/80,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j : ℤ, (s:ℤ) = b+16*j := by
    unfold Nat.ModEq at hs; exact ⟨(s:ℤ)/16-(b:ℤ)/16,by omega⟩
  have ht' : t^4 % 160 = 1 := by
    unfold Nat.ModEq at ht
    have h0 := Nat.mod_lt t (by decide : 0 < 160)
    rw [Nat.pow_mod]
    rcases (by omega : t%160=1 ∨ t%160=41 ∨ t%160=81 ∨ t%160=121) with h|h|h|h <;> rw [h]
  have hr' : r^2 % 160 = a^2%160 := by
    have e : ((r:ℤ)^2 - a^2) = 160*(a*i+40*i^2) := by rw [hi]; ring
    have e' : (↑(r^2:ℕ):ℤ) - ↑(a^2:ℕ) = 160*(a*i+40*i^2) := by push_cast; exact e
    omega
  have hs' : s^2 % 32 = b^2%32 := by
    have e : (↑(s^2:ℕ):ℤ) - ↑(b^2:ℕ) = 32*(b*j+8*j^2) := by push_cast; rw [hj]; ring
    omega
  omega

lemma pair_of_one {n t r s : ℕ} (hn : Hard n) (ht : t ≡ 1 [MOD 40])
    (he : 6*t^4+9*r^2+45*s^2=5*n) (hb : 3*t^4 ≤ r^2) :
    1 < a n := by
  have hp : Pair t (t^2) := by
    have ht' : 0 < t := by unfold Nat.ModEq at ht; omega
    refine ⟨8*(t:ℤ)^2,18*(t:ℤ)^2,by positivity,by positivity,by ring,?_⟩
    ring
  have e : 5*t^4+(t^2)^2+9*(r^2+5*s^2)=5*n := by linarith
  have ht2 : t^2%5=1 := by
    rw [Nat.pow_mod,show t%5=1 by unfold Nat.ModEq at ht; omega]
  have ho : Odd t := Nat.odd_iff.mpr (by unfold Nat.ModEq at ht; omega)
  have h4 := (odd_pow ho).2
  have h5 : t^4%5=1 := by rw [show t^4=(t^2)^2 by ring,Nat.pow_mod,ht2]
  apply two_of_norm hn (by unfold Nat.ModEq at ht; omega) hp e
  · rw [show (t^2)^2=t^4 by ring];omega
  · clear * - he h5; omega
  · clear * - he h4 hn
    unfold Hard at hn
    omega
  · exact ⟨r,s,rfl⟩

lemma first_round {N a : ℕ} (hn : 8388608 ≤ N) (ha : a ≤ 4) :
    ∃ r : ℕ, r ≡ a [MOD 80] ∧ 2000 ≤ r ∧ 9*r^2+6 ≤ 5*N ∧
    5*N < 9*(r+80)^2+6 := by
  obtain ⟨r,hr,he,hh⟩ := round_down a 80 (by decide) (fun x => 9*x^2+6 ≤ 5*N)
    (by nlinarith) N (by intro x h; nlinarith)
  refine ⟨r,hr,?_,he,by omega⟩
  by_contra! h
  nlinarith [Nat.pow_le_pow_left (by omega : r+80 ≤ 2080) 2]

lemma second_round {N r : ℕ} (hr : 2000 ≤ r) (he : 9*r^2+6 ≤ 5*N)
    (hh : 5*N < 9*(r+80)^2+6) :
    ∃ t : ℕ, t ≡ 1 [MOD 40] ∧ 3*t^4 ≤ r^2 ∧ t^4 ≤ 250*r ∧
    6*t^4+9*r^2 ≤ 5*N ∧ 5*N < 6*t^4+9*r^2+960*(t+40)^3 := by
  obtain ⟨t,ht,h,h'⟩ := round_down 1 40 (by decide) (fun x => 6*x^4+9*r^2 ≤ 5*N)
    (by norm_num; omega) N (by
      intro x h
      have : x ≤ x^4 := Nat.le_self_pow (by decide) _
      omega)
  have h0 : t^4 ≤ 250*r := by linarith
  refine ⟨t,ht,by nlinarith,h0,h,?_⟩
  linarith [Nat.zero_le t,Nat.zero_le (t^2)]

lemma round_bound {B N r t : ℕ} (hB : 4 ≤ B) (hN : N ≤ B^16)
    (he : 9*r^2+6 ≤ 5*N) (ht : t^4 ≤ 250*r) :
    960*(t+40)^3 ≤ 491520*(B^3)^2 := by
  have hr : r ≤ B^8 := by
    by_contra! h
    have h' : (B^8)^2 < r^2 := by gcongr
    rw [show (B^8)^2=B^16 by ring] at h'
    omega
  have ht' : t ≤ 5*B^2 := by
    by_contra! h
    have h' : (5*B^2)^4 < t^4 := by gcongr
    rw [show (5*B^2)^4=625*B^8 by ring] at h'
    omega
  have h : t+40 ≤ 8*B^2 := by nlinarith
  exact le_trans (Nat.mul_le_mul_left 960 (Nat.pow_le_pow_left h 3)) (by apply le_of_eq; ring)

lemma last_round {N b L U : ℕ} (hb : b ≤ 7) (hU : 64 ≤ U)
    (h : L ≤ 5*N) (h' : 5*N < L+491520*U^2) :
    ∃ s : ℕ, s ≡ b [MOD 16] ∧ 5*N ≤ L+45*s^2 ∧ L+45*s^2 ≤ 5*N+155000*U := by
  obtain ⟨s,hs,he,hl⟩ := round_up b 16 (by decide) (fun x => 5*N ≤ L+45*x^2)
    N (by intro x hx; nlinarith)
  refine ⟨s,hs,he,?_⟩
  rcases hl with rfl|⟨y,rfl,hy⟩
  · nlinarith
  have hyl : y ≤ 105*U := by
    by_contra! he
    nlinarith
  linarith

theorem nearby {N B : ℕ} (hN : 8388608 ≤ N) (hh : Hard N)
    (hb : 4 ≤ B) (hu : N ≤ B^16) :
    ∃ m : ℕ, N ≤ m ∧ m ≤ N+31000*B^3 ∧ m ≡ N [MOD 32] ∧ 1 < a m := by
  obtain ⟨r₀,s₀,ha,hb',hm⟩ := residues _ hh
  obtain ⟨r,hr,hl,he,hg⟩ := first_round hN ha
  obtain ⟨t,ht,hk,hc,h,h'⟩ := second_round hl he hg
  have hu' := round_bound hb hu he hc
  have hu3 : 64 ≤ B^3 := by exact Nat.pow_le_pow_left hb 3
  obtain ⟨s,hs,hs₁,hs₂⟩ := last_round hb' hu3 h (lt_of_lt_of_le h' (Nat.add_le_add_left hu' _))
  have e := residue_step hm hr hs ht
  have heq : 5 ∣ 6*t^4+9*r^2+45*s^2 := by clear * - e; omega
  obtain ⟨m,hme⟩ := heq
  rw [hme] at e hs₁ hs₂
  have hc' : m%32 = N%32 := Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) (show 5*m ≡ 5*N [MOD 5*32] from e)
  have hh' : Hard m := by clear * - hc' hh; unfold Hard at *; omega
  exact ⟨m,by linarith only [hs₁],by linarith only [hs₂],hc',pair_of_one hh' ht hme hk⟩
end A282161

namespace A282161.Box
open Finset

def pack (L a b : ℕ) (U : ℤ) := a+(b+1)*((U+L).toNat/b)

lemma pack_bound {L a b : ℕ} {U : ℤ} (ha : a ≤ b) (hb : b ≤ L)
    (hu : U ≤ L) : pack L a b U ≤ 5*L := by
  have h := Nat.mul_div_le (U+L).toNat b
  have h' := Nat.div_le_self (U+L).toNat b
  unfold pack
  rw [add_mul,one_mul]
  omega

lemma unpack {L a a' b : ℕ} {U V U' V' : ℤ} (ha : a ≤ b) (ha' : a' ≤ b)
    (hb : 0 < b) (hc : Nat.Coprime a b) (hu : -(L:ℤ) ≤ U) (hu' : -(L:ℤ) ≤ U')
    (he : (a:ℤ)*U+b*V=a'*U'+b*V') (hp : pack L a b U=pack L a' b U') :
    a=a' ∧ U=U' ∧ V=V' := by
  unfold pack at hp
  have haa := congrArg (· % (b+1)) hp
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : a<b+1),
    Nat.mod_eq_of_lt (by omega : a'<b+1)] at haa
  subst a'
  have hq := Nat.eq_of_mul_eq_mul_left (by omega : 0<b+1) (Nat.add_left_cancel hp)
  have hd : (b:ℤ) ∣ (a:ℤ)*(U'-U) := ⟨V-V', by linarith⟩
  have h := (Nat.isCoprime_iff_coprime.mpr hc.symm).dvd_of_dvd_mul_left hd
  have hm : (U+L).toNat ≡ (U'+L).toNat [MOD b] := by
    rw [Nat.modEq_iff_dvd,show (↑(U'+L).toNat:ℤ) - ↑(U+L).toNat=U'-U by omega]
    exact h
  unfold Nat.ModEq at hm
  have ex := Nat.div_add_mod (U+L).toNat b
  rw [hq,hm,Nat.div_add_mod] at ex
  have huu : U=U' := by omega
  rw [huu] at he
  exact ⟨rfl,huu,mul_left_cancel₀ (by omega : (b:ℤ) ≠ 0) (add_left_cancel he)⟩

lemma primitive {g A B : ℕ} (hg : 0 < g) (he : A.gcd B = g) (hab : A ≤ B) :
    g*(A/g)=A ∧ g*(B/g)=B ∧ 0<B/g ∧ Nat.Coprime (A/g) (B/g) := by
  subst g
  have h : 0 < B := by by_contra! hn; simp [show B=0 by omega,show A=0 by omega] at hg
  exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
    Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right _ _)) hg,Nat.coprime_div_gcd_div_gcd hg⟩

lemma equal_direction {L g A B A' B' : ℕ} {U V U' V' : ℤ}
    (hg : 0 < g) (he : A.gcd B = g) (he' : A'.gcd B' = g)
    (hab : A ≤ B) (hab' : A' ≤ B') (hu : -(L:ℤ) ≤ U) (hu' : -(L:ℤ) ≤ U')
    (heq : (A:ℤ)*U+B*V=A'*U'+B'*V')
    (hc : (B/g,pack L (A/g) (B/g) U)=(B'/g,pack L (A'/g) (B'/g) U')) :
    A=A' ∧ B=B' ∧ U=U' ∧ V=V' := by
  obtain ⟨ha,hb,hb₀,hco⟩ := primitive hg he hab
  obtain ⟨ha',hb',-,-⟩ := primitive hg he' hab'
  obtain ⟨h,hp⟩ := Prod.mk.inj hc
  have hBB : B=B' := by rw [← hb,← hb',h]
  subst B'
  have heq' : (↑(A/g):ℤ)*U+↑(B/g)*V=↑(A'/g)*U'+↑(B/g)*V' := by
    apply mul_left_cancel₀ (by omega : (g:ℤ) ≠ 0)
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
      ← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,ha,hb,ha']
    exact heq
  obtain ⟨hA,hUV⟩ := unpack (Nat.div_le_div_right hab) (Nat.div_le_div_right hab')
    hb₀ hco hu hu' heq' hp
  exact ⟨by rw [← ha,← ha',hA],rfl,hUV⟩

lemma one_side {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g)
    (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
    (he : ∀ i ∈ S, (A i).gcd (B i)=g ∧ A i ≤ B i ∧ B i ≤ L ∧
      -(L:ℤ) ≤ U i ∧ U i ≤ L ∧ (A i:ℤ)*U i+B i*V i=c)
    (hi : ∀ i ∈ S, ∀ j ∈ S, A i=A j → B i=B j → U i=U j → V i=V j → i=j) :
    S.card ≤ L/g*(5*L+1) := by
  let f := fun i => (B i/g,pack L (A i/g) (B i/g) (U i))
  suffices S.card ≤ ((Icc 1 (L/g)) ×ˢ range (5*L+1)).card by
    simpa [Nat.card_Icc] using this
  apply card_le_card_of_injOn f
  · intro i h
    obtain ⟨h₁,h₂,h₃,-,h₅,-⟩ := he i h
    have hp := (primitive hg h₁ h₂).2.2.1
    have hl : B i/g ≤ L/g := Nat.div_le_div_right h₃
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp,hl⟩,mem_range.mpr
      (Nat.lt_succ_of_le (pack_bound (Nat.div_le_div_right h₂) (hl.trans (Nat.div_le_self _ _)) h₅))⟩
  · intro i h j h' e
    obtain ⟨h₁,h₂,-,h₄,-,h₆⟩ := he i h
    obtain ⟨h₁',h₂',-,h₄',-,h₆'⟩ := he j h'
    obtain ⟨hA,hB,hU,hV⟩ := equal_direction hg h₁ h₁' h₂ h₂' h₄ h₄' (h₆.trans h₆'.symm) e
    exact hi i h j h' hA hB hU hV

lemma both_sides {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g)
    (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
    (he : ∀ i ∈ S, (A i).gcd (B i)=g ∧ A i ≤ L ∧ B i ≤ L ∧
      -(L:ℤ) ≤ U i ∧ U i ≤ L ∧ -(L:ℤ) ≤ V i ∧ V i ≤ L ∧ (A i:ℤ)*U i+B i*V i=c)
    (hi : ∀ i ∈ S, ∀ j ∈ S, A i=A j → B i=B j → U i=U j → V i=V j → i=j) :
    S.card ≤ 2*(L/g*(5*L+1)) := by
  rw [← card_filter_add_card_filter_not (s:=S) (fun i => A i ≤ B i),two_mul]
  apply Nat.add_le_add
  · apply one_side _ hg A B U V c
    · intro i h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      obtain ⟨h₁,-,h₃,h₄,h₅,-,-,h₈⟩ := he i h
      exact ⟨h₁,h',h₃,h₄,h₅,h₈⟩
    exact fun i h j h' => hi i (mem_filter.mp h).1 j (mem_filter.mp h').1
  · apply one_side _ hg B A V U c
    · intro i h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      obtain ⟨h₁,h₂,-,-,-,h₆,h₇,h₈⟩ := he i h
      exact ⟨(Nat.gcd_comm _ _).trans h₁,by omega,h₂,h₆,h₇,(add_comm _ _).trans h₈⟩
    exact fun i h j h' b a v u => hi i (mem_filter.mp h).1 j (mem_filter.mp h').1 a b u v
end A282161.Box

namespace A282161.Box
open Finset

def roots (g t : ℕ) (x : ℕ) := (g:ℤ) ∣ 6*((t:ℤ)^4-(x:ℤ)^4)

def p3 (x y z : ℤ) := 6*(x-y)*(x-z)*(y-z)
def p4 (x y z w : ℤ) := p3 x y z*(x-w)*(y-w)*(z-w)
def p5 (x y z w v : ℤ) := p4 x y z w*(x-v)*(y-v)*(z-v)*(w-v)
def f3 (x y z : ℤ) := x^2+y^2+z^2+x*y+x*z+y*z

lemma dvd_three {g t x y z : ℕ} (hx : roots g t x) (hy : roots g t y) (hz : roots g t z) :
    (g:ℤ) ∣ p3 x y z * f3 x y z := by
  unfold roots at *
  convert dvd_sub (dvd_mul_of_dvd_left (dvd_sub hy hx) ((y:ℤ)-z))
    (dvd_mul_of_dvd_left (dvd_sub hz hy) ((x:ℤ)-y)) using 1
  · rfl
  unfold p3 f3
  ring

lemma dvd_four {g t x y z w : ℕ} (hx : roots g t x) (hy : roots g t y)
    (hz : roots g t z) (hw : roots g t w) :
    (g:ℤ) ∣ p4 x y z w * ((x:ℤ)+y+z+w) := by
  have h : ∀ x y z w : ℤ, p4 x y z w * (x+y+z+w) =
      p3 x y z * f3 x y z * ((z-w)*(y-w)) - p3 y z w * f3 y z w * ((x-y)*(x-z)) := by
    intro x y z w
    rw [show p3 x y z * f3 x y z * ((z-w)*(y-w)) - p3 y z w * f3 y z w * ((x-y)*(x-z)) =
      p3 x y z*(y-w)*(z-w)*(f3 x y z-f3 y z w) by unfold p3; ring,
      show f3 x y z-f3 y z w=(x-w)*(x+y+z+w) by unfold f3; ring]
    unfold p4
    ring
  rw [h]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_three hx hy hz) _)
    (dvd_mul_of_dvd_left (dvd_three hy hz hw) _)

lemma dvd_five {g t x y z w v : ℕ} (hx : roots g t x) (hy : roots g t y)
    (hz : roots g t z) (hw : roots g t w) (hv : roots g t v) :
    (g:ℤ) ∣ p5 x y z w v := by
  have h : ∀ x y z w v : ℤ, p5 x y z w v =
      p4 x y z w * (x+y+z+w) * ((y-v)*(z-v)*(w-v)) -
      p4 y z w v * (y+z+w+v) * ((x-y)*(x-z)*(x-w)) := by
    intro x y z w v
    have h₁ : p4 y z w v * ((x-y)*(x-z)*(x-w)) = p4 x y z w * ((y-v)*(z-v)*(w-v)) := by
      unfold p4 p3
      ac_rfl
    rw [mul_right_comm (p4 y z w v),h₁]
    unfold p5
    ring
  rw [h]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_four hx hy hz hw) _)
    (dvd_mul_of_dvd_left (dvd_four hy hz hw hv) _)

lemma block_gap {d x y : ℕ} (hd : 0<d) (he : x/d=y/d) (hn : x≠y) :
    0<((x:ℤ)-y).natAbs ∧ ((x:ℤ)-y).natAbs<d := by
  have hx := Nat.div_add_mod x d
  rw [he] at hx
  have hy := Nat.div_add_mod y d
  have := Nat.mod_lt x hd
  have := Nat.mod_lt y hd
  omega

lemma pick {S : Finset ℕ} {n : ℕ} (h : n < S.card) :
    ∃ x ∈ S, n ≤ (S.erase x).card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  exact ⟨x,hx,by rw [card_erase_of_mem hx];omega⟩

lemma block_count {g t d q : ℕ} (hd : 0<d) (hg : 6*d^10 ≤ g)
    (S : Finset ℕ) (hS : ∀ x ∈ S, roots g t x ∧ x/d=q) : S.card ≤ 4 := by
  by_contra! h
  obtain ⟨x,hx,h⟩ := pick h
  obtain ⟨y,hy,h⟩ := pick (show 3 < (S.erase x).card by omega)
  obtain ⟨z,hz,h⟩ := pick (show 2 < ((S.erase x).erase y).card by omega)
  obtain ⟨w,hw,h⟩ := pick (show 1 < (((S.erase x).erase y).erase z).card by omega)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp h
  simp only [mem_erase] at hy hz hw hv
  obtain ⟨yx,hy⟩ := hy
  obtain ⟨zy,zx,hz⟩ := hz
  obtain ⟨wz,wy,wx,hw⟩ := hw
  obtain ⟨vw,vz,vy,vx,hv⟩ := hv
  obtain ⟨rx,qx⟩ := hS _ hx
  obtain ⟨ry,qy⟩ := hS _ hy
  obtain ⟨rz,qz⟩ := hS _ hz
  obtain ⟨rw',qw⟩ := hS _ hw
  obtain ⟨rv,qv⟩ := hS _ hv
  have dvd := dvd_five rv rw' rz ry rx
  have step {A B : ℕ} (h : 0<A ∧ A<B) {u v : ℕ} (e : u/d=v/d) (hne : u≠v) :
      0<A*((u:ℤ)-v).natAbs ∧ A*((u:ℤ)-v).natAbs<B*d := by
    obtain ⟨hb,hb'⟩ := block_gap hd e hne
    exact ⟨Nat.mul_pos h.1 hb,Nat.mul_lt_mul_of_lt_of_lt h.2 hb'⟩
  have h₁ := block_gap hd (qv.trans qw.symm) vw
  have h₂ := step h₁ (qv.trans qz.symm) vz
  have h₃ := step h₂ (qw.trans qz.symm) wz
  have h₄ := step h₃ (qv.trans qy.symm) vy
  have h₅ := step h₄ (qw.trans qy.symm) wy
  have h₆ := step h₅ (qz.trans qy.symm) zy
  have h₇ := step h₆ (qv.trans qx.symm) vx
  have h₈ := step h₇ (qw.trans qx.symm) wx
  have h₉ := step h₈ (qz.trans qx.symm) zx
  have h₁₀ := step h₉ (qy.trans qx.symm) yx
  have hfinal : 0<(p5 v w z y x).natAbs ∧ (p5 v w z y x).natAbs < 6*d^10 := by
    simp only [p5,p4,p3,Int.natAbs_mul,mul_assoc,pow_succ,pow_zero,one_mul] at *
    exact ⟨Nat.mul_pos (by decide : 0<6) h₁₀.1,Nat.mul_lt_mul_of_pos_left h₁₀.2 (by decide)⟩
  have hdiv : g ∣ (p5 v w z y x).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr dvd
  exact (Nat.le_of_dvd hfinal.1 hdiv).not_gt (hfinal.2.trans_le hg)

lemma roots_count {g t d R : ℕ} (hd : 0<d) (hdR : d ≤ R) (hg : 6*d^10 ≤ g ∨ d=1)
    (S : Finset ℕ) (hS : ∀ x ∈ S, roots g t x ∧ x < R) : S.card*d ≤ 8*R := by
  rcases hg with hg|rfl
  · have hh : S.card ≤ 4*(range (R/d+1)).card := by
      apply card_le_mul_card_image_of_maps_to (f:=fun x => x/d)
      · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS _ hx).2.le))
      · intro q _
        apply block_count hd hg (t:=t) (q:=q)
        intro x hx
        obtain ⟨hx,e⟩ := mem_filter.mp hx
        exact ⟨(hS x hx).1,e⟩
    rw [card_range] at hh
    exact (Nat.mul_le_mul_right d hh).trans (by nlinarith [Nat.div_mul_le_self R d])
  · have hh := card_le_card (show S ⊆ range R from fun _ hx => mem_range.mpr (hS _ hx).2)
    rw [card_range] at hh
    omega
end A282161.Box

namespace A282161.Box
open Finset

lemma one_interval {F : ℕ → ℕ} {C d a b : ℕ} (ha : 0<a) (hb : b ≤ 1024*a)
    (hF : ∀ g ∈ Ico a b, F g*g*d ≤ C) :
    (∑ g ∈ Ico a b, F g)*d ≤ 1024*C := by
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [sum_mul,sum_mul]
  calc
    _ ≤ (Ico a b).card • C := by
      apply sum_le_card_nsmul
      intro g hg
      have := (mem_Ico.mp hg).1
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ this)).trans (hF _ hg)
    _ ≤ _ := by
      rw [smul_eq_mul,Nat.card_Ico,show 1024*C*a=1024*a*C by ring]
      exact Nat.mul_le_mul_right C (by omega)

lemma large_divisors (F : ℕ → ℕ) (C M : ℕ)
    (hF : ∀ g < M, ∀ d : ℕ, 0<d → 6*d^10 ≤ g → F g*g*d ≤ C)
    (d : ℕ) (hd : 0<d) : (∑ g ∈ Ico (6*d^10) M, F g)*d ≤ 2048*C := by
  by_cases h : M ≤ 6*d^10
  · simp [Ico_eq_empty_of_le h]
  have he : 6*(2*d)^10 = 1024*(6*d^10) := by ring
  have hd' : 0 < 6*d^10 := by positivity
  let b := min M (6*(2*d)^10)
  have hb : 6*d^10 ≤ b := by unfold b; omega
  have hb' : b ≤ M := min_le_left _ _
  have h₁ : (∑ g ∈ Ico (6*d^10) b, F g)*d ≤ 1024*C := by
    apply one_interval hd' (by unfold b;omega)
    intro g hg
    obtain ⟨hg,hg'⟩ := mem_Ico.mp hg
    exact hF g (hg'.trans_le hb') d hd hg
  rw [← sum_Ico_consecutive F hb hb',add_mul]
  by_cases h₂ : M ≤ 6*(2*d)^10
  · rw [Ico_eq_empty_of_le (by unfold b;omega : M ≤ b),sum_empty]
    omega
  have h₃ := large_divisors F C M hF (2*d) (by omega)
  rw [show b=6*(2*d)^10 from min_eq_right (by omega)] at h₁ ⊢
  rw [mul_left_comm] at h₃
  omega
termination_by M - 6*d^10
decreasing_by omega

lemma total_divisors (F : ℕ → ℕ) (C M : ℕ)
    (hF : ∀ g < M, 0<g → ∀ d : ℕ, 0<d → (6*d^10 ≤ g ∨ d=1) → F g*g*d ≤ C) :
    (∑ g ∈ Ico 1 M, F g) ≤ 2053*C := by
  have h₁ : (∑ g ∈ Ico 1 (min M 6), F g) ≤ 5*C := by
    refine (sum_le_card_nsmul _ _ C ?_).trans ?_
    · intro g hg
      obtain ⟨hg,hg'⟩ := mem_Ico.mp hg
      have := hF g (by omega) hg 1 (by decide) (.inr rfl)
      nlinarith
    · rw [smul_eq_mul,Nat.card_Ico]
      exact Nat.mul_le_mul_right C (by omega)
  by_cases h : M ≤ 6
  · rw [min_eq_left h] at h₁
    omega
  rw [min_eq_right (by omega)] at h₁
  have h₂ := large_divisors F C M (fun g h d hd hg => hF g h
    (lt_of_lt_of_le (by positivity) hg) d hd (.inl hg)) 1 (by decide)
  norm_num at h₂
  rw [← sum_Ico_consecutive F (by decide : 1 ≤ 6) (by omega : 6≤M)]
  omega
end A282161.Box

namespace A282161.Box
open Finset
abbrev Triple := ℕ × ℕ × ℕ
abbrev Two := Triple × Triple
def W (v : Triple) := 6*v.1^4+9*v.2.1^2+45*v.2.2^2

def diff (x y : ℕ) := ((x:ℤ)-y).natAbs
def orient (x y : ℕ) : ℤ := if x < y then -((x:ℤ)+y) else (x:ℤ)+y
lemma reconstruct {x y x' y' : ℕ} (hd : diff x y = diff x' y')
    (he : orient x y = orient x' y') : x=x' ∧ y=y' := by
  unfold diff at hd
  unfold orient at he
  split_ifs at he <;> omega

lemma line_eq (x y : ℕ) : (diff x y:ℤ)*orient x y=(x:ℤ)^2-y^2 := by
  unfold diff orient
  split
  · rw [show (↑((x:ℤ)-y).natAbs:ℤ)=(y:ℤ)-x by omega]
    ring
  · rw [show (↑((x:ℤ)-y).natAbs:ℤ)=(x:ℤ)-y by omega]
    ring

def A (v : Two) := 9*diff v.1.2.1 v.2.2.1
def B (v : Two) := 45*diff v.1.2.2 v.2.2.2
def U (v : Two) := orient v.1.2.1 v.2.2.1
def V (v : Two) := orient v.1.2.2 v.2.2.2
def G (v : Two) := (A v).gcd (B v)
def first (v : Two) := v.1.1
def second (v : Two) := v.2.1

lemma recover {i j : Two} (hf : first i=first j) (hs : second i=second j)
    (ha : A i=A j) (hb : B i=B j) (hu : U i=U j) (hv : V i=V j) : i=j := by
  unfold A at ha
  unfold B at hb
  obtain ⟨h₁,h₂⟩ := reconstruct (Nat.eq_of_mul_eq_mul_left (by decide : 0<9) ha) hu
  obtain ⟨h₃,h₄⟩ := reconstruct (Nat.eq_of_mul_eq_mul_left (by decide : 0<45) hb) hv
  exact Prod.ext (Prod.ext hf (Prod.ext h₁ h₃)) (Prod.ext hs (Prod.ext h₂ h₄))

lemma equation (v : Two) (h : W v.1=W v.2) :
    (A v:ℤ)*U v+(B v:ℤ)*V v=6*((second v:ℤ)^4-(first v:ℤ)^4) := by
  unfold A B U V first second
  push_cast
  rw [mul_assoc,mul_assoc (45:ℤ),line_eq,line_eq]
  unfold W at h
  zify at h
  linarith

lemma allowed (v : Two) (h : W v.1=W v.2) : roots (G v) (second v) (first v) := by
  unfold roots
  rw [← equation v h]
  exact dvd_add (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) _)
    (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) _)

lemma diag (v : Two) (h : W v.1=W v.2) (hg : G v=0) : v.1=v.2 := by
  have ha := Nat.gcd_dvd_left (A v) (B v)
  have hb := Nat.gcd_dvd_right (A v) (B v)
  unfold G at hg
  rw [hg,zero_dvd_iff] at ha hb
  unfold A diff at ha
  unfold B diff at hb
  have he : v.1.2=v.2.2 := Prod.ext (by omega) (by omega)
  unfold W at h
  rw [he] at h
  have h' : v.1.1^4=v.2.1^4 := by omega
  exact Prod.ext (Nat.pow_left_injective (by decide : 4≠0) h') he

def fits (R L : ℕ) (v : Triple) : Prop :=
  v.1<R ∧ 9*v.2.1 ≤ L ∧ 45*v.2.2 ≤ L

lemma limits {R L : ℕ} (v : Two) (h₁ : fits R L v.1) (h₂ : fits R L v.2) :
    A v ≤ L ∧ B v ≤ L ∧ -(L:ℤ) ≤ U v ∧ U v ≤ L ∧ -(L:ℤ) ≤ V v ∧ V v ≤ L := by
  unfold fits at *
  unfold A B diff U V orient
  split_ifs <;> omega

lemma gcd_bound {R L : ℕ} (v : Two) (h₁ : fits R L v.1) (h₂ : fits R L v.2) :
    G v ≤ L := by
  obtain ⟨ha,hb,-⟩ := limits v h₁ h₂
  unfold G
  by_cases h : A v=0
  · simpa [h] using hb
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.gcd_dvd_left _ _)).trans ha
end A282161.Box

namespace A282161.Box
open Finset

lemma fixed {S : Finset Two} {R L g x y : ℕ} (hg : 0<g)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g ∧
      first v=x ∧ second v=y) : S.card ≤ 2*(L/g*(5*L+1)) := by
  apply both_sides S hg A B U V (6*((y:ℤ)^4-x^4))
  · intro v hv
    obtain ⟨h₁,h₂,h₃,h₄,rfl,rfl⟩ := hS v hv
    obtain ⟨a,b,c,d,e,f⟩ := limits v h₁ h₂
    exact ⟨h₄,a,b,c,d,e,f,equation v h₃⟩
  intro i hi j hj
  obtain ⟨-,-,-,-,h₁,h₂⟩ := hS _ hi
  obtain ⟨-,-,-,-,h₃,h₄⟩ := hS _ hj
  exact recover (h₁.trans h₃.symm) (h₂.trans h₄.symm)

lemma per_second {S : Finset Two} {R L g y d : ℕ} (hg : 0<g)
    (hd : 0<d) (hdR : d ≤ R) (hgd : 6*d^10 ≤ g ∨ d=1)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g ∧
      second v=y) :
    S.card ≤ 2*(L/g*(5*L+1))*(8*R/d) := by
  have hs : (S.image first).card ≤ 8*R/d := by
    rw [Nat.le_div_iff_mul_le hd]
    apply roots_count hd hdR hgd (t:=y)
    intro x h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,-,he,rfl,rfl⟩ := hS v hv
    exact ⟨allowed _ he,h₁.1⟩
  refine le_trans ?_ (Nat.mul_le_mul_left _ hs)
  apply card_le_mul_card_image
  intro x _
  apply fixed (R:=R) (x:=x) (y:=y) hg
  intro v hv
  obtain ⟨hv,hx⟩ := mem_filter.mp hv
  obtain ⟨h₁,h₂,h₃,h₄,hy⟩ := hS v hv
  exact ⟨h₁,h₂,h₃,h₄,hx,hy⟩

lemma per_divisor {S : Finset Two} {R L g d : ℕ} (hg : 0<g)
    (hd : 0<d) (hdR : d ≤ R) (hgd : 6*d^10 ≤ g ∨ d=1)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g) :
    S.card*g*d ≤ 16*L*(5*L+1)*R^2 := by
  have hs : S.card ≤ 2*(L/g*(5*L+1))*(8*R/d)*(range R).card := by
    apply card_le_mul_card_image_of_maps_to (f:=second)
    · intro v hv
      exact mem_range.mpr (hS v hv).2.1.1
    intro y _
    apply per_second hg hd hdR hgd (y:=y)
    intro v hv
    obtain ⟨hv,hy⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hS v hv
    exact ⟨h₁,h₂,h₃,h₄,hy⟩
  rw [card_range] at hs
  calc
    _ ≤ 2*(L/g*(5*L+1))*(8*R/d)*R*g*d := by gcongr
    _ = 2*(L/g*g)*(5*L+1)*(8*R/d*d)*R := by ring
    _ ≤ 2*L*(5*L+1)*(8*R)*R := by
      have h₁ := Nat.div_mul_le_self L g
      have h₂ := Nat.div_mul_le_self (8*R) d
      gcongr
    _ = _ := by ring

def collisions (S : Finset Triple) := (S ×ˢ S).filter (fun v => W v.1=W v.2)

lemma energy {S : Finset Triple} {R L : ℕ} (hr : 0<R) (hl : L ≤ R^10)
    (hS : ∀ v ∈ S, fits R L v) :
    (collisions S).card ≤ S.card+2053*(16*L*(5*L+1)*R^2) := by
  have h₀ : ∀ v ∈ collisions S, v.1 ∈ S ∧ fits R L v.1 ∧ fits R L v.2 ∧ W v.1=W v.2 := by
    intro v hv
    obtain ⟨h,he⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact ⟨h₁,hS _ h₁,hS _ h₂,he⟩
  rw [← card_filter_add_card_filter_not (s:=collisions S) (fun v => G v=0)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn Prod.fst
    · exact fun i hi => (h₀ i (mem_filter.mp hi).1).1
    intro i hi j hj e
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact Prod.ext e (((diag i (h₀ _ hi).2.2.2 hi').symm.trans e).trans (diag j (h₀ _ hj).2.2.2 hj'))
  let E := (collisions S).filter fun v => ¬G v=0
  have hE : Set.MapsTo G (↑E) (↑(Ico 1 (L+1))) := by
    intro v hv
    obtain ⟨hv,hne⟩ := mem_filter.mp hv
    obtain ⟨-,h₁,h₂,-⟩ := h₀ v hv
    exact mem_Ico.mpr ⟨by omega,Nat.lt_succ_of_le (gcd_bound v h₁ h₂)⟩
  rw [card_eq_sum_card_fiberwise hE]
  apply total_divisors
  intro g hgl hg d hd hgd
  have hdR : d ≤ R := by
    rcases hgd with h|rfl
    · by_contra! e
      have : R^10<d^10 := by gcongr
      omega
    omega
  apply per_divisor hg hd hdR hgd
  intro v hv
  obtain ⟨hv,hgv⟩ := mem_filter.mp hv
  obtain ⟨-,h₁,h₂,he⟩ := h₀ v (mem_filter.mp hv).1
  exact ⟨h₁,h₂,he,hgv⟩

end A282161.Box

namespace A282161.Box
open Finset

def fiber (S : Finset Triple) (z : ℕ) := S.filter fun v => W v=z
lemma cs (S : Finset Triple) (Z : Finset ℕ) :
    (∑ z ∈ Z, (fiber S z).card)^2 ≤ Z.card*(collisions S).card := by
  have h : (∑ z ∈ Z, (fiber S z).card^2) ≤ (collisions S).card := by
    let E := (collisions S).filter fun v => W v.1 ∈ Z
    have hE : Set.MapsTo (fun v : Two => W v.1) (↑E) (↑Z) :=
      fun _ h => (mem_filter.mp h).2
    refine le_trans ?_ (card_le_card (filter_subset _ _ : E ⊆ collisions S))
    rw [card_eq_sum_card_fiberwise hE]
    apply sum_le_sum
    intro z hz
    rw [sq,← card_product]
    apply card_le_card
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp hv
    obtain ⟨hv₁,hv₁'⟩ := mem_filter.mp h₁
    obtain ⟨hv₂,hv₂'⟩ := mem_filter.mp h₂
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hv₁,hv₂⟩,
      hv₁'.trans hv₂'.symm⟩,hv₁'.symm ▸ hz⟩,hv₁'⟩
  exact (sq_sum_le_card_mul_sum_sq.trans (by
    rw [Nat.cast_id]; exact Nat.mul_le_mul_left _ h))

def many (S : Finset Triple) (T : ℕ) :=
  (S.image W).filter fun z => T ≤ 600000000*(fiber S z).card

lemma mass {T : ℕ} {S : Finset Triple} (hS : S.card = T^5)
    (hW : (S.image W).card ≤ 300000000*T^4) :
    T^5 ≤ 2*∑ z ∈ many S T, (fiber S z).card := by
  let P := fun z => T ≤ 600000000*(fiber S z).card
  let Y := (S.image W).filter (fun z => ¬P z)
  have he : (∑ z ∈ many S T, (fiber S z).card)+(∑ z ∈ Y, (fiber S z).card)=T^5 := by
    rw [← hS]
    change (∑ z ∈ (S.image W).filter P, (fiber S z).card)+_=_
    rw [sum_filter_add_sum_filter_not]
    exact (card_eq_sum_card_fiberwise (show Set.MapsTo W ↑S ↑(S.image W)
      from fun v h => mem_image_of_mem _ h)).symm
  have hY : Y.card ≤ 300000000*T^4 := (card_le_card (filter_subset _ _)).trans hW
  have h : 600000000*(∑ z ∈ Y, (fiber S z).card) ≤ 300000000*T^5 := by
    rw [mul_sum,show 300000000*T^5=300000000*T^4*T by ring]
    refine (sum_le_card_nsmul _ _ T ?_).trans ?_
    · exact fun z hz => le_of_not_ge (mem_filter.mp hz).2
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right T hY
  omega

lemma many_count {T : ℕ} (ht : 0<T) {S : Finset Triple} (hS : S.card = T^5)
    (hW : (S.image W).card ≤ 300000000*T^4)
    (hE : (collisions S).card ≤ 10^20*T^6) :
    T^4 ≤ 4*10^20*(many S T).card := by
  have h := Nat.pow_le_pow_left (mass hS hW) 2
  rw [mul_pow] at h
  have h' := (cs S (many S T)).trans (Nat.mul_le_mul_left _ hE)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<T^6)
  calc
    _ = (T^5)^2 := by ring
    _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_left _ h'
    _ = _ := by ring
end A282161.Box

namespace A282161.Box
open Finset

def point (a b T : ℕ) (v : Triple) : Triple :=
  (1+40*v.1,a+80*(64*T^2+v.2.1),b+16*(1+v.2.2))

def grid (a b T : ℕ) := (range T ×ˢ (range (T^2) ×ˢ range (T^2))).image (point a b T)

lemma grid_card (a b T : ℕ) : (grid a b T).card=T^5 := by
  have hi : Function.Injective (point a b T) := by
    rintro ⟨i,j,k⟩ ⟨x,y,z⟩ e
    simp [point] at e
    simp [e.1,e.2.1,e.2.2]
  rw [grid,card_image_of_injOn hi.injOn,card_product,card_product,card_range,card_range]
  ring

lemma grid_mem {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ}
    (h : (t,r,s) ∈ grid a b T) :
    0<t ∧ t ≤ 40*T ∧ 5120*T^2 ≤ r ∧ r ≤ 5200*T^2 ∧ 0<s ∧ s ≤ 23*T^2 ∧
    t ≡ 1 [MOD 40] ∧ r ≡ a [MOD 80] ∧ s ≡ b [MOD 16] := by
  obtain ⟨⟨i,j,k⟩,h,e⟩ := mem_image.mp h
  simp only [mem_product,mem_range] at h
  simp only [point,Prod.mk.injEq] at e
  unfold Nat.ModEq
  omega

lemma grid_bounds {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ}
    (h : (t,r,s) ∈ grid a b T) :
    T^4 ≤ W (t,r,s)/5 ∧ W (t,r,s) < 300000000*T^4 ∧
    3*t^4 ≤ r^2 ∧ 2*t^2 ≤ 3*r := by
  obtain ⟨ht,ht',hr,hr',hs,hs',-⟩ := grid_mem ha hb h
  have h₁ := Nat.pow_le_pow_left ht' 4
  have h₂ := Nat.pow_le_pow_left hr 2
  have h₃ := Nat.pow_le_pow_left hr' 2
  have h₄ := Nat.pow_le_pow_left hs' 2
  have h₅ := Nat.pow_le_pow_left ht' 2
  have h₆ : 0 < t^4 := by positivity
  unfold W
  dsimp only
  rw [Nat.le_div_iff_mul_le (by decide : 0<5)]
  constructor
  · linarith [Nat.zero_le (s^2)]
  constructor
  · linarith
  constructor <;> linarith

lemma grid_energy {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0<T) :
    (collisions (grid a b T)).card ≤ 10^20*T^6 := by
  have hT : 300000*T^2 ≤ (41*T)^10 := by
    rw [mul_pow]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))
  have hS : ∀ v ∈ grid a b T, fits (41*T) (300000*T^2) v := by
    rintro ⟨t,r,s⟩ hv
    obtain ⟨-,h₁,-,h₂,-,h₃,-⟩ := grid_mem ha hb hv
    unfold fits
    dsimp
    omega
  refine (energy (by positivity) hT hS).trans ?_
  rw [grid_card]
  have h₁ : 5*(300000*T^2)+1 ≤ 1500001*T^2 := by nlinarith
  have h₂ : T^5 ≤ T^6 := Nat.pow_le_pow_right ht (by decide)
  calc
    _ ≤ T^6+2053*(16*(300000*T^2)*(1500001*T^2)*(41*T)^2) := by gcongr
    _ ≤ _ := by linarith [Nat.zero_le (T^6)]

lemma grid_many {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0<T) :
    T^4 ≤ 4*10^20*(many (grid a b T) T).card := by
  apply many_count ht (grid_card _ _ _) _ (grid_energy ha hb ht)
  rw [← card_range (300000000*T^4)]
  apply card_le_card
  intro z hz
  obtain ⟨⟨t,r,s⟩,h,rfl⟩ := mem_image.mp hz
  exact mem_range.mpr (grid_bounds ha hb h).2.1
end A282161.Box

namespace A282161.Box
open Finset OMA.S_oeis_a282161

lemma grid_fiber {a₀ b T n : ℕ} (ha : a₀ ≤ 4) (hb : b ≤ 7) (hn : Hard n) :
    (fiber (grid a₀ b T) (5*n)).card ≤ a n := by
  let f : Code → Triple := fun c => (c.1,c.2.2.1/3,c.2.2.2/3)
  rw [count_codes hn,← Set.ncard_coe_finset]
  refine le_trans ?_ (Set.ncard_image_le (f:=f) (finite_codes hn))
  apply Set.ncard_le_ncard _ ((finite_codes hn).image f)
  rintro ⟨t,r,s⟩ h
  obtain ⟨h,he⟩ := mem_filter.mp h
  obtain ⟨ht,-,-,-,hs,-⟩ := grid_mem ha hb h
  have hp : Pair t (↑(t^2:ℕ)) := by
    refine ⟨8*(t:ℤ)^2,18*(t:ℤ)^2,by positivity,by positivity,by ring,?_⟩
    push_cast
    ring
  have he' : 5*t^4+(t^2)^2+((3*r)^2+5*(3*s)^2)=5*n := by
    change 6*t^4+9*r^2+45*s^2=5*n at he
    linarith
  obtain ⟨d,hd⟩ := choose_sign ht hp (by positivity) (grid_bounds ha hb h).2.2.2 he'
  exact ⟨(t,d,3*r,3*s),hd,by simp [f]⟩

lemma successful {N a₀ b T z : ℕ} (hn : Hard N) (ha : a₀ ≤ 4) (hb : b ≤ 7)
    (he : (6+9*a₀^2+45*b^2)%160=(5*N)%160) (hz : z ∈ many (grid a₀ b T) T) :
    z=5*(z/5) ∧ T^4 ≤ z/5 ∧ z/5 < 60000000*T^4 ∧ z/5 ≡ N [MOD 32] ∧
    1 < a (z/5) ∧ T ≤ 600000000*a (z/5) := by
  obtain ⟨hz,hsize⟩ := mem_filter.mp hz
  obtain ⟨⟨t,r,s⟩,h,hw⟩ := mem_image.mp hz
  obtain ⟨-, -,-,-,-,-,ht,hr,hs⟩ := grid_mem ha hb h
  obtain ⟨h₁,h₂,h₃,-⟩ := grid_bounds ha hb h
  have hW : W (t,r,s)%160=(5*N)%160 := residue_step he hr hs ht
  rw [hw] at h₁ h₂ hW
  have h₄ : z=5*(z/5) := by omega
  have h₅ : z/5%32=N%32 := by omega
  have h₆ : Hard (z/5) := by unfold Hard at hn ⊢; omega
  refine ⟨h₄,h₁,by omega,h₅,pair_of_one h₆ ht (hw.trans h₄) h₃,?_⟩
  rw [h₄] at hsize
  exact hsize.trans (Nat.mul_le_mul_left _ (grid_fiber ha hb h₆))

theorem density {N : ℕ} (hn : Hard N) (T : ℕ) (ht : 0<T) :
    ∃ S : Finset ℕ, T^4 ≤ 4*10^20*S.card ∧ ∀ n ∈ S,
    T^4 ≤ n ∧ n < 60000000*T^4 ∧ n ≡ N [MOD 32] ∧ 1 < a n ∧ T ≤ 600000000*a n := by
  obtain ⟨a₀,b,ha,hb,he⟩ := residues _ hn
  let Z := many (grid a₀ b T) T
  refine ⟨Z.image (·/5),?_,?_⟩
  · have hi : Set.InjOn (fun z => z/5) ↑Z := by
      intro x hx y hy h
      change x/5=y/5 at h
      rw [(successful hn ha hb he hx).1,(successful hn ha hb he hy).1,h]
    rw [card_image_of_injOn hi]
    exact grid_many ha hb ht
  · intro n h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (successful hn ha hb he hz).2
end A282161.Box

namespace A282161
open OMA.S_oeis_a282161

def dilate (p : ℕ) (v : Quad) : Quad :=
  (p^2*v.1,p^2*v.2.1,p^2*v.2.2.1,p^2*v.2.2.2)

theorem fourth_mono (n : ℕ) {p : ℕ} (hp : 0<p) : a n ≤ a (p^4*n) := by
  change (reps n).ncard ≤ (reps (p^4*n)).ncard
  apply Set.ncard_le_ncard_of_injOn (dilate p) _ _ (finite_reps _)
  · rintro ⟨x,y,z,w⟩ h
    change P n x y z w at h
    obtain ⟨hw,⟨t,rfl⟩,⟨q,hq⟩,he⟩ := h
    change P (p^4*n) (p^2*(t*t)) (p^2*y) (p^2*z) (p^2*w)
    refine ⟨by positivity,⟨p*t,by ring⟩,⟨(p:ℤ)^2*q,?_⟩,by rw [← he];ring⟩
    push_cast at *
    linear_combination (p:ℤ)^4*hq
  · rintro ⟨x,y,z,w⟩ _ ⟨x',y',z',w'⟩ _ h
    simp only [dilate,Prod.mk.injEq] at h ⊢
    have h' : ∀ {a b : ℕ}, p^2*a=p^2*b → a=b :=
      fun {a b} => Nat.eq_of_mul_eq_mul_left (by positivity)
    exact ⟨h' h.1,h' h.2.1,h' h.2.2.1,h' h.2.2.2⟩

lemma hard_fourth {n p : ℕ} (hh : Hard (p^4*n)) : Odd p ∧ Hard n := by
  have hp : Odd p := by
    by_contra h
    obtain ⟨k,hk⟩ : 2 ∣ p := by rw [Nat.odd_iff] at h;omega
    rw [hk,mul_pow,mul_assoc] at hh
    unfold Hard at hh
    omega
  have h : p^4%8=1 := (odd_pow hp).2
  have h' : p^4*n%8=n%8 := by rw [Nat.mul_mod,h,one_mul,Nat.mod_mod]
  refine ⟨hp,?_⟩
  unfold Hard at hh ⊢
  rcases hh with hh|hh
  · exact .inl (h'.symm.trans hh)
  right
  have e : 4 ∣ n := by omega
  obtain ⟨k,rfl⟩ := e
  have he : p^4*(4*k)=4*(p^4*k) := by ring
  have he' : p^4*k%8=k%8 := by rw [Nat.mul_mod,h,one_mul,Nat.mod_mod]
  omega

def FourthFree (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬p^4 ∣ n

lemma hard_not_sixteen {n : ℕ} (h : Hard n) : ¬16 ∣ n := by
  unfold Hard at h
  omega

theorem reduce_fourth
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → 1 < a n)
    (hpowers : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, p.Prime → Odd p →
      8388608 ≤ p^4*m → Hard (p^4*m) → 1 < a (p^4*m)) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply tail_iff.mpr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hh
    by_cases hf : FourthFree n
    · exact hfree n hn hh hf
    unfold FourthFree at hf
    push Not at hf
    obtain ⟨p,hp,m,rfl⟩ := hf
    obtain ⟨ho,hm⟩ := hard_fourth hh
    by_cases hs : m ∈ seeds
    · exact hpowers m hs hm p hp ho hn hh
    have hpos : 0 < m := by unfold Hard at hm; omega
    have hlt : m < p^4*m := by
      have := Nat.pow_le_pow_left hp.two_le 4
      nlinarith
    refine lt_of_lt_of_le ?_ (fourth_mono m hp.pos)
    by_cases hl : m<8388608
    · exact Check.big_interval hm hs hl
    exact ih m hlt (by omega) hm
end A282161

namespace A282161.Rotate

lemma norm_prime {p : ℕ} (hp : p.Prime) (hi : ¬Inert p) :
    ∃ r s e : ℕ, (e=1 ∨ e=2) ∧ r^2+5*s^2=e*p := by
  obtain ⟨a,b,h⟩ := prime_root hp hi
  obtain ⟨x,y,he⟩ := binary_reduce p p a b 1 0 (by exact_mod_cast hp.pos)
    (by zify at h; linarith) le_rfl
  simp only [Binary, one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero, add_zero] at he
  rcases he with h|h
  · refine ⟨x.natAbs,y.natAbs,1,.inl rfl,?_⟩
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    linarith
  · refine ⟨x.natAbs,y.natAbs,2,.inr rfl,?_⟩
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    linarith

lemma rotor {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p) :
    ∃ h k : ℕ, h^2+5*k^2=p^2 ∧ 0<k ∧ ¬p ∣ h := by
  obtain ⟨r,s,e,he,hr⟩ := norm_prime hp hi
  have hp2 : 2<p := by have := hp.two_le;rw [Nat.odd_iff] at ho;omega
  have h5' : ¬5 ∣ p := by
    intro hd
    exact h5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp hd).symm
  have hrp : 0<r := by
    by_contra! h
    have hd : 5 ∣ e*p := by rw [← hr,show r=0 by omega];simp
    have := ((by decide : Nat.Prime 5).dvd_mul.mp hd).resolve_right h5'
    omega
  have hsp : 0<s := by
    by_contra! h
    simp [show s=0 by omega] at hr
    have hd := hp.dvd_of_dvd_pow (show p ∣ r^2 from hr.symm ▸ dvd_mul_left p e)
    have := Nat.le_of_dvd hrp hd
    rcases he with rfl|rfl <;> nlinarith
  have hdiv : e ∣ ((r:ℤ)^2-5*s^2).natAbs ∧ e ∣ 2*r*s := by
    rcases he with rfl|rfl
    · simp
    have hz : (r:ℤ)^2+5*s^2=2*p := by exact_mod_cast hr
    exact ⟨by omega, by rw [mul_assoc];exact dvd_mul_right _ _⟩
  obtain ⟨⟨h,hh⟩,⟨k,hk⟩⟩ := hdiv
  have hpos : 0<k := by have : 0<2*r*s := by positivity
                        rw [hk] at this; exact Nat.pos_of_mul_pos_left this
  have heq : h^2+5*k^2=p^2 := by
    have hs : ((r:ℤ)^2-5*s^2).natAbs^2+5*(2*r*s)^2=(r^2+5*s^2)^2 := by
      apply Int.natCast_inj.mp
      push_cast [sq_abs]
      ring
    rw [hh,hk,hr] at hs
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0<e) 2)
    linear_combination hs
  refine ⟨h,k,heq,hpos,?_⟩
  intro hd
  have hle : h<p := by nlinarith
  have h0 : h=0 := Nat.eq_zero_of_dvd_of_lt hd hle
  have hdp : 5 ∣ p^2 := by rw [← heq,h0];simp
  exact h5' ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdp)

lemma twice {p h k : ℕ} (hp : p.Prime) (ho : Odd p) (he : h^2+5*k^2=p^2)
    (hd : ¬p ∣ h) :
    (↑((h:ℤ)^2-5*k^2).natAbs:ℕ)^2+5*(2*h*k)^2=(p^2)^2 ∧
    ¬p ∣ ((h:ℤ)^2-5*k^2).natAbs := by
  have he' : (h:ℤ)^2+5*k^2=p^2 := by exact_mod_cast he
  constructor
  · apply Int.natCast_inj.mp
    push_cast [sq_abs]
    rw [← he']
    ring
  intro hdiv
  have hdiv' : (p:ℤ) ∣ (h:ℤ)^2-5*k^2 := Int.natAbs_dvd_natAbs.mp (by simpa using hdiv)
  have hdiv'' : (p:ℤ) ∣ 2*(h:ℤ)^2 := by
    rw [show 2*(h:ℤ)^2=((h:ℤ)^2-5*k^2)+p^2 by linarith]
    exact dvd_add hdiv' (dvd_pow_self _ (by decide))
  have h₁ : p ∣ 2*h^2 := by exact_mod_cast hdiv''
  have := (hp.dvd_mul.mp h₁).resolve_right (fun e => hd (hp.dvd_of_dvd_pow e))
  have := Nat.le_of_dvd (by decide : 0<2) this
  have := hp.two_le
  rw [Nat.odd_iff] at ho
  omega

lemma wide_rotor {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p) :
    ∃ H K q l : ℕ, H^2+5*K^2=q^2 ∧ p ∣ q ∧ q*l=p^2 ∧ ¬p ∣ H ∧ q ≤ 2*H := by
  obtain ⟨h,k,he,-,hd⟩ := rotor hp ho h5 hi
  by_cases hb : p ≤ 2*h
  · exact ⟨h,k,p,p,he,dvd_refl _,by ring,hd,hb⟩
  obtain ⟨h₂,h₃⟩ := twice hp ho he hd
  refine ⟨_,_,p^2,1,h₂,dvd_pow_self _ (by decide),by simp,h₃,?_⟩
  have e : (h:ℤ)^2-5*k^2=(↑(h^2:ℕ):ℤ)-5*↑(k^2:ℕ) := by push_cast;rfl
  have : 4*h^2 < p^2 := by nlinarith
  omega

lemma wide_bound {H K q u w D : ℕ} (he : H^2+5*K^2=q^2) (hh : q ≤ 2*H)
    (hu : 2*D ≤ u) (hw : 16*D ≤ 4*u+15*w) : 2*D*q ≤ H*u+5*K*w := by
  have h : 3*q ≤ 3*H+4*K := by
    by_contra! hc
    nlinarith [show 0 ≤ (q-H:ℤ)*(2*H-q) by
      apply mul_nonneg <;> omega, Nat.pow_le_pow_left hc.le 2]
  have h₁ := Nat.mul_le_mul_right w h
  have h₂ := Nat.mul_le_mul_right (q-H) hw
  have h₃ := Nat.mul_le_mul_right (2*H-q) hu
  have hle : H ≤ q := by nlinarith
  zify [hle,hh] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]
lemma rotate {p q H K u w : ℕ} (hp : p.Prime) (hd : p ∣ q)
    (hh : ¬p ∣ H) (he : H^2+5*K^2=q^2) (hn : ¬p ∣ u^2+5*w^2) :
    ∃ v z : ℕ, v=H*u+5*K*w ∧ v^2+5*z^2=q^2*(u^2+5*w^2) ∧ 0<z ∧ ¬p ∣ v := by
  have hprod : ¬p ∣ H^2*(u^2+5*w^2) := by
    intro h
    exact hh (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_right hn))
  have hq : p ∣ q^2 := hd.trans (dvd_pow_self _ (by decide))
  refine ⟨_,((H:ℤ)*w-K*u).natAbs,rfl,?_,?_,?_⟩
  · rw [← he]
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    ring
  · by_contra! h
    have h' : H*w=K*u := by
      have : (H:ℤ)*w=K*u := by omega
      exact_mod_cast this
    apply hprod
    rw [show H^2*(u^2+5*w^2)=q^2*u^2 by
      rw [← he,show H^2*(u^2+5*w^2)=H^2*u^2+5*(H*w)^2 by ring,h'];ring]
    exact dvd_mul_of_dvd_left hq _
  · intro h
    have h₁ : p ∣ (H*u+5*K*w)*(H*u) := dvd_mul_of_dvd_left h _
    have h₂ : p ∣ (H*u+5*K*w)*(5*K*w) := dvd_mul_of_dvd_left h _
    have h₃ : p ∣ q^2*(5*w^2) := dvd_mul_of_dvd_left hq _
    have h₄ : H^2*(u^2+5*w^2)+(H*u+5*K*w)*(5*K*w) =
        (H*u+5*K*w)*(H*u)+q^2*(5*w^2) := by rw [← he];ring
    exact hprod ((Nat.dvd_add_left h₂).mp (by rw [h₄];exact dvd_add h₁ h₃))
end A282161.Rotate

namespace A282161.Rotate
open OMA.S_oeis_a282161

lemma lift_pair {t D : ℕ} (hp : Pair t D) {p : ℕ} (h : 0<p) :
    Pair (p*t) (↑(p^2*D:ℕ)) := by
  obtain ⟨a,b,ha,hb,he,hsub⟩ := hp
  refine ⟨(p:ℤ)^2*a,(p:ℤ)^2*b,by positivity,by positivity,?_,?_⟩
  · push_cast;linear_combination (p:ℤ)^4*he
  · push_cast;linear_combination (p:ℤ)^2*hsub

lemma distinct {n t u w v z : ℕ} (hh : Hard n) (hu : ∃ d, Good n t d u w)
    (hv : ∃ d, Good n t d v z) (hne : u≠v) : 1 < a n := by
  obtain ⟨d,hd⟩ := hu
  obtain ⟨d',hd'⟩ := hv
  rw [count_codes hh]
  exact (Set.one_lt_ncard (finite_codes hh)).mpr
    ⟨(t,d,u,w),hd,(t,d',v,z),hd',fun e => hne (congrArg (fun c : Code => c.2.2.1) e)⟩

lemma wide_seed {m p t D u w : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5)
    (hi : ¬Inert p) (hh : Hard (p^4*m))
    (ht : 0<t) (htd : Pair t D) (hw : 0<w) (hu : 2*D ≤ u)
    (hb : 16*D ≤ 4*u+15*w) (he : 5*t^4+D^2+(u^2+5*w^2)=5*m)
    (hn : ¬p ∣ u^2+5*w^2) : 1 < a (p^4*m) := by
  obtain ⟨H,K,q,l,hrot,hd,hl,hH,hq⟩ := wide_rotor hp ho h5 hi
  obtain ⟨v,z,rfl,he',hz,hv⟩ := rotate hp hd hH hrot hn
  have hpos := hp.pos
  have hl' : 0<l := Nat.pos_of_mul_pos_left (show 0<q*l by rw [hl]; positivity)
  have htd' := lift_pair htd hpos
  have he₁ : 5*(p*t)^4+(p^2*D)^2+((p^2*u)^2+5*(p^2*w)^2)=5*(p^4*m) := by
    linear_combination p^4*he
  have he₂ : (l*(H*u+5*K*w))^2+5*(l*z)^2=(p^2*u)^2+5*(p^2*w)^2 := by
    calc
      _ = l^2*((H*u+5*K*w)^2+5*z^2) := by ring
      _ = (q*l)^2*(u^2+5*w^2) := by rw [he'];ring
      _ = _ := by rw [hl];ring
  apply distinct hh (choose_sign (by positivity) htd' (by positivity) (by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hu) he₁)
    (choose_sign (u:=l*(H*u+5*K*w)) (w:=l*z) (by positivity) htd' (by positivity) ?_ (by rw [he₂,he₁]))
  · intro e
    rw [← hl,mul_comm q,mul_assoc] at e
    exact hv ((Nat.eq_of_mul_eq_mul_left hl' e) ▸ dvd_mul_of_dvd_left hd u)
  · rw [← hl]
    exact le_trans (by apply le_of_eq;ring : 2*(q*l*D )≤l*(2*D*q))
      (Nat.mul_le_mul_left _ (wide_bound hrot hq hu hb))

lemma code191 {p u w : ℕ} (hp : 0<p) (hw : 0<w)
    (hu : 9*p^2 ≤ 2*u) (hm : (u:ℤ)%5=(17*(p:ℤ)^2)%5)
    (he : u^2+5*w^2=(p^2)^2*469) :
    ∃ d : ℤ, Good (p^4*191) (3*p) d u w := by
  refine ⟨-9*(p:ℤ)^2,by positivity,⟨162*(p:ℤ)^2,72*(p:ℤ)^2,by positivity,by positivity,
    by push_cast;ring,by ring⟩,hw,by omega,?_,?_,?_⟩
  · zify at hu;omega
  · nlinarith [show 0 ≤ (u:ℤ) by positivity]
  · rw [shift,he]
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    ring

lemma special191 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p)
    (hh : Hard (p^4*191)) (hn : ¬p ∣ 469) : 1 < a (p^4*191) := by
  obtain ⟨h,k,he,-,hd⟩ := rotor hp ho h5 hi
  obtain ⟨h₂,h₃⟩ := twice hp ho he hd
  have hpos := hp.pos
  have base := code191 (p:=p) (u:=17*p^2) (w:=6*p^2) hpos (by positivity) (by omega)
    (by push_cast;rfl) (by ring)
  have he' : (p:ℤ)^2=h^2+5*k^2 := by exact_mod_cast he.symm
  let H := ((h:ℤ)^2-5*k^2).natAbs
  let K := 2*h*k
  change H^2+5*K^2=(p^2)^2 at h₂
  have hle : p^2 ≤ H+3*K := by nlinarith [Nat.zero_le (H*K)]
  have hdiv : p ∣ p^2 := dvd_pow_self _ (by decide)
  by_cases hsign : (5:ℤ)*k^2 ≤ (h:ℤ)^2
  · have hH : (H:ℤ)=(h:ℤ)^2-5*k^2 := by unfold H;omega
    obtain ⟨v,z,rfl,hv,hz,hnd⟩ := rotate (u:=17) (w:=6) hp hdiv h₃ h₂ hn
    refine distinct hh base (code191 hpos hz ?_ ?_ hv) ?_
    · omega
    · change (↑(H*17+5*K*6:ℕ):ℤ)%5=_
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hH,he'];omega
    · exact fun e => hnd (e ▸ dvd_mul_of_dvd_right hdiv 17)
  · have hH : (H:ℤ)=5*(k:ℤ)^2-h^2 := by unfold H;omega
    obtain ⟨v,z,rfl,hv,hz,hnd⟩ := rotate (u:=8) (w:=9) hp hdiv h₃ h₂ hn
    refine distinct hh base (code191 hpos hz ?_ ?_ hv) ?_
    · omega
    · change (↑(H*8+5*K*9:ℕ):ℤ)%5=_
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hH,he'];omega
    · exact fun e => hnd (e ▸ dvd_mul_of_dvd_right hdiv 17)
end A282161.Rotate

namespace A282161.Rotate
open OMA.S_oeis_a282161

lemma explicit_two {n x y z w x' y' z' w' : ℕ}
    (h : P n x y z w) (h' : P n x' y' z' w') (hne : x ≠ x') : 1 < a n :=
  (Set.one_lt_ncard (finite_reps n)).mpr
    ⟨(x,y,z,w),h,(x',y',z',w'),h',fun e => hne (congrArg Prod.fst e)⟩

lemma seed23_109 : 1 < a (109^4*23) := by
  apply explicit_two (x:=11881) (y:=35643) (z:=23762) (w:=35643)
    (x':=1) (y':=41411) (z':=20709) (w':=33210)
  · exact ⟨by decide,⟨109,by decide⟩,⟨154453,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · decide

lemma seed28_67 : 1 < a (67^4*28) := by
  apply explicit_two (x:=4489) (y:=4489) (z:=4489) (w:=22445)
    (x':=1) (y':=19855) (z':=9931) (w':=8449)
  · exact ⟨by decide,⟨67,by decide⟩,⟨58357,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · decide

lemma seed79_389 : 1 < a (389^4*79) := by
  apply explicit_two (x:=151321) (y:=756605) (z:=302642) (w:=1059247)
    (x':=1) (y':=1190627) (z':=595310) (w':=192247)
  · exact ⟨by decide,⟨389,by decide⟩,⟨1967173,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · decide

lemma seed119_541 : 1 < a (541^4*119) := by
  apply explicit_two (x:=292681) (y:=2634129) (z:=292681) (w:=1756086)
    (x':=1) (y':=2669979) (z':=1334989) (w':=1132614)
  · exact ⟨by decide,⟨541,by decide⟩,⟨10829197,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · decide

lemma seed191_67 : 1 < a (67^4*191) := by
  apply explicit_two (x:=40401) (y:=22445) (z:=31423) (w:=26934)
    (x':=1) (y':=54211) (z':=27105) (w':=13242)
  · exact ⟨by decide,⟨201,by decide⟩,⟨525213,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · decide

lemma seed223_1109 : 1 < a (1109^4*223) := by
  apply explicit_two (x:=1229881) (y:=15988453) (z:=8609167) (w:=2459762)
    (x':=9) (y':=12177945) (z':=6088941) (w':=12326146)
  · exact ⟨by decide,⟨1109,by decide⟩,⟨15988453,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨3,by decide⟩,⟨333,by decide⟩,by decide⟩
  · decide

lemma seed263_829 : 1 < a (829^4*263) := by
  apply explicit_two (x:=6185169) (y:=8934133) (z:=1374482) (w:=2061723)
    (x':=25) (y':=9954222) (z':=4976887) (w':=599175)
  · exact ⟨by decide,⟨2487,by decide⟩,⟨80407197,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨5,by decide⟩,⟨2260,by decide⟩,by decide⟩
  · decide

lemma seed463_2309 : 1 < a (2309^4*463) := by
  apply explicit_two (x:=5331481) (y:=101298139) (z:=53314810) (w:=5331481)
    (x':=1) (y':=102588175) (z':=51294091) (w':=2283394)
  · exact ⟨by decide,⟨2309,by decide⟩,⟨69309253,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · decide

lemma seed703_29 : 1 < a (29^4*703) := by
  apply explicit_two (x:=841) (y:=10933) (z:=5887) (w:=18502)
    (x':=9) (y':=18813) (z':=9698) (w':=7017)
  · exact ⟨by decide,⟨29,by decide⟩,⟨10933,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨3,by decide⟩,⟨2917,by decide⟩,by decide⟩
  · decide

lemma seed860_487 : 1 < a (487^4*860) := by
  apply explicit_two (x:=948676) (y:=4269042) (z:=4269042) (w:=3320366)
    (x':=1) (y':=2695187) (z':=1347597) (w':=6268509)
  · exact ⟨by decide,⟨974,by decide⟩,⟨24191238,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · decide

lemma seed1052_607 : 1 < a (607^4*1052) := by
  apply explicit_two (x:=1473796) (y:=11053470) (z:=2210694) (w:=3684490)
    (x':=9) (y':=10115643) (z':=5057749) (w':=3860939)
  · exact ⟨by decide,⟨1214,by decide⟩,⟨37581798,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨3,by decide⟩,⟨733,by decide⟩,by decide⟩
  · decide

lemma seed703_11 : 1 < a (11^4*703) := by
  apply explicit_two (x:=121) (y:=1573) (z:=847) (w:=2662)
    (x':=1) (y':=2653) (z':=1327) (w':=1222)
  · exact ⟨by decide,⟨11,by decide⟩,⟨1573,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · decide

theorem split_seed {m p : ℕ} (hm : m ∈ seeds) (hh : Hard m)
    (hp : p.Prime) (ho : Odd p) (hi : ¬Inert p) (hl : 8388608 ≤ p^4*m)
    (h : Hard (p^4*m)) : 1 < a (p^4*m) := by
  have h5 : p ≠ 5 := by
    rintro rfl
    have : m ≤ 1052 := by simp [seeds] at hm;omega
    omega
  simp only [seeds, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim ((by decide : ¬(1%8=7 ∨ 1%32=28)) hh)
  · by_cases hd : p ∣ 109
    · have hc : p=109 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 109)] at hd
        omega
      subst p
      exact seed23_109
    exact wide_seed (t:=1) (D:=1) (u:=8) (w:=3) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 134
    · have hc : p=67 := by
        simp only [show 134=2*67 by decide,
          hp.dvd_mul,
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 67)] at hd
        rw [Nat.odd_iff] at ho
        omega
      subst p
      exact seed28_67
    exact wide_seed (t:=1) (D:=1) (u:=3) (w:=5) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 389
    · have hc : p=389 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 389)] at hd
        omega
      subst p
      exact seed79_389
    exact wide_seed (t:=1) (D:=1) (u:=12) (w:=7) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 541
    · have hc : p=541 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 541)] at hd
        omega
      subst p
      exact seed119_541
    exact wide_seed (t:=1) (D:=7) (u:=19) (w:=6) hp ho h5 hi h
      (by decide) ⟨2,72,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 469
    · have hc : p=67 := by
        simp only [show 469=7*67 by decide,
          hp.dvd_mul,
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 67)] at hd
        rcases hd with rfl|h₀
        · norm_num at hl
        exact h₀
      subst p
      exact seed191_67
    exact special191 hp ho h5 hi h hd
  · by_cases hd : p ∣ 1109
    · have hc : p=1109 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1109)] at hd
        omega
      subst p
      exact seed223_1109
    exact wide_seed (t:=1) (D:=1) (u:=33) (w:=2) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 829
    · have hc : p=829 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 829)] at hd
        omega
      subst p
      exact seed263_829
    exact wide_seed (t:=3) (D:=9) (u:=28) (w:=3) hp ho h5 hi h
      (by decide) ⟨72,162,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 2309
    · have hc : p=2309 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2309)] at hd
        omega
      subst p
      exact seed463_2309
    exact wide_seed (t:=1) (D:=1) (u:=48) (w:=1) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 3509
    · have hc : p=29 ∨ p=11 := by
        simp only [show 3509=11*11*29 by decide,
          hp.dvd_mul,
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 29)] at hd
        omega
      rcases hc with rfl|rfl
      · exact seed703_29
      · exact seed703_11
    exact wide_seed (t:=1) (D:=1) (u:=33) (w:=22) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 3896
    · have hc : p=487 := by
        simp only [show 3896=2*2*2*487 by decide,
          hp.dvd_mul,
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 487)] at hd
        rw [Nat.odd_iff] at ho
        omega
      subst p
      exact seed860_487
    exact wide_seed (t:=2) (D:=18) (u:=54) (w:=14) hp ho h5 hi h
      (by decide) ⟨12,192,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 4856
    · have hc : p=607 := by
        simp only [show 4856=2*2*2*607 by decide,
          hp.dvd_mul,
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 607)] at hd
        rw [Nat.odd_iff] at ho
        omega
      subst p
      exact seed1052_607
    exact wide_seed (t:=2) (D:=18) (u:=66) (w:=10) hp ho h5 hi h
      (by decide) ⟨12,192,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
end A282161.Rotate

namespace A282161
open OMA.S_oeis_a282161

def Critical (n : ℕ) := 8388608 ≤ n ∧ Hard n ∧
    (FourthFree n ∨ ∃ p m : ℕ, Inert p ∧ m ∈ seeds ∧ Hard m ∧ n=p^4*m)

theorem critical_iff :
    (∀ n : ℕ, 0 < n → GoalAt n) ↔ (∀ n : ℕ, Critical n → 1 < a n) := by
  constructor
  · exact fun h n hc => tail_iff.mp h n hc.1 hc.2.1
  intro h
  apply reduce_fourth
  · exact fun n hn hh hf => h n ⟨hn,hh,.inl hf⟩
  intro m hm hh p hp ho hn hh'
  by_cases hi : Inert p
  · exact h _ ⟨hn,hh',.inr ⟨p,m,hi,hm,hh,rfl⟩⟩
  exact Rotate.split_seed hm hh hp ho hi hn hh'

theorem positive_iff :
    (∀ n : ℕ, 0 < n → 0 < a n) ↔
    (∀ n ≥ 8388608, Hard n → FourthFree n → 0 < a n) := by
  constructor
  · exact fun h n hn _ _ => h n (by omega)
  intro h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hu : n<8388608
    · exact (below n hn hu).1
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      rw [count_scale]
      exact ih m (by omega) (by omega)
    by_cases hh : Hard n
    · by_cases hf : FourthFree n
      · exact h n (by omega) hh hf
      unfold FourthFree at hf
      push Not at hf
      obtain ⟨p,hp,m,rfl⟩ := hf
      have hm : 0 < m := by by_contra! hm;simp [show m=0 by omega] at hn
      have hl : m < p^4*m := by
        have := Nat.pow_le_pow_left hp.two_le 4
        nlinarith
      exact (ih m hl hm).trans_le (fourth_mono m hp.pos)
    exact (easy hn hd hh).1
end A282161

namespace A282161.Brun
open Finset

lemma powers (p : ℕ) (hp : 0<p) (k : ℕ) : p^k ∣ (p*k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    rw [Nat.mul_succ,hr,Nat.add_succ (r.succ*k) r,Nat.factorial_succ,pow_succ']
    apply Nat.mul_dvd_mul
    · rw [show r.succ*k+r+1=r.succ*(k+1) by rw [Nat.succ_eq_add_one];ring];exact dvd_mul_right _ _
    rw [← hr]
    exact ih.trans (Nat.factorial_dvd_factorial (by omega))

lemma prime_product {S : Finset ℕ} {n : ℕ} (h : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p^(n/p)) ≤ n^n := by
  have hd : (∏ p ∈ S, p^(n/p)) ∣ n.factorial := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [prod_insert hps]
      rw [Finset.forall_mem_insert] at h
      obtain ⟨hp,hs⟩ := h
      have hco : Nat.Coprime p (∏ q ∈ s, q^(n/q)) := by
        rw [hp.coprime_iff_not_dvd]
        intro hd
        obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
        exact hps (((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp
          (hp.dvd_of_dvd_pow hpq)).symm ▸ hq)
      exact (hco.pow_left _).mul_dvd_of_dvd_of_dvd
        ((powers p hp.pos _).trans (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))) (ih hs)
  exact (Nat.le_of_dvd (Nat.factorial_pos n) hd).trans (Nat.factorial_le_pow n)

lemma log_band {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ L<p ∧ p ≤ L^2) :
    (∑ p ∈ S, 1/(p:ℝ)) ≤ 4 := by
  have h₀ : (1:ℝ) < L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos h₀
  let n := L^2
  have h₁ : (0:ℝ) < (n:ℝ) := by unfold n;positivity
  have hprod : (∏ p ∈ S, (p:ℝ)^(n/p)) ≤ (n:ℝ)^n := by
    exact_mod_cast prime_product (n:=n) (fun p hp => (h p hp).1)
  have hp : ∀ p ∈ S, (0:ℝ) < p := fun p hp => by exact_mod_cast (h p hp).1.pos
  have h₂ := Real.log_le_log (prod_pos (fun p h => pow_pos (hp _ h) _)) hprod
  rw [Real.log_prod (fun p h => (pow_pos (hp _ h) _).ne'),Real.log_pow] at h₂
  have hn : Real.log n = 2*Real.log L := by unfold n; rw [Nat.cast_pow,Real.log_pow];norm_num
  rw [hn] at h₂
  apply le_of_mul_le_mul_left _ (mul_pos h₁ hlog)
  rw [mul_sum]
  calc
    _ ≤ 2*(∑ p ∈ S, Real.log ((p:ℝ)^(n/p))) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro p hps
      obtain ⟨hp',hpl,hpn⟩ := h p hps
      have h₃ : n ≤ 2*(n/p)*p := by
        have he := Nat.div_add_mod n p
        have hh := Nat.mod_lt n hp'.pos
        have h₄ := Nat.div_pos (show p ≤ n from hpn) hp'.pos
        nlinarith
      have h₄ : (n:ℝ) ≤ 2*(↑(n/p):ℝ)*p := by exact_mod_cast h₃
      have h₅ : Real.log L ≤ Real.log p :=
        Real.log_le_log (by linarith) (by exact_mod_cast hpl.le)
      rw [Real.log_pow,← mul_div_assoc,mul_one,div_le_iff₀ (hp _ hps)]
      calc
        _ ≤ 2*(↑(n/p):ℝ)*p*Real.log p := by gcongr
        _ = _ := by ring
    _ ≤ _ := by linarith
end A282161.Brun

namespace A282161.Brun
open Finset

structure Rule where
  bad : ℕ → Finset ℕ
  size : ∀ p, (bad p).card ≤ 4
  small : ∀ p, ∀ r ∈ bad p, r<p

def valid (p : ℕ) := p.Prime ∧ 11 ≤ p

namespace Rule
variable (f : Rule)

noncomputable def δ (p : ℕ) : ℝ := (f.bad p).card / (p:ℝ)
noncomputable def W (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1-f.δ p)
noncomputable def F (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1+2*f.δ p)

lemma nonneg (p : ℕ) : 0 ≤ f.δ p := by unfold δ; positivity

lemma half {p : ℕ} (hp : valid p) : f.δ p ≤ 1/2 := by
  have h : (11:ℝ) ≤ p := by exact_mod_cast hp.2
  have h' : ((f.bad p).card:ℝ) ≤ 4 := by exact_mod_cast f.size p
  rw [δ,div_le_div_iff₀ (by linarith : (0:ℝ)<p) (by norm_num)]
  linarith

lemma weight_pos {S : Finset ℕ} (h : ∀ p ∈ S, valid p) : 0 < f.W S :=
  prod_pos fun p hp => by linarith [f.half (h p hp)]

lemma weight_le (S : Finset ℕ) (h : ∀ p ∈ S, valid p) : f.W S ≤ 1 := by
  unfold W
  exact prod_le_one (fun p hp => by linarith [f.half (h p hp)])
    (fun p _ => by linarith [f.nonneg p])

lemma one_le (S : Finset ℕ) : 1 ≤ f.F S :=
  one_le_prod (fun p _ => by linarith [f.nonneg p])

lemma bound {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ)
    (h : ∀ p ∈ S, valid p ∧ L<p ∧ p ≤ L^2) :
    f.F S ≤ 2^192*f.W S := by
  have hs : (∑ p ∈ S, 6*f.δ p) ≤ 96 := by
    have hl := log_band hL S (fun p hp => ⟨(h p hp).1.1,(h p hp).2⟩)
    calc
      _ ≤ ∑ p ∈ S, 24*(1/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        rw [δ,← mul_div_assoc,← mul_div_assoc]
        have : ((f.bad p).card:ℝ) ≤ 4 := by exact_mod_cast f.size p
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by rw [← mul_sum];linarith
  have he : Real.exp 96 ≤ 2^192 := by
    rw [show (96:ℝ)=↑(96:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul,
        show 192=2*96 by decide,pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc
    f.F S ≤ ∏ p ∈ S, (Real.exp (6*f.δ p)*(1-f.δ p)) := by
      apply prod_le_prod
      · intro p _; linarith [f.nonneg p]
      intro p hp
      have hp' := f.half (h p hp).1
      have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (6*f.δ p))
        (by linarith : 0 ≤ 1-f.δ p)
      nlinarith [f.nonneg p]
    _ = Real.exp (∑ p ∈ S, 6*f.δ p)*f.W S := by rw [prod_mul_distrib,Real.exp_sum,W]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hs).trans he)
      (f.weight_pos (fun p hp => (h p hp).1)).le

end Rule
end A282161.Brun

namespace A282161.Brun.Rule
open Finset
variable (f : Rule)

def sift (N M a : ℕ) (S : Finset ℕ) := (range N).filter fun x =>
  x ≡ a [MOD M] ∧ ∀ p ∈ S, x%p ∉ f.bad p

noncomputable def diff (N M a : ℕ) (S : Finset ℕ) : ℝ :=
  (f.sift N M a S).card - (N:ℝ)/M*f.W S

lemma base (N M a : ℕ) (hm : 0 < M) : |f.diff N M a ∅| ≤ 1 := by
  let R := f.sift N M a ∅
  have hl : (range (N/M)).card ≤ R.card := by
    apply card_le_card_of_injOn (fun i => M*i+a%M)
    · intro i hi
      have h := mem_range.mp hi
      have h' := (Nat.le_div_iff_mul_le hm).mp (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul,mul_comm i] at h'
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;have := Nat.mod_lt a hm;omega),
        by simp [Nat.ModEq],by simp⟩
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel e)
  have hu : R.card ≤ (range (N/M+1)).card := by
    apply card_le_card_of_injOn (·/M)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hi).1).le))
    intro i hi j hj e
    have ei : i%M=a%M := (mem_filter.mp hi).2.1
    have ej : j%M=a%M := (mem_filter.mp hj).2.1
    have h := Nat.div_add_mod i M
    change i/M=j/M at e
    rwa [e,ei,← ej,Nat.div_add_mod,eq_comm] at h
  rw [card_range] at hl hu
  have h₁ : R.card*M ≤ N+M := by nlinarith [Nat.div_mul_le_self N M]
  have h₂ : N ≤ R.card*M+M := by
    have := Nat.div_add_mod N M
    nlinarith [Nat.mod_lt N hm]
  have hpos : (0:ℝ)<M := by exact_mod_cast hm
  have h₁' : (R.card:ℝ)*M ≤ N+M := by exact_mod_cast h₁
  have h₂' : (N:ℝ) ≤ R.card*(M:ℝ)+M := by exact_mod_cast h₂
  rw [diff,W,prod_empty,mul_one,abs_le]
  change -1 ≤ (R.card:ℝ)-N/M ∧ (R.card:ℝ)-N/M ≤ 1
  constructor <;> field_simp <;> linarith

lemma sift_add (N M a : ℕ) (S : Finset ℕ) {p : ℕ} (co : M.Coprime p) :
    (f.sift N M a (insert p S)).card +
      ∑ r ∈ f.bad p, (f.sift N (M*p) (Nat.chineseRemainder co a r).val S).card =
        (f.sift N M a S).card := by
  let R := f.sift N M a S
  let T := R.filter (fun i => i%p ∈ f.bad p)
  have he : (f.sift N M a (insert p S))=R.filter (fun i => i%p ∉ f.bad p) := by
    ext i
    simp only [R,sift,mem_filter,forall_mem_insert]
    tauto
  have hT : Set.MapsTo (fun i => i%p) ↑T ↑(f.bad p) := fun _ h => (mem_filter.mp h).2
  have hf (r : ℕ) (hr : r ∈ f.bad p) :
      f.sift N (M*p) (Nat.chineseRemainder co a r).val S = T.filter (fun i => i%p=r) := by
    obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder co a r
    change b % p = r%p at hb'
    rw [Nat.mod_eq_of_lt (f.small p r hr)] at hb'
    ext i
    simp only [sift,mem_filter,Nat.modEq_and_modEq_iff_modEq_mul co |>.symm,T,R]
    unfold Nat.ModEq at *
    rw [hb,hb']
    constructor
    · rintro ⟨h,⟨e,e'⟩,h'⟩
      exact ⟨⟨⟨h,e,h'⟩,e'.symm ▸ hr⟩,e'⟩
    · rintro ⟨⟨⟨h,e,h'⟩,-⟩,e'⟩
      exact ⟨h,⟨e,e'⟩,h'⟩
  have hs := card_eq_sum_card_fiberwise hT
  rw [he,sum_congr rfl (fun i h => congrArg Finset.card (hf i h)),← hs,add_comm]
  exact card_filter_add_card_filter_not (s:=R) (fun i => i%p ∈ f.bad p)

lemma recurrence (N M a : ℕ) {S : Finset ℕ} {p : ℕ} (co : M.Coprime p) (hp : p∉S) :
    f.diff N M a (insert p S) =
    f.diff N M a S - ∑ r ∈ f.bad p, f.diff N (M*p) (Nat.chineseRemainder co a r).val S := by
  have h := f.sift_add N M a S co
  simp only [diff,W,prod_insert hp,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← h, Nat.cast_add,Nat.cast_sum,Nat.cast_mul,δ]
  ring

lemma expand {N M a p : ℕ} {S : Finset ℕ} {x y : ℝ} (co : M.Coprime p) (hp : p∉S)
    (h₁ : |f.diff N M a S| ≤ x)
    (h₂ : ∀ r : ℕ, |f.diff N (M*p) r S| ≤ y) :
    |f.diff N M a (insert p S)| ≤ x+(f.bad p).card*y := by
  rw [f.recurrence _ _ _ co hp]
  refine (abs_sub _ _).trans (add_le_add h₁ ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul] using
    (sum_le_card_nsmul (f.bad p)
      (fun r => |f.diff N (M*p) (Nat.chineseRemainder co a r).val S|) y (fun r _ => h₂ _))

end A282161.Brun.Rule

namespace A282161.Brun.Rule
open Finset
variable (f : Rule)

lemma weight_union {A S : Finset ℕ} (h : Disjoint A S) :
    f.W (A ∪ S) = f.W A * f.W S := prod_union h

lemma start_layer {A S : Finset ℕ} {N M a : ℕ} {ε : ℝ}
    (ha : ∀ p ∈ A, valid p) (hs : ∀ p ∈ S, valid p) (hd : Disjoint A S)
    (hε : 0 ≤ ε) (h : |f.diff N M a S| ≤ ε*((N:ℝ)/M*f.W S)) :
    |f.diff N M a (A ∪ S)| ≤ (ε+1)*f.F A*((N:ℝ)/M*f.W S) := by
  have h₀ : 0 ≤ (N:ℝ)/M := by positivity
  have h₁ := f.weight_pos ha
  have h₂ := f.weight_pos hs
  have h₃ := f.weight_le A ha
  have h₄ := f.one_le A
  have hle : f.sift N M a (A ∪ S) ⊆ f.sift N M a S := by
    intro i h
    obtain ⟨h,h',h''⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h,h',fun p hp => h'' p (mem_union_right A hp)⟩
  have hcard : ((f.sift N M a (A ∪ S)).card:ℝ) ≤ (f.sift N M a S).card :=
    by exact_mod_cast card_le_card hle
  have h₅ : (N:ℝ)/M*(f.W A*f.W S) ≤ N/M*f.W S := by
    rw [show (N:ℝ)/M*(f.W A*f.W S)=f.W A*(N/M*f.W S) by ring]
    exact mul_le_of_le_one_left (by positivity) h₃
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity : 0 ≤ ε+1) h₄) (by positivity))
  rw [diff,f.weight_union hd,abs_le]
  rw [diff,abs_le] at h
  constructor
  · linarith [show 0 ≤ ((f.sift N M a (A ∪ S)).card:ℝ) by positivity,
      show 0 ≤ ε*(N/M*f.W S) by positivity]
  · linarith [show 0 ≤ (N:ℝ)/M*(f.W A*f.W S) by positivity]

def primeTo (M : ℕ) (S : Finset ℕ) := ∀ p ∈ S, M.Coprime p

def Accurate (N B : ℕ) (ε : ℝ) (S : Finset ℕ) := ∀ M a : ℕ, 0 < M → primeTo M S →
  M*B ≤ N → |f.diff N M a S| ≤ ε*((N:ℝ)/M*f.W S)

lemma layer {S : Finset ℕ} {N B Z : ℕ} {ε : ℝ} (hs : ∀ p ∈ S, valid p) (hz : 0<Z)
    (hε : 0 ≤ ε) (h : f.Accurate N B ε S) (k : ℕ)
    (A : Finset ℕ) (ha : ∀ p ∈ A, valid p ∧ p ≤ Z) (hd : Disjoint A S)
    (M a : ℕ) (hm : 0<M) (hc : primeTo M (A ∪ S)) (hn : M*(B*Z^k) ≤ N) :
    |f.diff N M a (A ∪ S)| ≤ (ε+(1/2:ℝ)^k)*f.F A*((N:ℝ)/M*f.W S) := by
  induction k generalizing A M a with
  | zero =>
    rw [pow_zero]
    rw [pow_zero,mul_one] at hn
    exact f.start_layer (fun p hp => (ha p hp).1) hs hd hε
      (h M a hm (fun p hp => hc p (mem_union_right _ hp)) hn)
  | succ k ih =>
    induction A using Finset.induction_on with
    | empty =>
      rw [empty_union] at hc ⊢
      have hs' := f.weight_pos hs
      have hB : M*B ≤ N := le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _
        (pow_pos (hz) _))) hn
      rw [F,prod_empty,mul_one]
      exact (h M a hm hc hB).trans (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (1/2:ℝ)^(k+1) by positivity]) (by positivity))
    | @insert p A hp iA =>
      have hp' := ha p (mem_insert_self p _)
      have ha' := fun q (hq : q ∈ A) => ha q (mem_insert_of_mem hq)
      have hd' : Disjoint A S := Disjoint.mono_left (subset_insert _ _) hd
      have hpS := disjoint_left.mp hd (mem_insert_self p A)
      rw [insert_union] at hc ⊢
      have co := hc p (mem_insert_self _ _)
      have hc' : primeTo M (A ∪ S) := fun q hq => hc q (mem_insert_of_mem hq)
      have hcp : primeTo (M*p) (A ∪ S) := by
        intro q hq
        have hne : p≠q := by rintro rfl; simp [hp,hpS] at hq
        have hpr : q.Prime := (mem_union.mp hq).elim (fun hq => (ha' _ hq).1.1) (fun hq => (hs _ hq).1)
        exact (hc' q hq).mul_left ((Nat.coprime_primes hp'.1.1 hpr).mpr hne)
      have hn' : M*p*(B*Z^k) ≤ N := by
        calc
          _ ≤ M*Z*(B*Z^k) := by have := hp'.2;gcongr
          _ = M*(B*Z^(k+1)) := by ring
          _ ≤ _ := hn
      have hpos := hp'.1.1.pos
      have h₁ := iA ha' hd' hc'
      have h₂ := fun r => ih A ha' hd' (M*p) r (by positivity) hcp hn'
      refine (f.expand co (by simp [hp,hpS]) h₁ h₂).trans ?_
      have hs' := f.weight_pos hs
      have hf := f.one_le A
      have hpδ := f.nonneg p
      have he : ((f.bad p).card:ℝ)*((ε+(1/2:ℝ)^k)*f.F A*(N/(↑(M*p):ℝ)*f.W S)) =
          f.δ p*((ε+(1/2:ℝ)^k)*f.F A*(N/M*f.W S)) := by
        rw [δ,Nat.cast_mul];ring
      rw [he,show f.F (insert p A)=(1+2*f.δ p)*f.F A from prod_insert hp,pow_succ]
      have : 0 ≤ f.F A := by linarith
      linarith only [show 0 ≤ f.δ p*ε*f.F A*(N/M*f.W S) by positivity]
end A282161.Brun.Rule

namespace A282161.Brun
open Finset

def height : ℕ → ℕ
  | 0 => 2
  | i+1 => height i ^ 2

lemma ge_two (i : ℕ) : 2 ≤ height i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [height];nlinarith

noncomputable def err (j : ℕ) := (1/2:ℝ)^(256*j+1)

lemma small_error (j : ℕ) : (err (j+1)+(1/2:ℝ)^(256*(j+1)))*2^192 ≤ err j := by
  unfold err
  rw [show 256*(j+1)=256*j+256 by ring,pow_succ,pow_add,pow_succ _ (256*j)]
  have : 0 ≤ (1/2:ℝ)^(256*j) := by positivity
  norm_num
  linarith

lemma lower (j : ℕ) : 1 ≤ err j * (↑(2^(512*(j+2)):ℕ):ℝ) := by
  unfold err
  rw [Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
  all_goals
    rw [inv_mul_eq_div,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

namespace Rule
variable (f : Rule)

theorem accurate (i j N : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, valid p ∧ p ≤ height i) :
    f.Accurate N (height i ^ (512*(j+2))) (err j) S := by
  induction i generalizing j S with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨⟨-,h₁⟩,h₂⟩ := hS _ hp
      change p≤2 at h₂
      omega
    subst S
    intro M a hm _ hn
    refine (f.base N M a hm).trans ?_
    rw [W,prod_empty,mul_one]
    refine (lower _).trans (mul_le_mul_of_nonneg_left ?_ (by unfold err;positivity))
    rw [le_div_iff₀ (by exact_mod_cast hm : (0:ℝ)<M),mul_comm,← Nat.cast_mul]
    exact_mod_cast hn
  | succ i ih =>
    let L := height i
    let A := S.filter (fun p => L<p)
    let T := S.filter (fun p => ¬L<p)
    have hl : 2≤L := ge_two _
    have hA : ∀ p ∈ A, valid p ∧ L<p ∧ p ≤ L^2 := by
      intro p h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      exact ⟨(hS _ h).1,h',(hS _ h).2⟩
    have hT : ∀ p ∈ T, valid p ∧ p ≤ L := by
      intro p h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      exact ⟨(hS _ h).1,le_of_not_gt h'⟩
    have hd : Disjoint A T := disjoint_left.mpr
      (fun p hp hp' => (mem_filter.mp hp').2 (mem_filter.mp hp).2)
    have e : S=A ∪ T := (filter_union_filter_not_eq _ _).symm
    rw [e,height]
    intro M a hm hc hn
    have he : L^(512*(j+1+2))*(L^2)^(256*(j+1)) = (L^2)^(512*(j+2)) := by
      rw [← pow_mul,← pow_mul,← pow_add]
      rw [show 512*(j+1+2)+2*(256*(j+1))=2*(512*(j+2)) by ring]
    have hk := f.layer (fun p hp => (hT p hp).1)
      (by positivity : 0<L^2) (by unfold err;positivity) (ih (j+1) T hT)
      (256*(j+1)) A (fun p hp => ⟨(hA p hp).1,(hA p hp).2.2⟩) hd M a hm hc (by rw [he];exact hn)
    have h₁ := f.weight_pos (fun p hp => (hA p hp).1)
    have h₂ := f.weight_pos (fun p hp => (hT p hp).1)
    have hb := f.bound hl A hA
    refine hk.trans ?_
    calc
      _ ≤ (err (j+1)+(1/2:ℝ)^(256*(j+1)))*(2^192*f.W A)*(N/M*f.W T) := by
        have : 0 ≤ err (j+1) := by unfold err;positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (add_nonneg this (pow_nonneg (by norm_num) _))) (by positivity)
      _ = ((err (j+1)+(1/2:ℝ)^(256*(j+1)))*2^192)*(N/M*(f.W A*f.W T)) := by ring
      _ ≤ _ := by rw [f.weight_union hd];exact mul_le_mul_of_nonneg_right (small_error j) (by positivity)

theorem survive (i : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, valid p ∧ p ≤ height i) :
    ∃ a < height i ^ 1024, ∀ p ∈ S, a%p ∉ f.bad p := by
  let N := height i ^ 1024
  have h := f.accurate i 0 N S hS 1 0 (by decide) (fun _ _ => Nat.coprime_one_left _) (by rw [one_mul])
  have h₁ : 0<height i := lt_of_lt_of_le (by decide) (ge_two _)
  have h₂ : 0<N := by unfold N;positivity
  have h₃ := f.weight_pos (fun p hp => (hS p hp).1)
  have h₄ : (0:ℝ)<(N:ℝ)*f.W S := by positivity
  rw [diff,abs_le,err,Nat.cast_one,div_one,show 256*0+1=1 by decide,pow_one] at h
  have hp : (0:ℝ) < (f.sift N 1 0 S).card := by linarith
  obtain ⟨a,ha⟩ := card_pos.mp (by exact_mod_cast hp : 0 < (f.sift N 1 0 S).card)
  exact ⟨a,mem_range.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2.2⟩
end Rule
end A282161.Brun

namespace A282161.Brun
open Finset Polynomial

lemma height_bound {z : ℕ} (hz : 2≤z) : ∃ i, z ≤ height i ∧ height i ≤ z^2 := by
  have h : ∃ i, z ≤ height i := by
    have h' (i : ℕ) : i+2 ≤ height i := by
      induction i with
      | zero => exact le_rfl
      | succ i ih => rw [height];nlinarith
    exact ⟨z,by have := h' z;omega⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases e : Nat.find h with
  | zero => rw [height];nlinarith
  | succ i =>
    have hl : ¬z ≤ height i := Nat.find_min h (by omega : i < Nat.find h)
    rw [height]
    exact Nat.pow_le_pow_left (le_of_not_ge hl) 2

lemma qualify {p : ℕ} (hp : Inert p) : valid p := by
  refine ⟨hp.1,?_⟩
  have hl := inert_large hp
  have h := hp.2
  by_contra! h'
  interval_cases p <;> first | exact (by decide : ¬Nat.Prime _) hp.1 | norm_num at h

def banned (m n p : ℕ) :=
  (range p).filter fun i => m*(1+90*i)^4 ≡ 5*n [MOD p]

lemma banned_count {p m : ℕ} (hp : Inert p) (hm : Root m) (n : ℕ) :
    (banned m n p).card ≤ 4 := by
  classical
  let : Fact p.Prime := ⟨hp.1⟩
  let b := (↑(5*n:ℕ) : ZMod p)/m
  have hs : (nthRootsFinset 4 b).card ≤ 4 :=
    (@Multiset.toFinset_card_le _ (Classical.decEq _) _).trans (card_nthRoots 4 b)
  have hm' : (m : ZMod p) ≠ 0 := fun e =>
    no_inert_root hm hp ((ZMod.natCast_eq_zero_iff _ _).mp e)
  refine le_trans ?_ hs
  apply card_le_card_of_injOn (fun i => (↑(1+90*i:ℕ) : ZMod p))
  · intro i hi
    apply (mem_nthRootsFinset (by decide : 0<4) b).mpr
    rw [eq_div_iff hm',mul_comm]
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (mem_filter.mp hi).2
    push_cast at h ⊢
    exact h
  intro i hi j hj e
  have h90 : (↑(90:ℕ) : ZMod p) ≠ 0 :=
    fun e => inert90 hp ((ZMod.natCast_eq_zero_iff _ _).mp e)
  simp only [Nat.cast_add,Nat.cast_mul] at e
  have e' := mul_left_cancel₀ h90 (add_left_cancel e)
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp e').eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)

lemma avoid {m z : ℕ} (hz : 2≤z) (hm : Root m) (n : ℕ) :
    ∃ i < z^2048, ∀ p ≤ z, Inert p → ¬(m*(1+90*i)^4 ≡ 5*n [MOD p]) := by
  classical
  let f : Rule := {
    bad := fun p => if Inert p then banned m n p else ∅
    size := by
      intro p
      split
      · exact banned_count ‹_› hm n
      · simp
    small := by
      intro p r hr
      split at hr
      · exact mem_range.mp (mem_filter.mp hr).1
      · simp at hr }
  let S := (range (z+1)).filter Inert
  obtain ⟨j,h₁,h₂⟩ := height_bound hz
  have hS : ∀ p ∈ S, valid p ∧ p ≤ height j := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact ⟨qualify hp',le_trans (Nat.le_of_lt_succ (mem_range.mp hp)) h₁⟩
  obtain ⟨i,hi,hs⟩ := f.survive j S hS
  have hl : height j^1024 ≤ z^2048 := by
    rw [show 2048=2*1024 by decide,pow_mul]
    exact Nat.pow_le_pow_left h₂ _
  refine ⟨i,hi.trans_le hl,?_⟩
  intro p hp hpin he
  have hn := hs p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hp),hpin⟩)
  simp only [f,if_pos hpin] at hn
  have hc : i%p ≡ i [MOD p] := by simp [Nat.ModEq]
  exact hn (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpin.1.pos),
    ((((hc.mul_left 90).add_left 1).pow 4).mul_left m).trans he⟩)
end A282161.Brun

namespace A282161.Brun
open OMA.S_oeis_a282161
def cost (z : ℕ) := 8388608*(90*z^2048)^4

lemma tight {n : ℕ} (hn : 8388608 ≤ n) :
    ∃ z : ℕ, 1 ≤ z ∧ n < (z+1)^8242 ∧ (z=1 ∨ cost z ≤ n) := by
  obtain ⟨z,_,hp,hmax⟩ := round_down 1 1 (by decide) (fun z => 0<z ∧ (z=1 ∨ cost z ≤ n))
    ⟨by decide,.inl rfl⟩ n (by
      rintro x ⟨-,rfl|hx⟩
      · omega
      unfold cost at hx
      have h := Nat.le_self_pow (by decide : 2048≠0) x
      have := Nat.le_self_pow (by decide : 4≠0) (90*x^2048)
      omega)
  refine ⟨z,hp.1,?_,hp.2⟩
  have hcost : n < cost (z+1) := lt_of_not_ge fun h => hmax ⟨by omega,.inr h⟩
  exact hcost.trans_le (by
    unfold cost
    rw [mul_pow,← mul_assoc,← pow_mul,show 8242=50+2048*4 by decide,pow_add]
    apply Nat.mul_le_mul_right
    exact le_trans (by decide : 8388608*90^4 ≤ 2^50)
      (Nat.pow_le_pow_left (by have := hp.1;omega) 50))

theorem preliminary {n z : ℕ} (hz : 2 ≤ z) (hn : cost z ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ≤ z, Inert p → ¬p ∣ k := by
  obtain ⟨t,D,ht,hm,h9,hb⟩ := bounded_shifts n
  obtain ⟨i,hi,hp⟩ := avoid hz hm n
  let c := 1+90*i
  have hc : c ≡ 1 [MOD 90] := by unfold c Nat.ModEq; omega
  have hpc : 0 < c := by unfold c; omega
  have hl : 8388608*c^4 ≤ n := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 4)) hn
    unfold c
    omega
  let m := 5*t^4+D^2
  have he : 5*(t*c)^4+(D*c^2)^2=m*c^4 := by unfold m; ring
  have hbd : m*c^4+27*(D*c^2)^2 < 5*n := by
    rw [show m*c^4+27*(D*c^2)^2=(5*t^4+28*D^2)*c^4 by unfold m; ring]
    have he' := Nat.mul_lt_mul_of_pos_right hb (pow_pos hpc 4)
    linarith
  have hmod : m*c^4 ≡ 5*n [MOD 9] := by
    have h := ((hc.of_dvd (by decide : 9 ∣ 90)).pow 4).mul_left m
    rw [one_pow,mul_one] at h
    exact h.trans h9
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : m*c^4 ≤ 5*n)).mp hmod
  have heq : m*c^4+9*k=5*n := by omega
  refine ⟨t*c,D*c^2,k,⟨pair_scale ht hc,by rw [he,heq],by omega,by omega⟩,?_⟩
  intro p hps hin hd
  apply hp p hps hin
  change m*c^4 ≡ 5*n [MOD p]
  rw [← heq]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 9)).symm.add_left (m*c^4)

def Rough (n k : ℕ) : Prop := ∀ p : ℕ, Inert p → p ∣ k → n < p^8242

theorem rough_test {n : ℕ} (hn : 8388608 ≤ n) :
    ∃ t D k, Test n t D k ∧ Rough n k := by
  obtain ⟨z,hz,hu,he⟩ := tight hn
  have h : ∃ t D k, Test n t D k ∧ ∀ p ≤ z, Inert p → ¬p ∣ k := by
    by_cases h : z=1
    · obtain ⟨t,D,k,ht⟩ := available n hn
      exact ⟨t,D,k,ht,fun p hp hi => by have := inert_large hi;omega⟩
    exact preliminary (by omega : 2≤z) (he.resolve_left h)
  obtain ⟨t,D,k,ht,hk⟩ := h
  refine ⟨t,D,k,ht,fun p hp hd => hu.trans_le (Nat.pow_le_pow_left ?_ _)⟩
  exact Nat.lt_of_not_ge fun h => hk _ h hp hd

lemma length_limit {n k : ℕ} (hk : 0 < k) (hkn : k≤n) (hr : Rough n k)
    (l : List ℕ) (hi : ∀ p ∈ l, Inert p) (hd : l.prod ∣ k) : l.length < 8242 := by
  by_cases he : l=[]
  · simp [he]
  have hne : l.toFinset.Nonempty := by simpa [Finset.nonempty_iff_ne_empty] using he
  let p := l.toFinset.min' hne
  have hp : p ∈ l := List.mem_toFinset.mp (Finset.min'_mem _ _)
  have hle : ∀ i ∈ l, p ≤ i := fun i h => Finset.min'_le _ _ (List.mem_toFinset.mpr h)
  have h : n < p^8242 := hr p (hi _ hp) ((List.dvd_prod hp).trans hd)
  have hprod : p^l.length ≤ l.prod := by
    have hl := List.prod_le_prod' (l:=l) (f:=fun _ => p) (g:=id) hle
    simpa using hl
  by_contra! hlen
  exact h.not_ge ((Nat.pow_le_pow_right (hi _ hp).1.pos hlen).trans
    (hprod.trans ((Nat.le_of_dvd hk hd).trans hkn)))

def FewInert (k : ℕ) : Prop :=
  ∀ l : List ℕ, (∀ p ∈ l, Inert p) → l.prod ∣ k → l.length < 8242

theorem rough_obstruction {n : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (ha : a n ≤ 1) :
    ∃ t D k, Test n t D k ∧ Rough n k ∧ FewInert k ∧ Blocked k := by
  obtain ⟨t,D,k,ht,hr⟩ := rough_test hn
  refine ⟨t,D,k,ht,hr,?_,must_be_blocked hh ha ht⟩
  exact length_limit ht.2.2.2 (by have := ht.2.1; omega) hr

theorem reduce_rough (h : ∀ n : ℕ, Critical n →
    (∃ t D k, Test n t D k ∧ Rough n k ∧ FewInert k ∧ Blocked k) → 1 < a n) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply critical_iff.mpr
  intro n hc
  by_contra! ha
  exact (h n hc (rough_obstruction hc.1 hc.2.1 ha)).not_ge ha
end A282161.Brun

namespace A282161.Brun.Rule
open Finset
variable (f : Rule)

def den (h : ℕ) := (h+7)*(h+8)*(h+9)*(h+10)

lemma prod_lower (S : Finset ℕ) (hs : ∀ p ∈ S, valid p) :
    1 ≤ den S.card*f.W S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · let p := S.max' he
      have hp : p ∈ S := max'_mem _ _
      have hv := hs p hp
      have h₀ : S.card+10 ≤ p := by
        have h₁ : S ⊆ Icc 11 p := fun q hq => mem_Icc.mpr ⟨(hs q hq).2,le_max' _ _ hq⟩
        have h₂ := card_le_card h₁
        rw [Nat.card_Icc] at h₂
        have := hv.2
        omega
      let T := S.erase p
      have ht : ∀ q ∈ T, valid q := fun q hq => hs _ (mem_erase.mp hq).2
      have hsub : T ⊂ S := erase_ssubset hp
      have h := ih T hsub ht
      have heq : S.card = T.card+1 := (card_erase_add_one hp).symm
      have hpp : (0:ℝ)<p := by exact_mod_cast hv.1.pos
      have hp' : (T.card:ℝ)+11 ≤ p := by exact_mod_cast (show T.card+11 ≤ p by omega)
      have hδ : ((T.card:ℝ)+11)*(1-f.δ p) ≥ (T.card:ℝ)+7 := by
        rw [δ]
        have hc : ((f.bad p).card:ℝ) ≤ 4 := by exact_mod_cast f.size p
        field_simp
        nlinarith
      have hden : (den T.card:ℝ) ≤ den S.card*(1-f.δ p) := by
        rw [heq]
        unfold den
        push_cast
        convert mul_le_mul_of_nonneg_left hδ
          (show 0 ≤ ((T.card:ℝ)+8)*((T.card:ℝ)+9)*((T.card:ℝ)+10) by positivity) using 1 <;> first | rfl | ring
      have hw : f.W S=(1-f.δ p)*f.W T := by
        exact (prod_erase_mul _ _ hp).symm.trans (mul_comm _ _)
      rw [hw,← mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_right hden (f.weight_pos ht).le)
    · rw [not_nonempty_iff_eq_empty.mp he]
      norm_num [den,W]

lemma lower_sieve (i : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, valid p ∧ p ≤ height i)
    (N : ℕ) (hn : height i^1024 ≤ N) :
    N ≤ 2*(S.card+10)^4*(f.sift N 1 0 S).card := by
  have h := f.accurate i 0 N S hS 1 0 (by decide) (fun _ _ => Nat.coprime_one_left _)
    (by rw [one_mul]; exact hn)
  rw [diff,abs_le,err,Nat.cast_one,div_one,show 256*0+1=1 by decide,pow_one] at h
  have hl := f.prod_lower S (fun p hp => (hS p hp).1)
  have hd : den S.card ≤ (S.card+10)^4 := by
    unfold den
    rw [show (S.card+10)^4=(S.card+10)*(S.card+10)*(S.card+10)*(S.card+10) by ring]
    gcongr <;> omega
  have hd' : (den S.card:ℝ) ≤ ((S.card:ℝ)+10)^4 := by exact_mod_cast hd
  have h₁ := hl.trans (mul_le_mul_of_nonneg_right hd' (f.weight_pos (fun p hp => (hS p hp).1)).le)
  have h₂ : (N:ℝ)*f.W S ≤ 2*(f.sift N 1 0 S).card := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ N)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ ((S.card:ℝ)+10)^4)
  have : (N:ℝ) ≤ 2*((S.card:ℝ)+10)^4*(f.sift N 1 0 S).card := by linarith only [h₃,h₄]
  exact_mod_cast this
end A282161.Brun.Rule

namespace A282161.Brun.Rule
open Finset
variable (f : Rule)

lemma tail_count {L Z p : ℕ} (hp : Z ≤ p) (hz : 0<Z) (hl : 0<L)
    (r : ℕ) (S : Finset ℕ) :
    (f.sift (Z*L) (1*p) r S).card ≤ 2*L := by
  have h : f.sift (Z*L) (1*p) r S ⊆ f.sift (Z*L) (1*p) r ∅ := by
    intro i hi
    obtain ⟨h,h',-⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,h',by simp⟩
  refine (card_le_card h).trans ?_
  rw [one_mul]
  have hb := f.base (Z*L) p r (by omega)
  rw [diff,abs_le,W,prod_empty,mul_one,Nat.cast_mul] at hb
  have hle : (Z:ℝ)*L/p ≤ L := by
    have hp' : (Z:ℝ) ≤ p := by exact_mod_cast hp
    rw [div_le_iff₀ (by exact_mod_cast (show 0<p by omega) : (0:ℝ)<p),mul_comm]
    gcongr
  have hi : (1:ℝ)≤L := by exact_mod_cast hl
  exact_mod_cast (show ((f.sift (Z*L) p r ∅).card:ℝ) ≤ 2*L by linarith)

lemma tail_loss {L Z : ℕ} (hz : 0<Z) (hl : 0<L) (S A : Finset ℕ) (ha : ∀ p ∈ A, Z ≤ p) :
    (f.sift (Z*L) 1 0 S).card ≤ (f.sift (Z*L) 1 0 (A ∪ S)).card+A.card*(8*L) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have h₁ := ih (fun q hq => ha _ (mem_insert_of_mem hq))
    have co := Nat.coprime_one_left p
    have h := f.sift_add (Z*L) 1 0 (A ∪ S) co
    have hh : (∑ r ∈ f.bad p,
        (f.sift (Z*L) (1*p) (Nat.chineseRemainder co 0 r).val (A ∪ S)).card) ≤ 8*L := by
      refine (sum_le_card_nsmul _ _ (2*L) (fun r _ => f.tail_count
        (ha _ (mem_insert_self p A)) hz hl _ _)).trans ?_
      rw [smul_eq_mul]
      nlinarith [f.size p]
    rw [insert_union,card_insert_of_notMem hp,Nat.succ_mul]
    omega

def cutoff (h : ℕ) := 32*(h+10)^5

theorem polynomial (S : Finset ℕ) (hs : ∀ p ∈ S, valid p) :
    ∃ i < (cutoff S.card)^2048, ∀ p ∈ S, i%p ∉ f.bad p := by
  have hcut : 2 ≤ cutoff S.card := by
    unfold cutoff
    have : 0 < (S.card+10)^5 := by positivity
    omega
  obtain ⟨j,hj,hj'⟩ := height_bound hcut
  let Z := height j
  let L := Z^1023
  have hz : 0<Z := by unfold Z;omega
  have hl : 0<L := by unfold L;positivity
  let A := S.filter (fun p => ¬p≤Z)
  let T := S.filter (fun p => p≤Z)
  have hT : ∀ p ∈ T, valid p ∧ p ≤ height j :=
    fun p h => ⟨hs _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hA : ∀ p ∈ A, Z ≤ p := fun p h => le_of_not_ge (mem_filter.mp h).2
  have hN : Z*L=height j^1024 := (pow_succ' Z 1023).symm
  have h₁ := f.lower_sieve j hT (Z*L) hN.ge
  have h₂ := f.tail_loss hz hl T A hA
  have h₃ : 16*(T.card+10)^4*A.card < Z := by
    have ht : T.card ≤ S.card := card_le_card (filter_subset _ _)
    have ha : A.card ≤ S.card := card_le_card (filter_subset _ _)
    refine lt_of_lt_of_le ?_ hj
    unfold cutoff
    calc
      _ ≤ 16*(S.card+10)^4*S.card := by gcongr
      _ < 32*(S.card+10)^5 := by rw [pow_succ _ 4];nlinarith [show 0<(S.card+10)^4 by positivity]
  have h₄ : 0 < (f.sift (Z*L) 1 0 (A ∪ T)).card := by
    by_contra! h
    have h₅ := Nat.mul_le_mul_left (2*(T.card+10)^4) (show
      (f.sift (Z*L) 1 0 T).card ≤ A.card*(8*L) by omega)
    exact (Nat.mul_lt_mul_of_pos_right h₃ hl).not_ge ((h₁.trans h₅).trans (by apply le_of_eq; ring))
  rw [show A ∪ T=S from (union_comm _ _).trans (filter_union_filter_not_eq _ _)] at h₄
  obtain ⟨i,hi⟩ := card_pos.mp h₄
  obtain ⟨hi,-,he⟩ := mem_filter.mp hi
  refine ⟨i,(mem_range.mp hi).trans_le ?_,he⟩
  rw [hN,show 2048=2*1024 by decide,pow_mul]
  exact Nat.pow_le_pow_left hj' _
end A282161.Brun.Rule

namespace A282161.Brun
open OMA.S_oeis_a282161 Finset
lemma avoid_list (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (m n : ℕ) (hm : Root m) :
    ∃ i < (Rule.cutoff s.card)^2048, ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p]) := by
  classical
  let f : Rule := {
    bad := fun p => if Inert p then banned m n p else ∅
    size := by
      intro p
      split
      · exact banned_count ‹_› hm n
      · simp
    small := by
      intro p r hr
      split at hr
      · exact mem_range.mp (mem_filter.mp hr).1
      · simp at hr }
  obtain ⟨i,hi,h⟩ := f.polynomial s (fun p hp => qualify (hs p hp))
  refine ⟨i,hi,?_⟩
  intro p hp he
  have hn := h p hp
  have hpin := hs p hp
  simp only [f,if_pos hpin] at hn
  have hc : i%p ≡ i [MOD p] := by simp [Nat.ModEq]
  exact hn (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpin.1.pos),
    ((((hc.mul_left 90).add_left 1).pow 4).mul_left m).trans he⟩)
theorem avoid_test {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (hn : cost (Rule.cutoff s.card) ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k := by
  obtain ⟨t,D,ht,hm,h9,hb⟩ := bounded_shifts n
  obtain ⟨i,hi,hp⟩ := avoid_list s hs _ n hm
  let c := 1+90*i
  have hc : c ≡ 1 [MOD 90] := by unfold c Nat.ModEq; omega
  have hpc : 0 < c := by unfold c; omega
  have hl : 8388608*c^4 ≤ n := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 4)) hn
    unfold c
    omega
  let m := 5*t^4+D^2
  have he : 5*(t*c)^4+(D*c^2)^2=m*c^4 := by unfold m; ring
  have hbd : m*c^4+27*(D*c^2)^2 < 5*n := by
    rw [show m*c^4+27*(D*c^2)^2=(5*t^4+28*D^2)*c^4 by unfold m; ring]
    have he' := Nat.mul_lt_mul_of_pos_right hb (pow_pos hpc 4)
    linarith
  have hmod : m*c^4 ≡ 5*n [MOD 9] := by
    have h := ((hc.of_dvd (by decide : 9 ∣ 90)).pow 4).mul_left m
    rw [one_pow,mul_one] at h
    exact h.trans h9
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : m*c^4 ≤ 5*n)).mp hmod
  have heq : m*c^4+9*k=5*n := by omega
  refine ⟨t*c,D*c^2,k,⟨pair_scale ht hc,by rw [he,heq],by omega,by omega⟩,?_⟩
  intro p hps hd
  apply hp p hps
  change m*c^4 ≡ 5*n [MOD p]
  rw [← heq]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 9)).symm.add_left (m*c^4)

def candidates (n p : ℕ) : Prop := Inert p ∧ p^2 ≤ n ∧ ∃ t D k, Test n t D k ∧ p ∣ k

lemma increased {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (hn : cost (Rule.cutoff s.card) ≤ n) :
    ∃ p ∉ s, candidates n p := by
  obtain ⟨t,D,k,ht,he⟩ := avoid_test s hs hn
  obtain ⟨hp,heq,hb,hk⟩ := ht
  obtain ⟨p,hi,hd,hk'⟩ := obstruction hh ha hp heq hb hk
  exact ⟨p,fun h => he p h hd,hi,by omega,t,D,k,⟨hp,heq,hb,hk⟩,hd⟩

theorem candidate_count {n : ℕ} (hh : Hard n) (ha : a n ≤ 1) (j : ℕ)
    (hn : cost (Rule.cutoff j) ≤ n) : ∃ s : Finset ℕ, s.card = j+1 ∧ ∀ p ∈ s, candidates n p := by
  classical
  suffices aux : ∀ i ≤ j+1, ∃ s : Finset ℕ, s.card = i ∧ ∀ p ∈ s, candidates n p from
    aux _ le_rfl
  intro i
  induction i with
  | zero => exact fun _ => ⟨∅,by simp,by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨s,hs,hS⟩ := ih (by omega)
    have hl : cost (Rule.cutoff s.card) ≤ n := by
      refine le_trans ?_ hn
      unfold cost Rule.cutoff
      have h : s.card ≤ j := by omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right h 10) _)) _)) _)
    obtain ⟨p,hp,hc⟩ := increased hh ha s (fun q hq => (hS q hq).1) hl
    exact ⟨insert p s,by rw [card_insert_of_notMem hp,hs],by rw [Finset.forall_mem_insert];exact ⟨hc,hS⟩⟩
end A282161.Brun

namespace A282161.Sum
open scoped NumberTheorySymbols
open Finset

def chi (d : ℕ) : ℤ := if Odd d then J(-5 | d) else 0
def R (k : ℕ) : ℤ := ∑ d ∈ k.divisors, chi d

lemma chi_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    chi (m*n) = chi m*chi n := by
  simp only [chi,Nat.odd_mul,jacobiSym.mul_right' (-5) hm hn]
  split_ifs <;> simp_all

@[simp] lemma chi_one : chi 1=1 := by norm_num [chi]

lemma chi_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : chi (p^i)=chi p^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,pow_succ,chi_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero,ih]

lemma r_mul {m n : ℕ} (hc : m.Coprime n) : R (m*n)=R m*R n := by
  rw [R,hc.divisors_mul,sum_map]
  have h : ∀ v : ↥(m.divisors ×ˢ n.divisors), chi (v.val.1*v.val.2)=chi v.val.1*chi v.val.2 := by
    intro v
    obtain ⟨ha,hb⟩ := mem_product.mp v.property
    exact chi_mul (Nat.pos_of_mem_divisors ha).ne' (Nat.pos_of_mem_divisors hb).ne'
  rw [R,R,sum_mul_sum,← sum_product (f:=fun v : ℕ × ℕ => chi v.1*chi v.2),← sum_attach (m.divisors ×ˢ n.divisors)
    (fun v => chi v.1*chi v.2)]
  exact sum_congr rfl (fun v _ => h v)

@[simp] lemma r_one : R 1 = 1 := by simp [R]

lemma r_prime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    R (p^e)=∑ i ∈ range (e+1), (chi p)^i := by
  rw [R,Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl fun i _ => chi_pow hp i

lemma prime_step {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (e : ℕ) :
    R (p^(e+2))=R (p^e)+(if p=2 then 0 else 1+chi p) := by
  rw [r_prime hp,r_prime hp,sum_range_succ _ (e+2),sum_range_succ _ (e+1)]
  split
  · subst p
    have : chi 2=0 := by norm_num [chi]
    simp [this]
  rename_i h
  have hzero : J(-5 | p) ≠ 0 := jacobiSym.ne_zero (by
    change Nat.gcd 5 p=1
    exact (Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (Ne.symm h5))
  have hc : chi p=1 ∨ chi p= -1 := by
    rw [chi,if_pos (hp.odd_of_ne_two h)]
    exact (jacobiSym.trichotomy (-5) p).resolve_left hzero
  rw [pow_succ _ (e+1)]
  rcases hc with hc|hc <;> rw [hc] <;> simp ; ring
end A282161.Sum

namespace A282161.Sum
open Finset
abbrev Mark := ℕ × ℕ

def Fits (k : ℕ) (v : Mark) : Prop :=
  0<v.1 ∧ ∃ q : ℕ, k=v.1^2*q ∧ v.2<q ∧ q ∣ v.2^2+5

noncomputable def labels (k : ℕ) : Finset Mark := by
  classical
  exact ((range (k+1)) ×ˢ (range k)).filter (Fits k)

lemma mem_labels {k : ℕ} {v : Mark} : v ∈ labels k ↔ Fits k v := by
  classical
  rw [labels,mem_filter,and_iff_right_iff_imp]
  rintro ⟨hg,q,hk,hb,-⟩
  have h : v.1 ≤ k := by nlinarith [Nat.mul_le_mul_left (v.1^2) (by omega : 1 ≤ q)]
  have h' : q ≤ k := by nlinarith [Nat.mul_le_mul_right q (by nlinarith : 1 ≤ v.1^2)]
  exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩

lemma mark_divisor {k : ℕ} {v : Mark} (h : Fits k v) : v.1 ∈ k.divisors := by
  obtain ⟨hg,q,rfl,hb,-⟩ := h
  have : 0<q := by omega
  exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _,by positivity⟩

lemma join {m n : ℕ} (hc : m.Coprime n) {x y : Mark} (hx : Fits m x) (hy : Fits n y) :
    ∃ v : Mark, Fits (m*n) v ∧ v.1=x.1*y.1 ∧ v.2%(m/x.1^2)=x.2 ∧ v.2%(n/y.1^2)=y.2 := by
  obtain ⟨hx,q,hq,ha,hq'⟩ := hx
  obtain ⟨hy,r,hr,hb,hr'⟩ := hy
  have co : q.Coprime r := Nat.Coprime.of_dvd ⟨x.1^2,by rw [hq,mul_comm]⟩
    ⟨y.1^2,by rw [hr,mul_comm]⟩ hc
  let b := Nat.chineseRemainder co x.2 y.2
  have ha' : b.val ≡ x.2 [MOD q] := b.property.1
  have hb' : b.val ≡ y.2 [MOD r] := b.property.2
  have hdiv : q*r ∣ b.val^2+5 :=
    co.mul_dvd_of_dvd_of_dvd ((((ha'.pow 2).add_right 5).dvd_iff (dvd_refl q)).mpr hq')
      ((((hb'.pow 2).add_right 5).dvd_iff (dvd_refl r)).mpr hr')
  refine ⟨(x.1*y.1,b.val),⟨Nat.mul_pos hx hy,q*r,?_,
    Nat.chineseRemainder_lt_mul co _ _ (by omega) (by omega),hdiv⟩,rfl,?_,?_⟩
  · dsimp only;rw [hq,hr];ring
  · rw [hq,Nat.mul_div_cancel_left q (by positivity)]
    exact Eq.trans ha' (Nat.mod_eq_of_lt ha)
  · rw [hr,Nat.mul_div_cancel_left r (by positivity)]
    exact Eq.trans hb' (Nat.mod_eq_of_lt hb)

lemma labels_mul {m n : ℕ} (hc : m.Coprime n) :
    (labels m).card*(labels n).card ≤ (labels (m*n)).card := by
  classical
  let S := labels m ×ˢ labels n
  have hex : ∀ v ∈ S, ∃ w : Mark, Fits (m*n) w ∧ w.1=v.1.1*v.2.1 ∧
      w.2%(m/v.1.1^2)=v.1.2 ∧ w.2%(n/v.2.1^2)=v.2.2 := by
    intro v h
    exact join hc (mem_labels.mp (mem_product.mp h).1) (mem_labels.mp (mem_product.mp h).2)
  choose! f hf using hex
  rw [← card_product]
  apply card_le_card_of_injOn f
  · exact fun v h => mem_labels.mpr (hf v h).1
  intro v hv w hw h
  have pairmem : ∀ v ∈ S, (v.1.1,v.2.1) ∈ m.divisors ×ˢ n.divisors := by
    intro x hx
    exact mem_product.mpr ⟨mark_divisor (v:=x.1) (mem_labels.mp (mem_product.mp hx).1),
      mark_divisor (v:=x.2) (mem_labels.mp (mem_product.mp hx).2)⟩
  obtain ⟨-,hv₁,hv₂,hv₃⟩ := hf v hv
  obtain ⟨-,hw₁,hw₂,hw₃⟩ := hf w hw
  rw [h] at hv₁ hv₂ hv₃
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hc.mul_injOn_divisors (pairmem v hv) (pairmem w hw)
    (hv₁.symm.trans hw₁))
  rw [h₁] at hv₂
  rw [h₂] at hv₃
  exact Prod.ext (Prod.ext h₁ (hv₂.symm.trans hw₂)) (Prod.ext h₂ (hv₃.symm.trans hw₃))
end A282161.Sum

namespace A282161.Sum
open Finset
open scoped NumberTheorySymbols

lemma avoid_two {p b : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (h : p ∣ b^2+5) : ¬p ∣ 2*b := by
  intro e
  have h₂ := (hp.dvd_mul.mp e).resolve_left
    (fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have h₅ := (Nat.dvd_add_right (dvd_pow h₂ (by decide : 2 ≠ 0))).mp h
  exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h₅)

lemma lift_one {p q b : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (h : q ∣ b^2+5) (hd : p ∣ q) : ∃ a : ℕ, q*p ∣ a^2+5 := by
  have hne := avoid_two hp ho h5 (hd.trans h)
  obtain ⟨c,hc⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  let x := ((-(c:ZMod p))/(↑(2*b:ℕ):ZMod p)).val
  have hdiv : p ∣ c+2*b*x := by
    have hb : (↑(2*b:ℕ):ZMod p) ≠ 0 := fun e => hne ((ZMod.natCast_eq_zero_iff _ p).mp e)
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_add,Nat.cast_mul (2*b),show (x:ZMod p)=_ from ZMod.natCast_zmod_val _,
      mul_div_cancel₀ _ hb,add_neg_cancel]
  refine ⟨b+q*x,?_⟩
  rw [show (b+q*x)^2+5=q*(c+2*b*x+q*x^2) by linear_combination hc]
  exact Nat.mul_dvd_mul_left _ (dvd_add hdiv (dvd_mul_of_dvd_left hd _))

lemma roots_two {p : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (hc : chi p=1) (e : ℕ) :
    ∃ b c : ℕ, Fits (p^(e+1)) (1,b) ∧ Fits (p^(e+1)) (1,c) ∧ b ≠ c := by
  rw [chi,if_pos (hp.odd_of_ne_two ho)] at hc
  have hi : ¬Inert p := by intro h; have := h.2;omega
  have h : ∃ a : ℕ, p^(e+1) ∣ a^2+5 := by
    induction e with
    | zero => simpa using prime_root hp hi
    | succ e ih =>
      obtain ⟨a,ha⟩ := ih
      rw [pow_succ]
      exact lift_one hp ho h5 ha (dvd_pow_self _ (by omega))
  obtain ⟨a,ha⟩ := h
  let q := p^(e+1)
  let b := a%q
  have hq : p ∣ q := dvd_pow_self _ (by omega)
  have hb : q ∣ b^2+5 :=
    (((show b ≡ a [MOD q] by simp [b,Nat.ModEq]).pow 2).add_right 5 |>.dvd_iff (dvd_refl _)).mpr ha
  have hne := avoid_two hp ho h5 (hq.trans hb)
  have hb₀ : b ≠ 0 := by rintro h; simp [h] at hne
  have hbq : b<q := Nat.mod_lt _ (pow_pos hp.pos _)
  have hdiv : q ∣ (q-b)^2+5 := by
    have hh : (q-b)^2+5+q*(2*b)=q^2+(b^2+5) := by
      zify [hbq.le]
      ring
    exact (Nat.dvd_add_left (dvd_mul_right q (2*b))).mp
      (by rw [hh];exact dvd_add (dvd_pow_self _ (by decide)) hb)
  refine ⟨b,q-b,⟨by simp,q,by simp [q],hbq,hb⟩,⟨by simp,q,by simp [q],by dsimp;omega,hdiv⟩,?_⟩
  intro e
  exact hne ((by omega : 2*b=q).symm ▸ hq)

lemma nonnegative {p : ℕ} (hp : p.Prime) :
    0 ≤ (if p=2 then 0 else 1+chi p) := by
  split
  · exact le_rfl
  rename_i h
  rw [chi,if_pos (hp.odd_of_ne_two h)]
  rcases jacobiSym.trichotomy (-5) p with h|h|h <;> omega

lemma extra {p : ℕ} (hp : p.Prime) (h5 : p≠5) (e : ℕ) :
    (if p=2 then 0 else 1+chi p) ≤
      (((labels (p^(e+1))).filter (fun v => v.1=1)).card:ℤ) := by
  by_cases h : p=2
  · simp [h]
  rw [if_neg h]
  have hn : J(-5 | p) ≠ 0 := jacobiSym.ne_zero (by
    change Nat.gcd 5 p=1
    exact (Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (Ne.symm h5))
  have hc : chi p=1 ∨ chi p= -1 := by
    rw [chi,if_pos (hp.odd_of_ne_two h)]
    exact (jacobiSym.trichotomy (-5) p).resolve_left hn
  rcases hc with hc|hc
  · obtain ⟨b,c,hb,hd,hne⟩ := roots_two hp h h5 hc e
    have hs : ({(1,b),(1,c)} : Finset Mark) ⊆ (labels (p^(e+1))).filter (fun v => v.1=1) := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact mem_filter.mpr ⟨mem_labels.mpr hb,rfl⟩
      · exact mem_filter.mpr ⟨mem_labels.mpr hd,rfl⟩
    have := card_le_card hs
    rw [card_insert_of_notMem (by simp [hne]),card_singleton] at this
    omega
  · rw [hc];omega
end A282161.Sum

namespace A282161.Sum
open Finset

lemma pstep {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (labels (p^e)).card ≤ ((labels (p^(e+2))).filter (fun v => ¬v.1=1)).card := by
  apply card_le_card_of_injOn (fun v => (p*v.1,v.2))
  · intro v h
    obtain ⟨hg,q,hq,hb,hd⟩ := mem_labels.mp h
    refine mem_filter.mpr ⟨mem_labels.mpr ⟨Nat.mul_pos hp.pos hg,q,?_,hb,hd⟩,?_⟩
    · dsimp only; rw [pow_add,hq];ring
    · dsimp only
      nlinarith [hp.two_le]
  intro v _ w _ h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj h).1) (Prod.mk.inj h).2

lemma prime_total {p : ℕ} (hp : p.Prime) (h5 : p≠5) (e : ℕ) :
    0 ≤ R (p^e) ∧ R (p^e) ≤ (labels (p^e)).card := by
  induction e using Nat.twoStepInduction with
  | zero =>
    have h : (1,0) ∈ labels 1 := mem_labels.mpr ⟨by decide,1,by decide,by decide,by decide⟩
    have hl := card_pos.mpr (show (labels 1).Nonempty from ⟨_,h⟩)
    rw [pow_zero,r_one];omega
  | one =>
    by_cases h : p=2
    · subst p
      have h : (1,1) ∈ labels 2 := mem_labels.mpr ⟨by decide,2,by decide,by decide,by decide⟩
      have hl := card_pos.mpr (show (labels 2).Nonempty from ⟨_,h⟩)
      rw [r_prime hp]
      rw [sum_range_succ,sum_range_one,pow_zero,pow_one,show chi 2=0 by norm_num [chi],pow_one]
      omega
    have ex := extra hp h5 0
    rw [if_neg h] at ex
    have hh := nonnegative hp
    rw [if_neg h] at hh
    have hle := card_le_card (filter_subset (fun v => v.1=1) (labels (p^(0+1))))
    rw [r_prime hp,sum_range_succ,sum_range_one,pow_zero,pow_one]
    simp only [zero_add,pow_one] at hle ex ⊢
    omega
  | more e ih _ =>
    rw [prime_step hp h5]
    have he := extra hp h5 (e+1)
    rw [Nat.add_assoc] at he
    change (if p=2 then 0 else 1+chi p) ≤ (((labels (p^(e+2))).filter (fun v => v.1=1)).card:ℤ) at he
    have hl := pstep hp e
    have hn := nonnegative hp
    have := card_filter_add_card_filter_not (s:=labels (p^(e+2))) (fun v => v.1=1)
    omega

theorem label_count {k : ℕ} (hk : ¬5 ∣ k) :
    0 ≤ R k ∧ R k ≤ (labels k).card := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => simp at hk
  | prime_pow p e hp =>
    by_cases h5 : p=5
    · by_cases he : e=0
      · rw [he,pow_zero]
        simpa using prime_total Nat.prime_two (by decide) 0
      exact (hk (h5 ▸ dvd_pow_self p he)).elim
    exact prime_total hp h5 e
  | coprime m n _ _ hc ih ih' =>
    have h₁ := ih (fun h => hk (dvd_mul_of_dvd_left h _))
    have h₂ := ih' (fun h => hk (dvd_mul_of_dvd_right h _))
    rw [r_mul hc]
    exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_mul h₁.2 h₂.2 h₂.1 (by positivity)).trans
      (by exact_mod_cast labels_mul hc)⟩
end A282161.Sum

namespace A282161.Sum
open Finset
lemma short (m : ℕ) (a b c : ℤ) (ha : 0<a) (he : a*c-b^2=5) (hb : a ≤ m) :
    ∃ x y : ℤ, Binary a b c x y=1 ∨ Binary a b c x y=2 := by
  induction m generalizing a b c with
  | zero => omega
  | succ m ih =>
    let j := -((2*b+a)/(2*a))
    let d := b+a*j
    let f := c+2*b*j+a*j^2
    have hd : -a ≤ 2*d ∧ 2*d ≤ a := by
      have h1 := Int.emod_add_mul_ediv (2*b+a) (2*a)
      have h2 := Int.emod_nonneg (2*b+a) (by omega : 2*a ≠ 0)
      have h3 := Int.emod_lt_of_pos (2*b+a) (by omega : 0 < 2*a)
      unfold d j
      constructor <;> linarith
    have he' : a*f-d^2=5 := by unfold d f; linear_combination he
    by_cases h : f < a
    · have hf : 0 < f := by nlinarith [sq_nonneg d]
      obtain ⟨x,y,hxy⟩ := ih f d a hf (by linarith) (by omega)
      refine ⟨y+j*x,x,?_⟩
      rw [show Binary a b c (y+j*x) x = Binary f d a x y by unfold Binary d f;ring]
      exact hxy
    have hsmall : a = 1 ∨ a = 2 := by
      have h₀ : 4*d^2 ≤ a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (show 0 ≤ a+2*d by omega)]
      by_contra! hh
      have hh' : 3 ≤ a := by omega
      nlinarith
    exact ⟨1,0,by simpa [Binary] using hsmall⟩

structure Primitive (q b : ℕ) (r s : ℤ) : Prop where
  eqn : r^2+5*s^2=(q:ℤ)
  prim : IsCoprime r s
  cod : IsCoprime (q:ℤ) s
  root : (q:ℤ) ∣ r-b*s

lemma vector {q b : ℕ} (hq : 0<q) (hb : q ∣ b^2+5) (h5 : q%5=1 ∨ q%5=4) :
    ∃ r s : ℤ, 0 ≤ r ∧ Primitive q b r s := by
  obtain ⟨c,hc⟩ := hb
  zify at hc
  obtain ⟨x,y,hxy⟩ := short q q b c (by omega) (by linarith) le_rfl
  let r := (q:ℤ)*x+b*y
  have e : r^2+5*y^2=q*Binary q b c x y := by
    unfold r Binary
    linear_combination y^2*hc
  have h : Binary q b c x y = 1 := by
    refine hxy.resolve_right ?_
    intro h
    rw [h] at e
    have := residue5 r
    omega
  rw [h,mul_one] at e
  unfold Binary at h
  have hprim : IsCoprime r y :=
    ⟨x,b*x+c*y,by unfold r;linarith⟩
  have hcod : IsCoprime (q:ℤ) y :=
    ⟨x^2,2*b*x+c*y,by linarith⟩
  by_cases hr : 0 ≤ r
  · exact ⟨r,y,hr,e,hprim,hcod,⟨x,by unfold r;ring⟩⟩
  exact ⟨-r,-y,by omega,by simpa using e,⟨-x,-(b*x+c*y),by unfold r;linarith⟩,⟨x^2,-(2*b*x+c*y),by linarith⟩,
    ⟨-x,by unfold r;ring⟩⟩

def Tagged (v : Mark) (u : ℕ) (w : ℤ) : Prop :=
  ∃ r s : ℤ, Primitive ( (r^2+5*s^2).toNat ) v.2 r s ∧
    (u:ℤ)=v.1*r ∧ w=v.1*s ∧ v.2<(r^2+5*s^2).toNat

lemma mark_vector {k : ℕ} {v : Mark} (hv : Fits k v) (h5 : k%5=1 ∨ k%5=4) :
    ∃ u : ℕ, ∃ w : ℤ, (u:ℤ)^2+5*w^2=k ∧ Tagged v u w := by
  obtain ⟨hg,q,rfl,hb,hd⟩ := hv
  have hq : q%5=1 ∨ q%5=4 := by
    rw [Nat.mul_mod,Nat.pow_mod] at h5
    have := Nat.mod_lt v.1 (by decide : 0<5)
    have := Nat.mod_lt q (by decide : 0<5)
    interval_cases v.1%5 <;> norm_num at h5 <;> omega
  obtain ⟨r,s,hr,h⟩ := vector (by omega : 0<q) hd hq
  have he : (r^2+5*s^2).toNat=q := by rw [h.eqn];simp
  refine ⟨v.1*r.toNat,v.1*s,?_,r,s,by rw [he];exact h,by push_cast;rw [Int.toNat_of_nonneg hr],
    rfl,by rwa [he]⟩
  push_cast
  rw [Int.toNat_of_nonneg hr]
  linear_combination (v.1:ℤ)^2*h.eqn
end A282161.Sum

namespace A282161.Sum
open Finset

lemma scale_dvd {g h : ℕ} {r s x y : ℤ} (hxy : IsCoprime x y)
    (hr : (g:ℤ)*r=h*x) (hs : (g:ℤ)*s=h*y) : g ∣ h := by
  obtain ⟨a,b,e⟩ := hxy
  apply Int.ofNat_dvd.mp
  exact ⟨a*r+b*s,by linear_combination -a*hr - b*hs - (h:ℤ)*e⟩

lemma tag_unique {v v' : Mark} {u : ℕ} {w : ℤ}
    (hg : 0 < v.1) (h : Tagged v u w) (h' : Tagged v' u w) : v=v' := by
  obtain ⟨r,s,h₁,hu,hw,hb⟩ := h
  obtain ⟨x,y,h₂,hx,hy,hb'⟩ := h'
  have e := hu.symm.trans hx
  have e' := hw.symm.trans hy
  have hgg := Nat.dvd_antisymm (scale_dvd h₂.prim e e') (scale_dvd h₁.prim e.symm e'.symm)
  rw [← hgg] at e e'
  have hne : (v.1:ℤ) ≠ 0 := by omega
  have hr := mul_left_cancel₀ hne e
  have hs := mul_left_cancel₀ hne e'
  subst x y
  apply Prod.ext hgg
  apply Nat.ModEq.eq_of_lt_of_lt _ hb hb'
  rw [Nat.modEq_iff_dvd]
  apply h₁.cod.dvd_of_dvd_mul_right
  rw [show ((v'.2:ℤ)-v.2)*s=(r-v.2*s)-(r-v'.2*s) by ring]
  exact dvd_sub h₁.root h₂.root

def norms (k : ℕ) := (range (k+1) ×ˢ range (k+1)).filter
  fun x => x.1^2+5*x.2^2=k

lemma mem_norms {k : ℕ} {v : ℕ × ℕ} : v ∈ norms k ↔ v.1^2+5*v.2^2=k := by
  rw [norms,mem_filter,and_iff_right_iff_imp]
  intro h
  exact mem_product.mpr ⟨mem_range.mpr (by nlinarith),mem_range.mpr (by nlinarith)⟩

lemma norm_lower {k : ℕ} (h5 : k%5=1 ∨ k%5=4) :
    R k ≤ 2*(norms k).card := by
  have hh : ∀ v ∈ labels k, ∃ u : ℕ, ∃ w : ℤ, (u:ℤ)^2+5*w^2=k ∧ Tagged v u w :=
    fun _ h => mark_vector (mem_labels.mp h) h5
  choose! u w hu using hh
  have hc : (labels k).card ≤ (({true,false}:Finset Bool) ×ˢ norms k).card := by
    apply card_le_card_of_injOn (fun v => (decide (0 ≤ w v),u v,(w v).natAbs))
    · intro v hv
      apply mem_product.mpr
      constructor
      · simp;omega
      apply mem_norms.mpr
      apply Int.natCast_inj.mp
      dsimp only
      push_cast [sq_abs]
      exact (hu v hv).1
    intro v hv v' hv' e
    obtain ⟨he,hf⟩ := Prod.mk.inj e
    obtain ⟨he',ha⟩ := Prod.mk.inj hf
    have hw : w v=w v' := by simp only [decide_eq_decide] at he;omega
    have h := (hu v hv).2
    rw [hw,he'] at h
    exact tag_unique (mem_labels.mp hv).1 h (hu v' hv').2
  rw [card_product,show ({true,false}:Finset Bool).card=2 by decide] at hc
  exact (label_count (by omega : ¬5 ∣ k)).2.trans (by exact_mod_cast hc)
end A282161.Sum

namespace A282161.Sum
open Finset
open scoped NumberTheorySymbols

def oddPart (k : ℕ) := if k%2=0 then k/2 else k
def shortSum (m : ℕ) := ∑ d ∈ m.divisors, if d^2< m then chi d else 0

lemma part {k : ℕ} (h₅ : k%5=1 ∨ k%5=4) (h₈ : k%8=5 ∨ k%8=6) :
    R k=R (oddPart k) ∧ chi (oddPart k)=1 ∧
    (∀ d : ℕ, d^2≠oddPart k) ∧ oddPart k ≤ k := by
  have h := symbol_one h₅ h₈
  unfold oddPart
  split
  · have hk : 2*(k/2)=k := by omega
    have ho : Odd (k/2) := Nat.odd_iff.mpr (by omega)
    have hco : Nat.Coprime 2 (k/2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hr : R 2=1 := by
      have := r_prime Nat.prime_two 1
      rw [pow_one,sum_range_succ,sum_range_one,pow_zero,pow_one,
        show chi 2=0 by norm_num [chi]] at this
      simpa using this
    have hs := r_mul hco
    rw [hk,hr,one_mul] at hs
    have hsym := jacobiSym.mul_right' (-5) (by decide : 2 ≠ 0) (by omega : k/2 ≠ 0)
    rw [hk,h,show J(-5 | 2)=1 by norm_num,one_mul] at hsym
    exact ⟨hs,by rw [chi,if_pos ho,← hsym],fun d => by have := square8 d;omega,by omega⟩
  · exact ⟨rfl,by rw [chi,if_pos (Nat.odd_iff.mpr (by omega)),h],
      fun d => by have := square8 d; omega,le_rfl⟩

lemma complementary {m d : ℕ} (hm : chi m=1) (hd : d ∈ m.divisors) :
    chi (m/d)=chi d := by
  have e := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h₁ := Nat.pos_of_mem_divisors hd
  have h₂ : 0< m/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)) h₁
  have h := chi_mul h₁.ne' h₂.ne'
  rw [e,hm] at h
  have hsq : (chi d)^2=1 := by
    have hu : IsUnit (chi d) := isUnit_iff_exists_inv.mpr ⟨_,h.symm⟩
    rcases Int.isUnit_iff.mp hu with hh|hh <;> rw [hh] <;> norm_num
  calc
    _ = (chi d)^2*chi (m/d) := by rw [hsq,one_mul]
    _ = _ := by rw [sq,mul_assoc,← h,mul_one]

lemma halve {m : ℕ} (hm : chi m=1) (hns : ∀ d : ℕ, d^2≠m) :
    R m=2*shortSum m := by
  let f := fun d : ℕ => if d^2< m then chi d else 0
  rw [two_mul]
  change R m=(∑ d ∈ m.divisors, f d)+(∑ d ∈ m.divisors, f d)
  conv_rhs => rhs; rw [← Nat.sum_div_divisors m f]
  rw [R,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have e := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h₁ := Nat.pos_of_mem_divisors hd
  have h₂ : 0< m/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)) h₁
  dsimp only [f]
  rw [complementary hm hd]
  have : d≠m/d := by intro h;apply hns d;rw [← h] at e;exact (sq d).trans e
  split_ifs <;> simp
  all_goals
    rcases lt_or_gt_of_ne this with h|h <;> nlinarith
end A282161.Sum

namespace A282161.Sum
open Finset OMA.S_oeis_a282161

def remN (n : ℕ) (v : Mark) := 5*n-(5*v.1^4+v.2^2)
def kept (n M : ℕ) (v : Mark) : Prop :=
  0<v.1 ∧ Pair v.1 v.2 ∧
  (remN n v%5=1 ∨ remN n v%5=4) ∧ (remN n v%8=5 ∨ remN n v%8=6) ∧
  ∀ w : ℕ, 0<w → 5*w^2 < remN n v → remN n v < 5*w^2+4*v.2^2 →
    ¬IsSquare (↑(remN n v-5*w^2:ℕ) : ZMod M)

noncomputable def lines (n M : ℕ) : Finset Mark := by
  classical
  exact (Icc 1 n.sqrt.sqrt ×ˢ Icc 1 (5*n).sqrt).filter (kept n M)

lemma kept_usable {n M : ℕ} {v x : Mark} (hv : kept n M v)
    (hx : x ∈ norms (remN n v)) :
    ∃ c ∈ codes n, c.1=v.1 ∧ c.2.1.natAbs=v.2 ∧ c.2.2=x := by
  obtain ⟨ht,hp,h5,h8,hn⟩ := hv
  have he := mem_norms.mp hx
  have hw := pos_norm h8 he
  have hu : 0<x.1 := by by_contra! h; simp [show x.1=0 by omega] at he;omega
  have hlo : 2*v.2 ≤ x.1 := by
    by_contra! hh
    apply hn x.2 hw (by nlinarith) (by nlinarith)
    rw [← he,Nat.add_sub_cancel]
    exact ⟨x.1,by push_cast;ring⟩
  have hs : 5*v.1^4+v.2^2+(x.1^2+5*x.2^2)=5*n := by
    unfold remN at *
    omega
  obtain ⟨d,hd⟩ := choose_sign ht hp hw hlo hs
  have hshift := hd.2.2.2.2.2.2
  unfold shift at hshift
  have hD : d.natAbs=v.2 := Nat.pow_left_injective (by decide : 2≠0) (by change d.natAbs^2=v.2^2;omega)
  exact ⟨(v.1,d,x),hd,rfl,hD,rfl⟩

lemma line_bound {n M : ℕ} (hh : Hard n) (S : Finset Mark) (hS : ∀ v ∈ S, kept n M v) :
    (∑ v ∈ S, (norms (remN n v)).card) ≤ a n := by
  let T : Finset (Σ _ : Mark, Mark) := S.sigma (fun v => norms (remN n v))
  let f : Code → (Σ _ : Mark, Mark) := fun v => ⟨(v.1,v.2.1.natAbs),v.2.2⟩
  have hT : (↑T:Set (Σ _ : Mark, Mark)) ⊆ f '' codes n := by
    rintro ⟨v,x⟩ h
    obtain ⟨hv,hx⟩ := mem_sigma.mp h
    obtain ⟨c,hc,ht,hD,he⟩ := kept_usable (hS v hv) hx
    exact ⟨c,hc,by simp [f,ht,hD,he]⟩
  have hcard : T.card=∑ v ∈ S, (norms (remN n v)).card := card_sigma _ _
  rw [← hcard,count_codes hh,← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hT ((finite_codes hh).image _)).trans
    (Set.ncard_image_le (finite_codes hh))

lemma estimate {n M : ℕ} (hh : Hard n) (S : Finset Mark) (hS : ∀ v ∈ S, kept n M v) :
    (∑ v ∈ S, shortSum (oddPart (remN n v))) ≤ (a n:ℤ) := by
  have he : (∑ v ∈ S, ((norms (remN n v)).card:ℤ)) ≤ (a n:ℤ) := by
    exact_mod_cast line_bound hh S hS
  refine le_trans (sum_le_sum ?_) he
  intro v hv
  obtain ⟨-,-,h5,h8,-⟩ := hS v hv
  obtain ⟨h₁,h₂,h₃,-⟩ := part h5 h8
  have h := norm_lower h5
  rw [h₁,halve h₂ h₃] at h
  omega
end A282161.Sum

namespace A282161.Sum
open Finset OMA.S_oeis_a282161
open scoped NumberTheorySymbols

def weigh (r : ℕ) : ℤ :=
  if r=1 ∨ r=3 ∨ r=7 ∨ r=9 then 1 else if r=11 ∨ r=13 ∨ r=17 ∨ r=19 then -1 else 0

lemma chi_mod (d : ℕ) : chi d=weigh (d%20) := by
  have h := Nat.mod_lt d (by decide : 0<20)
  unfold chi
  split
  · rename_i ho
    rw [jacobiSym.mod_right (-5) ho]
    change J(-5 | d%20) = weigh (d%20)
    rw [Nat.odd_iff] at ho
    interval_cases he : d%20 <;> first | omega | norm_num [weigh]
  · rename_i h
    rw [Nat.odd_iff] at h
    unfold weigh
    split_ifs <;> omega

def inRow (J d : ℕ) : Prop := d ∣ J ∧ d^2<J
instance (J d : ℕ) : Decidable (inRow J d) := by unfold inRow; infer_instance

lemma row_sum {J B : ℕ} (hj : 0<J) (hjb : J≤B) :
    shortSum J = ∑ d ∈ Icc 1 B.sqrt, if inRow J d then weigh (d%20) else 0 := by
  let S := J.divisors.filter (fun d => d^2<J)
  let T := (Icc 1 B.sqrt).filter (inRow J)
  have h : S=T := by
    ext d
    simp only [S,T,mem_filter,mem_Icc,inRow]
    constructor
    · rintro ⟨hd,h⟩
      exact ⟨⟨Nat.pos_of_mem_divisors hd,Nat.le_sqrt.mpr (by rw [← sq];omega)⟩,
        Nat.dvd_of_mem_divisors hd,h⟩
    · rintro ⟨-,hd,h⟩
      exact ⟨Nat.mem_divisors.mpr ⟨hd,hj.ne'⟩,h⟩
  rw [shortSum,← sum_filter,← sum_filter]
  exact sum_congr h (fun d _ => chi_mod d)

noncomputable def freq (n M d : ℕ) : ℕ :=
  ((lines n M).filter (fun v => inRow (oddPart (remN n v)) d)).card

noncomputable def balance (n M : ℕ) : ℤ :=
  ∑ d ∈ Icc 1 (5*n).sqrt, weigh (d%20)*(freq n M d:ℤ)

theorem rearrange (n M : ℕ) :
    balance n M = ∑ v ∈ lines n M, shortSum (oddPart (remN n v)) := by
  classical
  unfold balance
  have h (d : ℕ) : weigh (d%20)*(freq n M d:ℤ) =
      ∑ v ∈ lines n M, if inRow (oddPart (remN n v)) d then weigh (d%20) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,freq]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v hv
  obtain ⟨-,-,h5,h8,-⟩ := (mem_filter.mp hv).2
  have hl := (part h5 h8).2.2.2
  apply Eq.symm
  apply row_sum
  · unfold oddPart;split <;> omega
  · exact hl.trans (Nat.sub_le _ _)

theorem lower {n : ℕ} (hh : Hard n) (M : ℕ) : balance n M ≤ (a n:ℤ) := by
  classical
  rw [rearrange]
  exact estimate hh _ (fun _ hv => (mem_filter.mp hv).2)

def modulus := 64*9*7*11*13*17*19

theorem reduce_balance (h : ∀ n : ℕ, Critical n → 2 ≤ balance n modulus) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply critical_iff.mpr
  intro n hn
  have := (h n hn).trans (lower hn.2.1 modulus)
  omega
end A282161.Sum

namespace A282161.Brun
open Finset

def translated (m n N p : ℕ) :=
  (range p).filter fun i => (N+i)%p ∈ banned m n p

lemma translated_count {m p : ℕ} (hp : Inert p) (hm : Root m) (n N : ℕ) :
    (translated m n N p).card ≤ 4 := by
  refine le_trans ?_ (banned_count hp hm n)
  apply card_le_card_of_injOn (fun i => (N+i)%p)
  · exact fun _ h => (mem_filter.mp h).2
  intro i hi j hj h
  exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl N) (show N+i ≡ N+j [MOD p] from h)).eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)

lemma quantitative {z B : ℕ} (hz : 2 ≤ z) (hb : B ≤ z)
    (s : ℕ) (h : z^2048 ≤ 2*(B+10)^4*s) : z^2020 ≤ s := by
  have h₁ : B+10 ≤ z^4 := by
    have h' := Nat.pow_le_pow_left hz 3
    rw [pow_succ z 3];nlinarith
  have h₂ : 2*(B+10)^4 ≤ z^28 := by
    calc
      _ ≤ z^12*(z^4)^4 := Nat.mul_le_mul (hz.trans (Nat.le_self_pow (by decide) _))
        (Nat.pow_le_pow_left h₁ _)
      _ = _ := by rw [← pow_mul,← pow_add]
  apply Nat.le_of_mul_le_mul_left _ (show 0<z^28 by positivity)
  rw [← pow_add]
  exact h.trans (Nat.mul_le_mul_right _ h₂)

def scaleI (N i : ℕ) := 1+90*(N+i)
lemma many_avoid {z m : ℕ} (hz : 2 ≤ z) (hm : Root m) (n : ℕ) :
    ∃ S : Finset ℕ, z^2020 ≤ S.card ∧ ∀ i ∈ S, i < z^2048 ∧
      ∀ p ≤ z, Inert p → ¬(m*(scaleI (z^2048) i)^4 ≡ 5*n [MOD p]) := by
  classical
  let N := z^2048
  let f : Rule := {
    bad := fun p => if Inert p then translated m n N p else ∅
    size := by
      intro p
      split
      · exact translated_count ‹_› hm n N
      · simp
    small := by
      intro p r hr
      split at hr
      · exact mem_range.mp (mem_filter.mp hr).1
      · simp at hr }
  let A := (Icc 1 z).filter Inert
  obtain ⟨j,h₁,h₂⟩ := height_bound hz
  have hA : ∀ p ∈ A, valid p ∧ p ≤ height j := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact ⟨qualify hp',le_trans (mem_Icc.mp hp).2 h₁⟩
  have hL : height j^1024 ≤ N := by
    unfold N
    rw [show 2048=2*1024 by decide,pow_mul]
    exact Nat.pow_le_pow_left h₂ _
  have hcard : A.card ≤ z := (card_le_card (filter_subset _ _)).trans (by simp [Nat.card_Icc])
  refine ⟨f.sift N 1 0 A,quantitative hz hcard _ (f.lower_sieve j hA N hL),?_⟩
  intro i hi
  obtain ⟨h,-,he⟩ := mem_filter.mp hi
  refine ⟨mem_range.mp h,?_⟩
  intro p hp hin hc
  have hn := he p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hin.1.pos,hp⟩,hin⟩)
  simp only [f,if_pos hin] at hn
  have hmod : (N+i%p)%p ≡ N+i [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod,Nat.add_mod_mod]
  exact hn (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hin.1.pos),
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hin.1.pos),
      ((((hmod.mul_left 90).add_left 1).pow 4).mul_left m).trans hc⟩⟩)
end A282161.Brun

namespace A282161.Sum
open Finset
def gap (n : ℕ) := 5*n-5*n.sqrt^2
def clearLine (n t : ℕ) := gap n ≤ 6*t^4 ∨ 10*t^4 ≤ gap n
def line (t : ℕ) : Mark := (t,t^2)

lemma wide {n t : ℕ} (hw : 10*t^4+5 ≤ 10*n.sqrt)
    (hc : clearLine n t) (w : ℕ)
    (h₁ : 5*w^2 < 5*n-6*t^4) (h₂ : 5*n-6*t^4 < 5*w^2+4*(t^2)^2) : False := by
  have h₃ : w ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [← sq];omega)
  rw [show (t^2)^2=t^4 by ring] at h₂
  have hw' : w=n.sqrt := by
    by_contra! h
    have h₆ : n.sqrt^2 ≤ n := by rw [sq]; exact Nat.sqrt_le _
    have h₇ := Nat.pow_le_pow_left (show w ≤ n.sqrt-1 by omega) 2
    zify [show 1≤n.sqrt by omega] at h₇
    have h₈ : w^2+2*n.sqrt≤n+1 := by
      zify at h₆ ⊢;linarith
    omega
  unfold clearLine gap at hc
  rw [hw'] at h₁ h₂
  omega

lemma line_kept {n t : ℕ} (hh : Hard n) (ht : Odd t) (h5 : ¬5 ∣ t)
    (hw : 10*t^4+5 ≤ 10*n.sqrt) (hc : clearLine n t) (M : ℕ) :
    line t ∈ lines n M ∧ remN n (line t) + 6*t^4 = 5*n := by
  classical
  have hp : 0<t := by omega
  have h₁ := Nat.sqrt_le_self n
  have h₂ : t^4 ≤ n.sqrt := by omega
  have h₃ : t^2 ≤ n.sqrt := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)).trans h₂
  have ht₁ : t ≤ n.sqrt.sqrt := Nat.le_sqrt.mpr (by rwa [← sq])
  have ht₂ : t^2 ≤ (5*n).sqrt := Nat.le_sqrt.mpr (by rw [show t^2*t^2=t^4 by ring];omega)
  have he : remN n (line t)=5*n-6*t^4 := by
    unfold remN line
    dsimp
    rw [show 5*t^4+(t^2)^2=6*t^4 by ring]
  have hle : 6*t^4 ≤ 5*n := by nlinarith [Nat.sqrt_le n]
  have he' : remN n (line t)+6*t^4=5*n := by omega
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp,ht₁⟩,
    mem_Icc.mpr ⟨pow_pos hp _,ht₂⟩⟩,hp,?_,?_,?_,?_⟩,he'⟩
  · change Pair t (↑(t^2:ℕ))
    exact ⟨8*(t:ℤ)^2,18*(t:ℤ)^2,by positivity,by positivity,by ring,by push_cast;ring⟩
  · have h : t^4%5=1 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt t (by decide : 0<5)
      interval_cases h : t%5 <;> first | decide | omega
    omega
  · have h := (odd_pow ht).2
    unfold Hard at hh
    omega
  · intro w _ he₁ he₂
    rw [he] at he₁ he₂
    exact (wide hw hc w he₁ he₂).elim

end A282161.Sum

namespace A282161.Sum
open Finset Brun

noncomputable def screened (n M z : ℕ) : Finset Mark := by
  classical
  exact (lines n M).filter (fun v => ∀ p ≤ z, Inert p → ¬p ∣ remN n v)

lemma two_lines {n : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (M : ℕ) :
    2 ≤ (screened n M 1).card := by
  classical
  have hs : 2500 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have have_line {t : ℕ} (ht : t=1 ∨ t=3 ∨ t=7) (hl : clearLine n t) :
      line t ∈ screened n M 1 := by
    apply mem_filter.mpr
    refine ⟨(line_kept hh ?_ ?_ ?_ hl M).1,fun p hp hi => by have := inert_large hi;omega⟩
    · rcases ht with rfl|rfl|rfl <;> decide
    · rcases ht with rfl|rfl|rfl <;> decide
    · rcases ht with rfl|rfl|rfl <;> omega
  have h₁ : clearLine n 1 ∨ (clearLine n 3 ∧ clearLine n 7) := by unfold clearLine;omega
  have h₂ : clearLine n 3 ∨ clearLine n 7 := by unfold clearLine;omega
  apply Finset.one_lt_card.mpr
  rcases h₁ with h|⟨a,b⟩
  · rcases h₂ with h'|h'
    · exact ⟨_,have_line (.inl rfl) h,_,have_line (.inr (.inl rfl)) h',by decide⟩
    · exact ⟨_,have_line (.inl rfl) h,_,have_line (.inr (.inr rfl)) h',by decide⟩
  · exact ⟨_,have_line (.inr (.inl rfl)) a,_,have_line (.inr (.inr rfl)) b,by decide⟩

lemma size_ok {z n : ℕ} (hz : 2≤z) (hu : z^16500 ≤ n) :
    10*(540*z^2048)^4 ≤ n.sqrt := by
  apply Nat.le_sqrt.mpr
  rw [← sq,mul_pow,mul_pow,mul_pow,← mul_assoc,← pow_mul,← pow_mul]
  have h : 10^2*(540^4)^2 ≤ z^116 :=
    le_trans (by decide : 10^2*(540^4)^2 ≤ 2^116) (Nat.pow_le_pow_left hz 116)
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_mul,← pow_add]
  exact hu

lemma select_band {N n : ℕ} (hN : 0<N) (hn : 10*(540*N)^4 ≤ n.sqrt) :
    ∃ b : ℕ, (b=1 ∨ b=3) ∧ Root (6*b^4) ∧
      ∀ i < N, clearLine n (b*scaleI N i) ∧ 10*(b*scaleI N i)^4+5 ≤ 10*n.sqrt := by
  have h₀ (i : ℕ) (h : i<N) : scaleI N i ≤ 180*N ∧ 270*N ≤ 3*scaleI N i := by
    unfold scaleI;omega
  have h₁ : 10*(180*N)^4 ≤ 6*(270*N)^4 := by
    rw [mul_pow,mul_pow]
    linarith [Nat.zero_le (N^4)]
  have hwidth {t : ℕ} (ht : t ≤ 540*N) : 10*t^4+5 ≤ 10*n.sqrt := by
    have := Nat.pow_le_pow_left ht 4
    have : 0 < (540*N)^4 := by positivity
    omega
  by_cases h : 10*(180*N)^4 ≤ gap n
  · refine ⟨1,.inl rfl,⟨1,by decide⟩,fun i hi => ?_⟩
    have hci := (h₀ i hi).1
    rw [one_mul]
    exact ⟨.inr (le_trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hci 4)) h),hwidth (by omega)⟩
  refine ⟨3,.inr rfl,⟨101,by decide⟩,fun i hi => ?_⟩
  obtain ⟨hci,hci'⟩ := h₀ i hi
  exact ⟨.inl (le_trans (by omega : gap n ≤ 6*(270*N)^4)
    (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hci' 4))),hwidth (by omega)⟩

theorem abundant {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (M : ℕ) :
    max 2 (z^2020) ≤ (screened n M z).card := by
  classical
  by_cases he : z=1
  · subst z
    simpa only [one_pow,show max 2 (1:ℕ)=2 by decide] using two_lines hn hh M
  have hz' : 2≤z := by omega
  have hN : 0<z^2048 := by positivity
  obtain ⟨b,hb,hm,hs⟩ := select_band hN (size_ok hz' hu)
  obtain ⟨S,hcard,hS⟩ := many_avoid hz' hm n
  have hle : 2 ≤ z^2020 := hz'.trans (Nat.le_self_pow (by decide) _)
  rw [max_eq_right hle]
  refine hcard.trans (card_le_card_of_injOn (fun i => line (b*scaleI (z^2048) i)) ?_ ?_)
  · intro i hi
    obtain ⟨hi,hp⟩ := hS i hi
    obtain ⟨hl,hw⟩ := hs i hi
    have hot : Odd (b*scaleI (z^2048) i) := by
      rw [Nat.odd_iff];unfold scaleI;rcases hb with rfl|rfl <;>omega
    have h5 : ¬5 ∣ b*scaleI (z^2048) i := by
      unfold scaleI;rcases hb with rfl|rfl <;>omega
    obtain ⟨hmem,hrem⟩ := line_kept hh hot h5 hw hl M
    refine mem_filter.mpr ⟨hmem,?_⟩
    intro p hpl hin hd
    apply hp p hpl hin
    rw [← hrem,mul_pow,← mul_assoc]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).symm.add_right (6*b^4*scaleI (z^2048) i^4)
  intro i _ j _ h
  have he : b*scaleI (z^2048) i = b*scaleI (z^2048) j := congrArg Prod.fst h
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) he
  unfold scaleI at this
  omega

end A282161.Sum

namespace A282161.Sum
open Finset OMA.S_oeis_a282161
open scoped NumberTheorySymbols

lemma small_sign {d : ℕ} (hd : d ≠ 0) (hi : ∀ p : ℕ, Inert p → ¬p ∣ d) : 0 ≤ chi d := by
  induction d using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime p hp =>
    rw [chi]
    split
    · rcases jacobiSym.trichotomy (-5) p with h|h|h
      · omega
      · omega
      exact (hi p ⟨hp,h⟩ (dvd_refl _)).elim
    · exact le_rfl
  | mul a b ih ih' =>
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hd
    rw [chi_mul ha hb]
    exact mul_nonneg (ih ha fun p h e => hi p h (dvd_mul_of_dvd_left e _))
      (ih' hb fun p h e => hi p h (dvd_mul_of_dvd_right e _))

def early (J z : ℕ) := ∑ d ∈ J.divisors, if d ≤ z ∧ d^2 < J then chi d else 0
def late (J z : ℕ) := ∑ d ∈ J.divisors, if z < d ∧ d^2 < J then chi d else 0

lemma cut (J z : ℕ) : early J z+late J z=shortSum J := by
  rw [early,late,shortSum,← sum_add_distrib]
  exact sum_congr rfl (fun d _ => by split_ifs <;> omega)

lemma early_unit {z n M : ℕ} (hz : 1≤z) {v : Mark} (hv : v ∈ screened n M z) :
    1 ≤ early (oddPart (remN n v)) z := by
  classical
  obtain ⟨hv,hp⟩ := mem_filter.mp hv
  obtain ⟨-,-,-,h8,-⟩ := (mem_filter.mp hv).2
  let J := oddPart (remN n v)
  have hJ : 1<J := by unfold J oddPart;split <;> omega
  have hdiv : J ∣ remN n v := by
    unfold J oddPart
    split
    · exact ⟨2,by omega⟩
    exact dvd_refl _
  have hmem : 1 ∈ J.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  let f := fun d : ℕ => if d≤z ∧ d^2 < J then chi d else 0
  have h₁ : f 1=1 := by simp [f,hz,hJ]
  rw [← h₁]
  apply single_le_sum _ hmem
  intro d hd
  unfold f
  split
  · rename_i h
    apply small_sign (Nat.pos_of_mem_divisors hd).ne'
    intro p hip he
    have hle := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) he
    exact hp p (hle.trans h.1) hip (he.trans ((Nat.dvd_of_mem_divisors hd).trans hdiv))
  · exact le_rfl

noncomputable def initial (n M z : ℕ) : ℤ :=
  ∑ v ∈ screened n M z, early (oddPart (remN n v)) z
noncomputable def remainder (n M z : ℕ) : ℤ :=
  ∑ v ∈ screened n M z, late (oddPart (remN n v)) z

lemma initial_units {n M z : ℕ} (hz : 1≤z) : ((screened n M z).card:ℤ) ≤ initial n M z := by
  simpa [initial] using sum_le_sum (s:=screened n M z) (f:=fun _ => (1:ℤ))
    (g:=fun v => early (oddPart (remN n v)) z) (fun _ hv => early_unit hz hv)

lemma initial_lower {n M z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (hz : 1≤z)
    (hu : z^16500 ≤ n) : (↑(max 2 (z^2020)):ℤ) ≤ initial n M z :=
  le_trans (by exact_mod_cast abundant hn hh hz hu M) (initial_units hz)

lemma signed_bound {n : ℕ} (hh : Hard n) (M z : ℕ) :
    initial n M z + remainder n M z ≤ (a n:ℤ) := by
  classical
  rw [initial,remainder,← sum_add_distrib]
  simp_rw [cut]
  exact estimate (M:=M) hh _ (fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).2)

lemma scale_exists {n : ℕ} (hn : 0<n) :
    ∃ z : ℕ, 1≤z ∧ z^16500 ≤ n ∧ n < (z+1)^16500 := by
  obtain ⟨z,-,⟨hz,hu⟩,hh⟩ := round_down 1 1 (by decide) (fun x => 1≤x ∧ x^16500 ≤ n)
    ⟨le_rfl,by rw [one_pow];exact hn⟩ n
    (fun x h => (Nat.le_self_pow (by decide) _).trans h.2)
  exact ⟨z,hz,hu,lt_of_not_ge fun e => hh ⟨by omega,e⟩⟩

theorem cancellation {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (ha : a n ≤ 1) (M : ℕ) :
    remainder n M z ≤ 1-initial n M z ∧ 1-initial n M z ≤ 1-↑(max 2 (z^2020)) := by
  have ha' : (a n:ℤ) ≤ 1 := by exact_mod_cast ha
  exact ⟨by linarith [signed_bound hh M z],sub_le_sub_left (initial_lower hn hh hz hu) _⟩

theorem reduce_cancellation
    (h : ∀ n : ℕ, Critical n → ∀ z : ℕ, 1≤z → z^16500 ≤ n → n < (z+1)^16500 →
      1-initial n modulus z < remainder n modulus z) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply critical_iff.mpr
  intro n hc
  by_contra! ha
  obtain ⟨z,hz,hu,he⟩ := scale_exists (by have := hc.1;omega : 0<n)
  exact (h n hc z hz hu he).not_ge (cancellation hc.1 hc.2.1 hz hu ha modulus).1
end A282161.Sum

namespace A282161.Sum
open scoped NumberTheorySymbols
open Finset

def BadExp (n : ℕ) := ∃ p, Inert p ∧ Odd (n.factorization p)
def Single (n : ℕ) := ∃ p s : ℕ, p.Prime ∧ chi p=1 ∧ n=p*s^2
def Cases (n : ℕ) := (R n=0 → BadExp n) ∧ (R n=1 → IsSquare n) ∧ (R n=2 → Single n)

lemma prime_cases {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h5 : p≠5) (e : ℕ) :
    Cases (p^e) := by
  have hn : J(-5 | p) ≠ 0 := jacobiSym.ne_zero (by
    change Nat.gcd 5 p=1
    exact (Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (Ne.symm h5))
  have hc : chi p=1 ∨ chi p= -1 := by
    rw [chi,if_pos (hp.odd_of_ne_two h2)]
    exact (jacobiSym.trichotomy (-5) p).resolve_left hn
  rcases hc with hc|hc
  · have hr : R (p^e)=(e:ℤ)+1 := by rw [r_prime hp,hc];simp
    refine ⟨by omega,fun h => ?_,fun h => ?_⟩
    · rw [show e=0 by omega,pow_zero]
      exact ⟨1,by simp⟩
    exact ⟨p,1,hp,hc,by rw [show e=1 by omega];ring⟩
  have hi : Inert p := by
    rw [chi,if_pos (hp.odd_of_ne_two h2)] at hc
    exact ⟨hp,hc⟩
  have hrec (i : ℕ) : R (p^(i+2))=R (p^i) := by
    rw [prime_step hp h5,if_neg h2,hc];ring
  have hev (i : ℕ) : R (p^(i+i))=1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [show i+1+(i+1)=i+i+2 by omega,hrec,ih]
  have hod (i : ℕ) : R (p^(2*i+1))=0 := by
    induction i with
    | zero => rw [r_prime hp,hc];norm_num [sum_range_succ]
    | succ i ih => rw [show 2*(i+1)+1=2*i+1+2 by omega,hrec,ih]
  rcases Nat.even_or_odd e with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [Cases,hev]
    exact ⟨by omega,fun _ => ⟨p^i,pow_add _ _ _⟩,by omega⟩
  · rw [Cases,hod]
    refine ⟨fun _ => ⟨p,hi,?_⟩,by omega,by omega⟩
    rw [Nat.factorization_pow,Finsupp.smul_apply,hp.factorization_self,smul_eq_mul,mul_one]
    exact ⟨i,rfl⟩

lemma bad_extend {m n : ℕ} (hm : m≠0) (hn : n≠0) (hc : m.Coprime n)
    (h : BadExp m) : BadExp (m*n) := by
  obtain ⟨p,hp,he⟩ := h
  have hd : p ∣ m := by
    by_contra hh
    rw [Nat.factorization_eq_zero_of_not_dvd hh] at he
    exact (by decide : ¬Odd 0) he
  have hd' := hp.1.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hd)
  refine ⟨p,hp,?_⟩
  rwa [Nat.factorization_mul hm hn,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd',add_zero]

lemma single_mul {m n : ℕ} (hm : Single m) (hn : IsSquare n) : Single (m*n) := by
  obtain ⟨p,s,hp,hc,rfl⟩ := hm
  obtain ⟨x,rfl⟩ := hn
  exact ⟨p,s*x,hp,hc,by ring⟩

lemma classify {k : ℕ} (ho : Odd k) (hk : ¬5 ∣ k) : Cases k := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => simp at hk
  | prime_pow p e hp =>
    by_cases he : e=0
    · simp [Cases,he]
    have h₂ : p≠2 := by
      intro h
      subst p
      rw [Nat.odd_iff] at ho
      have := dvd_pow_self 2 he
      omega
    exact prime_cases hp h₂ (by rintro rfl;exact hk (dvd_pow_self _ he)) e
  | coprime m n hm hn hc ih ih' =>
    obtain ⟨hom,hon⟩ := Nat.odd_mul.mp ho
    have h₁ : ¬5 ∣ m := fun h => hk (dvd_mul_of_dvd_left h _)
    have h₂ : ¬5 ∣ n := fun h => hk (dvd_mul_of_dvd_right h _)
    obtain ⟨am,bm,cm⟩ := ih hom h₁
    obtain ⟨an,bn,cn⟩ := ih' hon h₂
    have hm₀ := (label_count h₁).1
    have hn₀ := (label_count h₂).1
    rw [Cases,r_mul hc]
    refine ⟨?_,?_,?_⟩
    · intro h
      rcases mul_eq_zero.mp h with h|h
      · exact bad_extend (by omega) (by omega) hc (am h)
      rw [mul_comm]
      exact bad_extend (by omega) (by omega) hc.symm (an h)
    · intro h
      have h' : 0<R m ∧ 0<R n := by
        constructor <;> by_contra! h' <;> nlinarith
      exact (bm (by nlinarith)).mul (bn (by nlinarith))
    · intro h
      have h' : 0<R m ∧ 0<R n := by
        constructor <;> by_contra! h' <;> nlinarith
      by_cases he : R m=1
      · rw [mul_comm]
        exact single_mul (cn (by rw [he,one_mul] at h;exact h)) (bm he)
      have hm₂ : 2 ≤ R m := by omega
      have he' : R n=1 := by nlinarith
      rw [he',mul_one] at h
      exact single_mul (cm h) (bn he')
end A282161.Sum

namespace A282161.Sum
open scoped NumberTheorySymbols
open Finset OMA.S_oeis_a282161

lemma bad_blocked {k : ℕ} (hk : 0<k) (hc : chi k=1) (hb : BadExp k) : Blocked k := by
  have hj : J(-5 | k)=1 := by unfold chi at hc;split at hc <;> omega
  obtain ⟨p,hp,hodd⟩ := hb
  obtain ⟨q,g,rfl,hq⟩ := Nat.sq_mul_squarefree k
  have hg : g≠0 := by intro h; simp [h] at hk
  have hd : p ∣ q := by
    by_contra h
    rw [Nat.factorization_mul (pow_ne_zero _ hg) hq.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h,Nat.factorization_pow,Finsupp.smul_apply,
      smul_eq_mul,add_zero,Nat.odd_iff] at hodd
    omega
  have hqj : J(-5 | q) = 1 := by
    rw [jacobiSym.mul_right' _ (pow_ne_zero _ hg) hq.ne_zero,jacobiSym.pow_right] at hj
    rcases jacobiSym.trichotomy (-5) g with h|h|h <;> simp [h] at hj <;> assumption
  obtain ⟨u,v,hu,hv,hne,he⟩ := two_bad_primes hq hqj (fun h => no_inert_root h hp hd)
  exact ⟨g,q,u,v,rfl,hq,hu,hv,hne,he⟩

def oddRem (n : ℕ) (v : Mark) := oddPart (remN n v)

lemma row_data {n M : ℕ} {v : Mark} (h : kept n M v) :
    1<oddRem n v ∧ chi (oddRem n v)=1 ∧ Odd (oddRem n v) ∧ ¬5 ∣ oddRem n v ∧
    R (oddRem n v)=2*shortSum (oddRem n v) ∧ oddRem n v ∣ remN n v := by
  obtain ⟨-,-,h₅,h₈,-⟩ := h
  obtain ⟨-,hc,hn,-⟩ := part h₅ h₈
  unfold oddRem
  refine ⟨?_,hc,?_,?_,halve hc hn,?_⟩
  · unfold oddPart;split <;>omega
  · rw [Nat.odd_iff];unfold oddPart;split <;>omega
  · unfold oddPart;split <;>omega
  · unfold oddPart;split
    · exact ⟨2,by omega⟩
    exact dvd_refl _

lemma unblocked {n M : ℕ} {v : Mark} (h : kept n M v) (hb : ¬Blocked (oddRem n v)) :
    1 ≤ shortSum (oddRem n v) := by
  obtain ⟨hk,hc,ho,h₅,he,-⟩ := row_data h
  have h₀ := (label_count h₅).1
  have hne : R (oddRem n v) ≠ 0 :=
    fun e => hb (bad_blocked (by omega) hc ((classify ho h₅).1 e))
  omega

noncomputable def viable (n M z : ℕ) : Finset Mark := by
  classical
  exact (screened n M z).filter (fun v => ¬Blocked (oddRem n v))

lemma viable_bound {n : ℕ} (hh : Hard n) (M z : ℕ) : (viable n M z).card ≤ a n := by
  classical
  have hmem : ∀ v ∈ viable n M z, kept n M v := by
    intro v h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  have h := estimate hh _ hmem
  have hl : (∑ _v ∈ viable n M z, (1:ℤ)) ≤ (a n:ℤ) :=
    le_trans (sum_le_sum fun v hv => unblocked (hmem v hv) (mem_filter.mp hv).2) h
  simpa using hl

lemma unique_shape {n M : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    {v : Mark} (h : kept n M v) (hb : ¬Blocked (oddRem n v)) : Single (oddRem n v) := by
  have h' := estimate hh {v} (M:=M) (by simpa)
  rw [sum_singleton] at h'
  change shortSum (oddRem n v) ≤ (a n : ℤ) at h'
  obtain ⟨-,-,ho,h₅,he,-⟩ := row_data h
  have h₁ := unblocked h hb
  exact (classify ho h₅).2.2 (by omega)

theorem profile {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (ha : a n ≤ 1) (M : ℕ) :
    max 2 (z^2020) ≤ (screened n M z).card ∧ (viable n M z).card ≤ 1 ∧
    ∀ v ∈ screened n M z, (v ∈ viable n M z ∧ Single (oddRem n v)) ∨
      ∃ g q p r, oddRem n v=g^2*q ∧ Squarefree q ∧
        Inert p ∧ Inert r ∧ p ≠ r ∧ p*r ∣ q ∧ z<p ∧ z<r := by
  classical
  refine ⟨abundant hn hh hz hu M,(viable_bound hh M z).trans ha,?_⟩
  intro v hv
  obtain ⟨h,hp⟩ := mem_filter.mp hv
  have he := (mem_filter.mp h).2
  by_cases hb : Blocked (oddRem n v)
  · obtain ⟨g,q,p,r,hg,hq,h₁,h₂,hne,hd⟩ := hb
    have hdiv := (row_data he).2.2.2.2.2
    rw [hg] at hdiv
    have hpr := (dvd_mul_of_dvd_right hd (g^2)).trans hdiv
    exact .inr ⟨g,q,p,r,hg,hq,h₁,h₂,hne,hd,
      lt_of_not_ge (fun h => hp p h h₁ ((dvd_mul_right _ _).trans hpr)),
      lt_of_not_ge (fun h => hp r h h₂ ((dvd_mul_left _ _).trans hpr))⟩
  exact .inl ⟨mem_filter.mpr ⟨hv,hb⟩,unique_shape hh ha he hb⟩
end A282161.Sum

namespace A282161.Sum
open Finset OMA.S_oeis_a282161

lemma code_first {n M : ℕ} {v : Mark} (hv : kept n M v) (hb : ¬Blocked (oddRem n v)) :
    ∃ c ∈ codes n, c.1=v.1 := by
  have h5 := hv.2.2.1
  have h8 := hv.2.2.2.1
  obtain ⟨he,hc,hn,-⟩ := part h5 h8
  have h := norm_lower h5
  rw [he,halve hc hn] at h
  have h₁ := unblocked hv hb
  unfold oddRem at h₁
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (norms (remN n v)).card by omega)
  obtain ⟨c,hm,ht,-⟩ := kept_usable hv hx
  exact ⟨c,hm,ht⟩

lemma seed_code {m p : ℕ} (hm : m ∈ seeds) (hp : 0<p) (hh : Hard (p^4*m)) :
    ∃ c ∈ codes (p^4*m), p ∣ c.1 := by
  obtain ⟨⟨x,y,z,w⟩,hv⟩ := (Set.ncard_pos (finite_reps m)).mp (seed_pos hm)
  change P m x y z w at hv
  obtain ⟨hw,⟨t,rfl⟩,⟨q,hq⟩,he⟩ := hv
  have h : (p*t*(p*t),p^2*y,p^2*z,p^2*w) ∈ reps (p^4*m) := by
    change P (p^4*m) (p*t*(p*t)) (p^2*y) (p^2*z) (p^2*w)
    refine ⟨by positivity,⟨p*t,rfl⟩,⟨(p:ℤ)^2*q,?_⟩,by rw [← he];ring⟩
    push_cast at *
    linear_combination (p:ℤ)^4*hq
  exact ⟨_,encode_mem hh h,by simp [encode,Nat.sqrt_eq]⟩

theorem extra_blocked {m p M : ℕ} (hm : m ∈ seeds) (hp : 0<p) (hh : Hard (p^4*m))
    (ha : a (p^4*m) ≤ 1) {v : Mark} (hv : kept (p^4*m) M v) (ht : ¬p ∣ v.1) :
    Blocked (oddRem (p^4*m) v) := by
  by_contra hb
  obtain ⟨c,hc,he⟩ := code_first hv hb
  obtain ⟨d,hd,hl⟩ := seed_code hm hp hh
  rw [count_codes hh] at ha
  apply ha.not_gt
  apply (Set.one_lt_ncard (finite_codes hh)).mpr
  exact ⟨c,hc,d,hd,by rintro rfl;exact ht (he ▸ hl)⟩

def enough (n M : ℕ) : Prop :=
  ∃ v ∈ lines n M, ¬Blocked (oddRem n v) ∧
    (¬Single (oddRem n v) ∨ ∃ w ∈ lines n M, v≠w ∧ ¬Blocked (oddRem n w))

lemma two_viable {n M : ℕ} (hh : Hard n) (h : enough n M) : 1 < a n := by
  classical
  by_contra! ha
  obtain ⟨v,hv,hb,h⟩ := h
  have he := unique_shape hh ha (M:=M) (mem_filter.mp hv).2 hb
  obtain ⟨w,hw,hne,hb'⟩ := h.resolve_left (not_not.mpr he)
  have hsub : ({v,w} : Finset Mark) ⊆ viable n M 0 := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,fun p hp hi => by have := inert_large hi;omega⟩,hb⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,fun p hp hi => by have := inert_large hi;omega⟩,hb'⟩
  have := (card_le_card hsub).trans ((viable_bound hh M 0).trans ha)
  rw [card_insert_of_notMem (by simp [hne]),card_singleton] at this
  omega

theorem reduce_arithmetic
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → ∃ M, enough n M)
    (hseed : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, Inert p → 8388608 ≤ p^4*m →
      Hard (p^4*m) → ∃ M v, kept (p^4*m) M v ∧ ¬p ∣ v.1 ∧ ¬Blocked (oddRem (p^4*m) v)) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply critical_iff.mpr
  rintro n ⟨hn,hh,h|⟨p,m,hp,hm,h₀,rfl⟩⟩
  · obtain ⟨M,hM⟩ := hfree n hn hh h
    exact two_viable hh hM
  obtain ⟨M,v,hv,ht,hb⟩ := hseed m hm h₀ p hp hn hh
  by_contra! ha
  exact hb (extra_blocked hm hp.1.pos hh ha hv ht)
end A282161.Sum

namespace A282161.Pack
open OMA.S_oeis_a282161

def witness (m p t q y z w : ℕ) : Bool :=
  decide (0<t ∧ t<p ∧ 0<w ∧ (12*((t*t:ℕ):ℤ))^2+(5*(y:ℤ)-10*z)^2=(q:ℤ)*q ∧
    (t*t)^2+y^2+z^2+w^2=p^4*m)

def ok (m p r : ℕ) : Bool :=
  if r<65536 then decide (1<r ∧ r<p ∧ r ∣ p)
  else if r<2^127 then decide (p ∣ (r >>> 16)^2+5)
  else witness m p (r%256) ((r >>> 8)%2^22) ((r >>> 30)%2^28) ((r >>> 58)%2^28) ((r >>> 86)%2^28)

def batch (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | i+1, r => ok m (i+11) ((r >>> (128*i))%2^128) && batch m i r

lemma sound {m p r : ℕ} (hm : m ∈ seeds) (hp : Inert p) (hh : Hard (p^4*m))
    (h : ok m p r=true) : 1 < a (p^4*m) := by
  unfold ok at h
  split at h
  · obtain ⟨ha,hb,hd⟩ := of_decide_eq_true h
    rcases (Nat.dvd_prime hp.1).mp hd with h|h <;> omega
  split at h
  · have he := of_decide_eq_true h
    exact (no_inert_root (m:=p) ⟨↑(r >>> 16),by exact_mod_cast he⟩ hp (dvd_refl _)).elim
  suffices aux : ∀ t q y z w, witness m p t q y z w=true → 1 < a (p^4*m) from
    aux _ _ _ _ _ h
  intro t q y z w h
  unfold witness at h
  obtain ⟨ht,hl,hw,hq,he⟩ := of_decide_eq_true h
  have hv : (t*t,y,z,w) ∈ reps (p^4*m) := ⟨hw,⟨t,rfl⟩,⟨q,hq⟩,he⟩
  obtain ⟨c,hc,hd⟩ := Sum.seed_code hm hp.1.pos hh
  rw [count_codes hh]
  apply (Set.one_lt_ncard (finite_codes hh)).mpr
  refine ⟨encode _,encode_mem hh hv,c,hc,?_⟩
  intro e
  rw [← e] at hd
  simp only [encode,Nat.sqrt_eq] at hd
  exact hl.not_ge (Nat.le_of_dvd ht hd)

lemma batch_ok {m r p N : ℕ} (hb : batch m N r=true)
    (hp : 11 ≤ p) (hu : p < N+11) : ∃ c, ok m p c=true := by
  induction N with
  | zero => omega
  | succ i ih =>
    rw [batch,Bool.and_eq_true] at hb
    by_cases h : p=i+11
    · subst p; exact ⟨_,hb.1⟩
    exact ih hb.2 (by omega)
end A282161.Pack

namespace A282161.Pack
open OMA.S_oeis_a282161
def data23 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af0000000000000000000000000000000000028000085236c07a31680f462cc0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000a1761807146140e28c54001310500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a30000000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000dda73805447cc0a898b400b6503000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000d10e140583e480b07cac000250100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280000f438f403cb6b8079645400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800003def7807846740f08cec0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000abae3405ac9d80b58a9400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000269000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000351000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000ff01f800e432c01c863400075030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000035922c06bee480d7dcac000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800003c819c06937240d26fc8001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b60000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000018000000000000000000000000000000000000200000000000000000000000000880000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004b018c05eee680bddcec000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000217f1405f6ca80bed93400025010000000000000000000000000000000280000c2ec140288df80511bec0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000c517c8024193c048327c0000d0100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d0000000000000000000000000000000280000029d5405c23c80b847ac0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015100000000000000000000000000000000000200000000000000000000000002470000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800008a846c03bcc28077983400025010000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002800002df2e8050926c0a125d40014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800006599b803fab6c07f56f4000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d90000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800005b0b2403f007c07e0278001ec03000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000363174045bd5808b7acc000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800009fbbe8002d2b40059c4c00b6503000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800008a313802193fc04327fc0000d0100000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000201000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800008b5bac01a5fd8034beb40014d03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002ef6d403aded8075bdcc0002501000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000017800000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800001ba60803ab5c40756b840000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002e554c0378cd406f1b28001ec03000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001710000000000000000000000000000000000028000060361802527f404a500c0007503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000149a34037116806e19b400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000004b69c03414c8068282400221050000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800005b11cc01d46a803a8d6c000250100000000000000000000000000000002800004f6014022fa78045f3f40014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000419bec0277b4804ef6740002501000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008000000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008400000000000000000000000000000000000280000656f4c00c2d780185b0c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000659e8c007547800ea90c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003352ac02508d804a1acc00b65030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800005f67cc001184800230ac00025010000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000028000023aa1402559c804ab36c000750300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001640000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000001450000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004220e800db50c01b69f400075030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000335118015a9b402b536c0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002800003c9a2c00cf208019e4140000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000037c75800b307c01660dc000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000005b6801936ac032767400b650300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000032104800a0e1c0141c3c0000d010000000000000000000000000000000280000357d740045e88008bcf40002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014700000000000000000000000000000000000280000335e08000abd4001578c000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000310000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002aea78007923400f246c0000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001e323400d15b801a2b540002501000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000fc6b4010ca7802194d4000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000154000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002800000daccc00fb5a801f746c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000101fb800ea55c01d419c00b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000da1d800d8f3c01b1e5c000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000017034c009fd38013fa54000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800001af2c800545cc00a8b940000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000004f49400c9e18019454c00b65030000000000000000000000000000000280000123528009b27c01363fc0014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000096f0c00a6a88014d5140000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae00000000000000000000000000000000000200000000000000000000000000290000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000ecfb80078cf400f19ec0000d0100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000010e48c005f21800be44c000250100000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280000115f14003cb88007972c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000002e74c00824e801049ec00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000055000000000000000000000000000000000002800000320b8007587c00eb0dc0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000065c4c006834800d067400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000053b68005567400aacec0000d01000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000006ceac0043238008644c000750300000000000000000000000000000002800000b4288000ac3c001587c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000008a588002f87c005f0dc00025010000000000000000000000000000000280000032cf40048f480091e7400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000097000000000000000000000000000000000002800000910c8001132c0022674000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000007aa0c001e5c8003cbb400075030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000003200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000016000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000006e9ac000eca8001d93400025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000498b400229f8004540c0002501000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000014b740027648004ec940000d0100000000000000000000000000000002800000529ec000da68001abb400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800000380880019c4c00338940000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000030a8c000f8b8001f18c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000025b18000a35400146ac0000d0100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000001b3180004cbc000995c000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000cf78000988c0013134000250100000000000000000000000000000002800000152ac0004ac800095ac0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a0000000000000000000000000000000000028000000f4ec0002818000504c000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000000ccb400015f80002bd4000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000012000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000090000000000000000000000000000000000020000000000000000000000000006000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000004f140001d380003a740000d0100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000355800015a40002b440000d01000000000000000000000000000000020000000000000000000000000010000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000008000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000000d980000a7400014ec0000d010000000000000000000000000000000280000000c5400007f80000fec0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000000258000059c0000b1c0002501000000000000000000000000000000028000000029400003d800007cc0002501
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert23 : batch 23 1014 data23=true := by decide +kernel
def data28 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af00000000000000000000000000000000000280000ffbf6c06103540c2068c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000a357f4080f69c101ed3c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a300000000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800013ad1f401c19d4038384c005eb05000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000f77eac058b6740b16cec0000d0100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280001298e6c0240cdc048199c000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000020911408765ac10ecc540014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000059d87407cd9bc0f9c18401199050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000002690000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000003510000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800010f124c025386404a6c24005eb050000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000074c75c06e42fc0dc77ec011990500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800002df7dc07618240ec302c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b600000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000180000000000000000000000000000000000002000000000000000000000000008800000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000041da3406ab14c0d670b4151a50700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000e95574015ab6c02b56b400075030000000000000000000000000000000280000112afc069cd640d39acc0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000064024405f19c40be336c000250100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d0000000000000000000000000000000280000e3453c00294dc00529b40000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001510000000000000000000000000000000000020000000000000000000000000247000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000ce82c4016418c02c831c0000d010000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002800001fdc1405aa22c0b5447400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800008b80c403ba25c07744b40000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d900000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000024ae8c0511fdc0a24124002210500000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000041428404c0de40981bcc0000d0100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000018366404e21ec09c43dc0000d01000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000a47334018c52c0318a540000d010000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000020100000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280000070de404a99c409533ac0007503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800005d541c036e6b406dcd840002501000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000017800000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800001c1db40410214081fb0c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002b666c03e792c07cf2740002501000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000171000000000000000000000000000000000002800006fcd94025e00404bc0040000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000041a71c03623b406c478400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004ec95c02d73cc05ae69c001b3050000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800006b08f401bc6640378cc40000d0100000000000000000000000000000002800005e950c02321f404642ec001b30500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000795c4c0002ff40005eec0014d03000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008000000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008400000000000000000000000000000000000280000464e34029323c052645c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800002e884c02e589405ca80c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000140d1402f3e5405e7c8c0002501000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000335f5c0291b8c05236fc00025010000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000280000347f740262b1404c562c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001640000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000001450000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004f210c0066a9400cd52c0000d010000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000253e1c01e943c03d28740000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000280000392eec015100c02a293400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000de84401d84c403b088c0014d0300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000191fdc0197b44032ed6c00b65030000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003c6754001e674003ccec0000d0100000000000000000000000000000002800001269f40198914033122c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000147000000000000000000000000000000000002800001c2974016023402c044c000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000031000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000210d9c0114fec0229fdc0000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000298334009411401286cc005eb05000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000ddc5c0131d740263b040002501000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001540000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000028000020d27400b734c016e52c002210500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000012e01400fe55401fca8c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000221ee400604e400c09ac0002501000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000228f5c003658c006cafc000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800001cb5fc006c48400d88ec00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000015e48c00a37640146ea4000750300000000000000000000000000000002800001f31ac000bf040017964005eb0500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000013fd3c00897bc0112f94000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae00000000000000000000000000000000000200000000000000000000000000290000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000fada400895240112a2c000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000011ef34006f12400de2440000d0100000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800000f8954006896c00d12f400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000010408400579ac00af33c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000550000000000000000000000000000000000028000002d3c400826bc0104e740014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000002fca4007ba0400f740c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000de7f4001a2b4003454c0002501000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000707fc004c7340098e44000750300000000000000000000000000000002800000b9d4400215ec00439e401199050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000664400561ec00ac0640047905000000000000000000000000000000028000006d3040044b9c00897340000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000009700000000000000000000000000000000000280000079324003272c0064e5c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000001737c00442740088e0400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000003200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000016000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000003628c00338ec00671d40000d01000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000075344000565c000acb40000d01000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000001dc002ca5c00594d40002501000000000000000000000000000000028000005edfc0009084001200c0014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000002e2940021dcc0043b940000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000004004c000725c000e4bc0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000289c0015b6c002b6dc0000d0100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000091c000e6bc001cd740000d0100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000001aecc000295400052ac0000d010000000000000000000000000000000280000019f640000f4c0001e7c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a0000000000000000000000000000000000028000000d62400055f4000ac04000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000000dd0c0001fec0003fb4000750300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000012000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000090000000000000000000000000000000000020000000000000000000000000006000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000001ab4000313c000625c0002501000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000000e7400022fc00045dc0002501000000000000000000000000000000020000000000000000000000000010000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000008000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000000ddc0000bd400017a40000d0100000000000000000000000000000002800000013ac000061c0000c1c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000007fc000052c0000a3c00025010000000000000000000000000000000280000000154000046400008e40002501
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert28 : batch 28 1014 data28=true := by decide +kernel
def data79 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af000000000000000000000000000000000002800022eb0bc0202c1804058140002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000adf8b80ec7d4c1d8fa9c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a300000000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800013d7d240c2ed68185dab4000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000206d564036282806c473400b650300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280000f41ee80cc3c7c1987454005eb050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800010321640c536e818a6dac000750300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000147d5c80a47bb4148f78400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000002690000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000003510000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002a07bc0d428a81a85a6c00b65030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003f071c0caf378195e6d4000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800015637dc082d5e8105abec0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b60000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000018000000000000000000000000000000000000200000000000000000000000000880000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800006d28680b41f1c168302c011990500000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800005b55040ae47f815c990c00b6503000000000000000000000000000000028000061e7bc0acb508159732c00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000a197840a10a781421e0c00b650300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000028000177e39c01e1c6803c38f40007503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001510000000000000000000000000000000000020000000000000000000000000247000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001639db800d0ca401a102c00b65030000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000a606840870ad810e159400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000d5160406d3b8c0da7e18008d40500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d90000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800010871b804913f4092310400b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000130240c00ee9dc01ddab8008d40500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800007acca807893540f127a40014d03000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000123700c00217bc0042df8001ec0300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000201000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800008d0d8806c68bc0d8ccd4005eb05000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000d8f5c403f4c8807e8ff400b6503000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000001780000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280000ebd27c0236eec04662d8099cc0900000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000c798a804012540802dc400b6503000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000017100000000000000000000000000000000000280000cd1bcc033d584067ac88001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000d594e8027bb9c04f77340000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000d073c80194fbc0329f740000d010000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800008136a8048d29c091a094005eb050000000000000000000000000000000280000850b6804637b408d7d84151a5070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000014b69c05ab1780b563140007503000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000800000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000840000000000000000000000000000000000028000011cc44056af280ad5e3400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800002d7b38052da7c0a5b4f40000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000ac817c017ed0802fda0c0000d0100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000028175804d052409a185401199050000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000280000a7bc18006349c00c69340000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000016400000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000014500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000038a61c036d76806daeb40002501000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000028000056804802bde4c057bc9c0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002800007c6b1800196d400336c400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000062aa78018e7b4031d0640014d0300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002c42bc02a5c08054b80c0000d0100000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000027d71c029d678053b60c00b6503000000000000000000000000000000028000063ed84005d04800ba9ac00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001470000000000000000000000000000000000028000046b7bc01c8b480390d7400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000310000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003342e401e9e1803d331400b65030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000072f8022d92c045b23c0002501000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001facfc01ea30c03d4698001540500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000154000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002800002f6f48016f89402df1240000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000032bcd8013fa14027f4240000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001237fc01a5228034a43400025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002fae4800fde9c01fbd14000750300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000033187c0087f68010feec0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002e215c00bd16801799b400b650300000000000000000000000000000002800002e6b4800aecfc015e31400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800002d4274004e644009d388008d40500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae000000000000000000000000000000000002000000000000000000000000002900000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000025e4c4007b41800f681400025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001a359c00d6b5801ad6ac0000d0100000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800001ee5180081dc40103b8c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800001a8744009a318013461400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000550000000000000000000000000000000000028000002421800dd23401ba484000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000018f89c006fba800df76c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000015633c00500f800a0b0c00b6503000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000094b04008a978011531400075030000000000000000000000000000000280000139f540036ae8006d25c00479050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000013a74c0021b48004331c00479050000000000000000000000000000000280000139088001558c002aafc00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000970000000000000000000000000000000000028000010d268001f174003ec0400b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000102ff80009014001204400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000320000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000001600000000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000caa84001ead8003d59400025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000c5b1c0004208000842c0002501000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000a7654000482400091c8001ec030000000000000000000000000000000280000092864001fd98003fb1400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800000809f8002198c004331c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800000350a8002b86400570ac0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000517fc00025140004ba8001ec0300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000218b400135f80025de401199050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000272bc000b008001600c0000d0100000000000000000000000000000002800000019c40013bac0027058008d405000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a0000000000000000000000000000000000028000001bdcc000543c000a6f8001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000001701800039bc00073940002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000120000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000900000000000000000000000000000000000200000000000000000000000000060000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000091a800036a40006d4c0000d01000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000003e08000347400069e40014d030000000000000000000000000000000200000000000000000000000000100000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000080000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000023840000fc80001fac000250100000000000000000000000000000002800000015280000f4c0001e7c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000177800000140000044000250100000000000000000000000000000002800000002f800007640000ecc0000d01
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert79 : batch 79 1014 data79=true := by decide +kernel
def data119 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af00000000000000000000000000000000000280002a9484803496b40692d6c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800025bea4808ee9f411dcacc00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a3000000000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000234b95809a5664134ace4000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000284fb4c03013680602fec00b650300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800005b8e3411941e823283b40002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280002716e5401825f80304c0c000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280001eeeea809b5f5c136bebc0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000002690000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000003510000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800021a2d380660f840cc1f2400025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000221d6a803c70dc078e1dc000750300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280001b3e34c097e19812fc3340000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b60000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000018000000000000000000000000000000000000200000000000000000000000000880000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800017f1c78097f79412fef0c000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800018fbcac07fbb980ff77340000d01000000000000000000000000000000028000115ec280b3f394167de0c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800019f55f406f86d80df0d94000250100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d0000000000000000000000000000000280000a586640c4175c1883038001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001510000000000000000000000000000000000020000000000000000000000000247000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000d3b60c0ab6fd8156df9400025010000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000099b140bd196817a2e2c005eb050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000182fecc029422805288f4005eb0500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d90000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800007ed38c0a0edf8141dbd400025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002f8db80a6999c14d2a1c00b650300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800006d864809b0fbc1361f9c0007503000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000117cfe4063a8380c75e7c011990500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000201000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800002bffb4098aeb8131545400b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800006d056c0858dd810b1bcc0002501000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000001780000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280001278774022058c0440998001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000a5d4e8070a4b40e1494c0002501000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001710000000000000000000000000000000000028000110db5802acba40559764000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000046b2b807af7f40f5efec0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000134bc80763e7c0ec7bfc0014d030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800006b340c06787580cf0e9400025010000000000000000000000000000000280000b85a3804dcb8409b9724000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000fa03cc0043b480086d7400b6503000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000800000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000840000000000000000000000000000000000028000078e70c05c25180b84a340000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000d6159402a6138054cb8c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800008c194804cd2f4099a5cc0002501000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000cd13f401fd64803facb400075030000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000280000afac9403099480613274000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001640000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000001450000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004f668c04116980822c340014d030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000849a980287364050e6e40002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000028000098c234000a6b8001445400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000067bbdc0296724052d548008d40500000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800006df1d801d92ec03b2ef400b65030000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001fab1803603d406bfe8c00b650300000000000000000000000000000002800003b3f6c03089f80611d0c00b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000147000000000000000000000000000000000002800006a63ec015a7a802b4f34000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000310000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003a2a0c0270c1804e214c00b65030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800005b683c00c955c0192938001ec03000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800005434980114414022880c0002501000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001540000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000028000000156c026602804cc06c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800004906980119c4c02338b400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000038aa68016641402cc82c0000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003fe9b800fb9ac01f7374000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800002b688c016c8a802d883400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000292134016a3d802d48ac0014d0300000000000000000000000000000002800000fdc8c01be9a8037d334000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000037a10c005e03800bc054000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae0000000000000000000000000000000000020000000000000000000000000029000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000057eac016b6d802d6dcc0002501000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000031ae8015d2e402ba5c40000d0100000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280000062db401378c8026f18c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280000289b78004b40400968040000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000550000000000000000000000000000000000028000021610800826f40104dcc0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000108fd800e5e5401cbcac0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000018b5800d40bc01a785c00b6503000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000167ff4006266c00c4b58001ec03000000000000000000000000000000028000011efc80085184010a2e40007503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001103dc008125c0102338001ec030000000000000000000000000000000280000131c04006aef800d6bfc01199050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000097000000000000000000000000000000000002800000e4f6c007135800e26cc000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000009ed18007ba2c00f747400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000003200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000016000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000002c1780073c3c00e787c0000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000bec8c00433c800867740002501000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000a265400388d800711cc000250100000000000000000000000000000002800000c69b4000a5c80014a940014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800000a98d8001e924003d26400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000054704002fc04005f5c80030c05000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000051c540019ed80033d94000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000061ec001d9b8003b36c0000d0100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000201c001955c0032c38001ec030000000000000000000000000000000280000014cf40016248002c4740002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a0000000000000000000000000000000000028000000dadc000f73c001ecf8001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000001d9ac0001f380003e740000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000001200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000009000000000000000000000000000000000002000000000000000000000000000600000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000e1280001efc00034dc00b6503000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000008f4c000238800046f40002501000000000000000000000000000000020000000000000000000000000010000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000008000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000001bcc00018980003114000250100000000000000000000000000000002800000030cc00002f8000060c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000156c00008a8000113400025010000000000000000000000000000000280000000834000087800010ec0000d01
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert119 : batch 119 1014 data119=true := by decide +kernel
def data191 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af00000000000000000000000000000000000280002727b64111beb42237ee8001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280001ed168813e285c27c50d4000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a30000000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000068d64176f2f82edef0c00b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000251a264102980c204b518099cc0900000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800030f80e8052faa40a5ec2c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280001e045c811b8114236fd84005eb0500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f00000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800021463380f65d641ecb75400479050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000269000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000351000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000e778a413a97e827538ec00b65030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800029ca73806deeb40dbdd640000d0100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280002ac1adc0427418084e8540007503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b60000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000018000000000000000000000000000000000000200000000000000000000000000880000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800027e69c4033a7140674fa8001ec0300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800025d8f440405928080b22c00075030000000000000000000000000000000280000473cc411338c822671ac000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000e70e580fe49441fc92ac000750300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d00000000000000000000000000000002800002bbc04108d458211a40c005eb05000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015100000000000000000000000000000000000200000000000000000000000002470000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800022aa894005a78400b4e8800154050000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000679a040eb19781d633ec0014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280001edd08402d2a1805a4b1400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d900000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000119bf2c0afa87c15f4f78001ec0300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000185c40c07a00440f3ff08001ec0300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800009596640c2da08185b42c0002501000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800014c77d4089be441137e08001ec030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000020100000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280001b2e99800e31e401c60540047905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000160a924056fe180ae054c00b6503000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000001780000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280000f792a8084d1bc109956c01199050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000011d7740aaa6f81555bfc0119905000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001710000000000000000000000000000000000028000081e0e80992f041325e0c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000137c508050376c0a06edc0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000147d07c020a9180415b4c00b65030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800013958e80236c9c046da340014d0300000000000000000000000000000002800006e0bd4086ea5c10dd338001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001391a2401612f402c2768001ec03000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008000000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008400000000000000000000000000000000000280001020c84046b69808d764c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000acfc8c06bc33c0d784f8001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000101a36c031fa24063f5c8001ec03000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000e1cedc046363808c6c5400025010000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002800006ccef406a705c0d4e238001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001640000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000001450000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001494e405d7ac80baf5ac00025010000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000b1a21802c42540588dc400b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000028000011fc1c0562db80ac5b740000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000021a69804d559409aab44000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800009857ac0196024032bec8001ec0300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000017551c045f7b808be65400b650300000000000000000000000000000002800001bf57c044f368089e6ec00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000147000000000000000000000000000000000002800008fba6400ff50c01fe898001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000310000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004b7f98030f02c061e07c00075030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004e237c02969b8052d3740000d01000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000034e01c02ed92805db6f4005eb050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015400000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000280000417438026d1ac04da33c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800005d3be8015b49c02b69340000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800005199fc016717802ce2d400025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000122340295324052a7c8001ec0300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000010a49c025378804a51140258d07000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001b55a4022dfec045c158001ec030000000000000000000000000000000280000518d0c001127c0022678001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000452eec0098fe80132344004790500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae000000000000000000000000000000000002000000000000000000000000002900000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000036bdfc00f713801ee2740000d01000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000134e3801a533c034a64c001310500000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800001da6fc015181802a301400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000031a3e80087c3c010f8740000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000005500000000000000000000000000000000000280000178464012cea80259d34000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000009e1b4013fde8027ff4400479050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001b2ff400b96a40172bc8001ec03000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000016c0c800af164015df54004790500000000000000000000000000000002800000a84a400ddc8c01bba98001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001932fc00864a8010c96c000250100000000000000000000000000000002800001c1538005a07400b40e40000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000097000000000000000000000000000000000002800001b06e400010b800021540002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000047f0400b1c28016382c00075030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000032000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000160000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000078324008ac3401156e8001ec0300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000008855c007b26800f6dec00b6503000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000e29c80039b8c007361c0014d0300000000000000000000000000000002800000fcfa80005d24000ba4c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000001f494006697c00cd478001ec030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000003b59800485b40090b640000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000071b14001955c0032938001ec0300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000053b8c00042c40008408001ec030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000250a4001b918003724c000250100000000000000000000000000000002800000424740006e84000db88001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a00000000000000000000000000000000000280000009c4800148d400291a40000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000001fa6400095580012aac0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000120000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000900000000000000000000000000000000000200000000000000000000000000060000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000125dc0000e780001cd4000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000c1ec00021a400041c8001ec03000000000000000000000000000000020000000000000000000000000010000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000008000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000000888000229c000455400025010000000000000000000000000000000280000002c88000138c000271c0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000013680000dd40001ba40000d0100000000000000000000000000000002800000005e40000798000184c00b6503
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert191 : batch 191 1014 data191=true := by decide +kernel
def data223 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af0000000000000000000000000000000000028000192fdfc17ef6682fdebd40014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800037815180833cc4106706c00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a30000000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002859b9c11c417823882d4000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000131242417854a82f0a934000250100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000365fcf80026704004cdec0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280002f237e40b83208170642c000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f00000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800031d3264063b46c0c76a58001ec030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000269000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000351000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001bb9884129da48253b4ac00025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800029b381c0abae381575c8c000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280002dd5c38052ee9c0a5cf2c0119905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b6000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001800000000000000000000000000000000000020000000000000000000000000088000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000ac7f6412fe1a825fba3400b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001abd45c0e810881d0220c0014d0300000000000000000000000000000002800023d6b8409a7818134f01400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000176eda80f4a2dc1e945d4000250100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000028000215296409f9bc813f37740002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015100000000000000000000000000000000000200000000000000000000000002470000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800024b91c40352c1406a59a8001ec030000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002800019498a80b9331c17267340014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000ab5cb80e7342c1ce5f3c00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d9000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000e291980d276041a4ec0c0000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004414dc0e3de681c7bccc0000d0100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001065a040bd2d2817a5a340002501000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001a68e0406eb1780dd62f40000d010000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000020100000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280001ae4854055e0240abbec8001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001aa085c027bc9804f79140002501000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000017800000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800000df7380bab7641756eac000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000b242e80a6852414d0a4c0000d01000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000171000000000000000000000000000000000002800016bfc1c0458f3808b1e6c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000047c57c0aad208155a3f400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800011e2f98063cb7c0c797f40014d03000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000b988240845528108a13400b65030000000000000000000000000000000280000cdc59c07cf4b80f9e05400b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800014da6b802294b404529840002501000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000080000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000084000000000000000000000000000000000002800001297a809203e412407cc0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800010f03e804c85740990ae40000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000f2f8c40514bc80a297ac00025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001f671808427741084f0400025010000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000280000e7d37c048696c090d458001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000164000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000145000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000a179fc047557808ea1d400b65030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000c5aca802aed44055d16c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000280000c5ed5401e31a403c61c8001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000605d1c0496a68092d4b4000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000037cf1804a7c34094f8640000d0100000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000048dcfc045211808a41340014d030000000000000000000000000000000280000a641e800e514401ca26c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000147000000000000000000000000000000000002800008a0d780242ef40485e04000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000031000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000210b8403e853807d0a8c00025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000274558037da8406fb52c0007503000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800007e94ac0036118006d03c011990500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000154000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002800007519c400427780084eec0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000693d88013192c026323c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003a94cc026297c04c55380030c05000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000174df802b7084056d7ec00b650300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280000101a0802852a4050a52c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000013655c026fa7804df5ec0014d0300000000000000000000000000000002800003a6ce401d85e803b0bb4000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000023703c01f2f2803e676c00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae000000000000000000000000000000000002000000000000000000000000002900000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000015f14801db24403b648c0000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001a0dd401b8d88037291c011990500000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800001d8724017762802eec3400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000023653c01438a8028713400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000550000000000000000000000000000000000028000026a53c00f9a1801f341400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800002fe234005937c00b2878001ec030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000242bb80083a24010734c0014d03000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001d023c0099ae801335d40000d0100000000000000000000000000000002800002062e80065c8c00cb8fc0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001b73dc008eee8011ddb4000250100000000000000000000000000000002800002133d4000cc2400199c8001ec030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000970000000000000000000000000000000000028000016ce68008286401050ac00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800001443d800826fc010571400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000320000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000001600000000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000fd11c007264800e437400b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000003a43800926740124ce40000d01000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000ceba800559dc00ab3d40002501000000000000000000000000000000028000002fdb8007885c00f10b40000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800000ea3a400276b8004ed5400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000096f680030b8400618740022105000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000004771c00346d40068c28001ec0300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000003e548001da9c003b51400075030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000149480021844004306c00025010000000000000000000000000000000280000043c48000cbec00197bc0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a000000000000000000000000000000000002800000300280007604000ec0c0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000014fc8000fbbc001f7740000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000012000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000090000000000000000000000000000000000020000000000000000000000000006000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000013dc400012180001b1400b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000a0dc00045e80008bb40002501000000000000000000000000000000020000000000000000000000000010000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000008000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000004e380000dfc0001bf40000d010000000000000000000000000000000280000002a0400017980002f2c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000252400005f80000bd400025010000000000000000000000000000000280000001bbc000026800004b40002501
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert223 : batch 223 1014 data223=true := by decide +kernel
def data263 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af00000000000000000000000000000000000280000211a541cb6418396d14c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000f0b5981b94ffc3729c84004790500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a300000000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800017b17281960d9432c120c00b6503000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001dd8b3817aa8242f55064000250100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000132cf6c18fa2b831f4594000750300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000383600c06f6f780ded5d400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f00000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800037eb7140270a6804e1dec00b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000026900000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001700000000000000000000000000000002000000000000000000000000035100000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000364fb1800453b4008a76c0000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800027a4d140f387f81e706d400b650300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800002d77c416ece782dda0640047905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b60000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000018000000000000000000000000000000000000200000000000000000000000000880000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800013f4e1413515e826a22b400b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002b3d628068ae6c0d165f400b650300000000000000000000000000000002800001fe8ac144cd2828999540014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001f096080e9479c1d28f3c0000d0100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d00000000000000000000000000000002800023e16f40b0930816126140000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001510000000000000000000000000000000000020000000000000000000000000247000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001dac4c80c736ec18e6dd40000d010000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000bbac2410c5e64218ba880030c050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000044e978106b02420d696400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d9000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001ec73ec07de0a80fbc16c000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000214f84804a480c094993400b650300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000066702c0ed5de81dabbec0002501000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000088f1dc0e5d1dc1cba238001ec030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000020100000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280001ff67f4007c29800f85140002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001cde60802cc3840598a7c0047905000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000001780000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280001c00f7401fcae803f95cc0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800012c2ad4094ee28129d7ac005eb05000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000171000000000000000000000000000000000002800012a064808a879c11513dc005eb050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800017add5805336c40a65f7c01199050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800008b08d80a4eb54149d68c0002501000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001172d94072cccc0e59bd80030c0500000000000000000000000000000002800016461a8036bd3406d7a6c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001722d5c01030240206748008d405000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000080000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000084000000000000000000000000000000000002800015add180221f7404435cc00b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800005a7434096505812ca0ac0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001251df80435984086b2dc00131050000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800014242ac007bbb800f72cc005eb050000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002800011fb5d8030046c06008b4000750300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000164000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000145000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000ab1c4c04f56a809ea8ac005eb0500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002800008c9d6c05638b80ac71540002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000028000022711806463d40c8c7d4001310500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000b3d35402d970805b3574009850700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000446a7804fa29409f450c00025010000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003d717804e55e409c9dbc01199050000000000000000000000000000000280000b4972c00f771401eeca8001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014700000000000000000000000000000000000280000767238038dd74071bacc000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000003100000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000018d164044e3dc089c0b8008d4050000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800008e2b1c000ca2400192c8001ec03000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000035fa54038a5f407152e8008d4050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015400000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000280000377cf40335ea8066be4c0014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800003fd64402f31dc05e6538001ec030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000064e288016298c02c5c3400b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000048bd8c023fc18047ef1400b650300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280000303bb8026e87c04dcd840047905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800005925140111558022219400b650300000000000000000000000000000002800004cae980199e8c033463400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800002933e80213c7404278cc000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae000000000000000000000000000000000002000000000000000000000000002900000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000037b2b8017173402e2e4c00025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004726f8006a76400d523c004790500000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000030a4f401388b8027115400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800003982c800ac7cc01590940014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000055000000000000000000000000000000000002800000a5c9c018dc04031b688001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000346514005528800aae2c00b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002aa368004fab4009f54c0002501000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001fe94800a2e1c0145c1c0002501000000000000000000000000000000028000004206c011146802228ec000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000222e7c0062ee400c5c48001ec03000000000000000000000000000000028000011509800e263401c5a7401199050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000097000000000000000000000000000000000002800001b01d40076ef400edf68001ec030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800000f988800b43f401686ec0014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000320000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000001600000000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001597ec005144800a28940000d0100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000013629c00530c800a53840119905000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000f8568004ff2c009fe540000d01000000000000000000000000000000028000005fc08007e13400fb94c00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000010ef4800093ec00130f400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800000c93b40008c740011fe8008d405000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000008c58c0016658002cc94000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000440b8002010400401e400075030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000415180017ac4002fea400b650300000000000000000000000000000002800000397140018cb800319740000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a0000000000000000000000000000000000028000000faec0017a38002f454000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000002c7b4000047800009ec0014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000001200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000009000000000000000000000000000000000002000000000000000000000000000600000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000696c00093d80012794000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000b0ac000474800097ac00b65030000000000000000000000000000000200000000000000000000000000100000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000080000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000052980001194000232c0000d01000000000000000000000000000000028000000472800007bc0000f7c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000002a3800004ec0000534005eb050000000000000000000000000000000280000000a140000ce800019ec0002501
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert263 : batch 263 1014 data263=true := by decide +kernel
def data463 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af000000000000000000000000000000000002800036789981d510243aa204c0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280002c687fc20022d840044b40014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a300000000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800027f4ebc1fd04583fa08940002501000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001cbbd2821aec44435d88c0000d0100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800033e68341a40218347f62401199050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800047736040d4c00c1a98718008d40500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280002e1aa641a32df43465a68001ec030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000002690000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000003510000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800047b339c033e3a8067c76c00025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800010ffcf81e0e17c3c1cc1400b650300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280002bf1c7c17479382e8e95400b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b6000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001800000000000000000000000000000000000020000000000000000000000000088000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000900b481bf1e8c37e3d1c0000d0100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280003100ba40feb4d81fd69b40000d0100000000000000000000000000000002800013c45a4197815832f0bcc00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280003b6afc402b35580566a94000250100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d0000000000000000000000000000000280000458d9419c46bc3388678008d405000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001510000000000000000000000000000000000020000000000000000000000000247000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001f65da813a40dc27481b40000d010000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000f3be3c164ccf82c999ec0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000a6f058156eaa42add54c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d9000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002e6bcf803646e406c9bd401199050000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800019a6308113c484227892c000750300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001145858127fdcc24ffb9c0000d01000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800025b18640a3d158147a754005eb05000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002010000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000116b854114dc44229bac80030c05000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002545a8c056bce80ad6bc40119905000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000178000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000259d1f8005399c00a652c0119905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800011504fc0eb69a81d6d34c0000d01000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001710000000000000000000000000000000000028000233581c027dce804fb52c005eb0500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000227aebc02b08d805610b40014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000176d2bc0a30fb81461f8c00025010000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800016511a409e925813d24cc000250100000000000000000000000000000002800015dc21c09fc5b813f8b4c000750300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001d9f08c03d868407b0e88001ec03000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008000000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008400000000000000000000000000000000000280000ab91380c441fc1888d1400b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280001aa785c04f41b809e83540002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000116e564096988812d320c0014d03000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001ac32240003a48000748c0000d010000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002800013a2d880740ae40e80cac00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001640000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000001450000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800007d0a3c08725e810e42b400b650300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002800007e77c8081cf1c1039e340000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000280000ca4ff8063de7c0c7bcf40000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002d7f38078faac0f1ec3c00b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800007a4c9806319d40c633840007503000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000ddc10402fddb805fbb8c00025010000000000000000000000000000000280000222b0406c03a80d8106c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014700000000000000000000000000000000000280000cdead802e61a405cc7ec005eb0500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000031000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000cdc2dc00a138801426ec00075030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000aa8d6c0240e640481b48001ec03000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000a683f8021a4cc043499c0000d010000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015400000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000280000a8971c006bca800d796c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000056c2804921fc0924d1400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000601b380330284066050c0000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800008f127c006dc0800daef400b650300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800004ebf3c02f5cd805eb9ac0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800007e0e9c00b86880170d2c0002501000000000000000000000000000000028000074dd3c016436802c86cc0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800001a6e58031045c06208b40000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae0000000000000000000000000000000000020000000000000000000000000029000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000561ec8017666402eccec00075030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800005e5e04008eed8011d49400b650300000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000043f0880181e7c0303cf40000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000052aac80018ecc0031d9c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000055000000000000000000000000000000000002800002a740801ba904037520c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000042c24400b3248016647400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000039b8ac0042b640085848001ec03000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001493680155c8402ab90c0000d01000000000000000000000000000000028000032f4440008b18001161400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000019a5b4012a1dc0254238001ec0300000000000000000000000000000002800000c3a88014b7840296f0c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000970000000000000000000000000000000000028000005e1fc012a258025449400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800000611780115e0c022bc3c00075030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000032000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000160000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000184a980098c2c013266401199050000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800001568a40095d08012ba140000d01000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000048bd800b2a0c016541c0000d01000000000000000000000000000000028000016301c004cdf40099a68001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280000159ea8002d904005b1ec00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000039e9c00752a800ea5540000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000002bf24005634800ac6ac000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000070e58001dd6c003bafc000750300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000dcc40031b28006364c0000d01000000000000000000000000000000028000006943c0005498000a94c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a00000000000000000000000000000000000280000048cfc00035a8000623400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800000210a40015e08002bbf400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000001200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000009000000000000000000000000000000000002000000000000000000000000000600000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000001b0dc00045f80008bf40000d0100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000e98400063e8000c7b40002501000000000000000000000000000000020000000000000000000000000010000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000008000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000000a8400036080006c2c00025010000000000000000000000000000000280000001cfc000297800052f40000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000003728000061c0000c340000d01000000000000000000000000000000028000000057800011fc00024140002501
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert463 : batch 463 1014 data463=true := by decide +kernel
def data703 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af00000000000000000000000000000000000280003cebc8426422a84c8453400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800067c7bf400a4ab8014a23c010290700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a30000000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002130adc2a70e0854e1d0c001b305000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002d34e88278dbec4f1c5e4011990500000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800050f883817839142f073240014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000312f53824897fc4912fd4000750300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000444e5481b7825436ef69c01199050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000269000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000351000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002698f5823c3f0c4787e1c0000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002200324230bb08461716c005eb0500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280004198274176c9482ed93fc0022105000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b60000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000018000000000000000000000000000000000000200000000000000000000000000880000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800042fb47411b13dc2362938001ec0300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800047c65b80925204124b21401199050000000000000000000000000000000280003d2b32412d995825b32cc00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000019405820e73d441cf0c400b650300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d0000000000000000000000000000000280004731f58003afdc00751ac0119905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015100000000000000000000000000000000000200000000000000000000000002470000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800006f5edc1d965283b2ca6c00025010000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280003e589d406f01bc0de01f8001ec030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280002512b6815580cc2ab0fa4011990500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d90000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800034fe6c80a7f77c14feef40000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800007c2e5c1946238328c56c0014d0300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800034d8e98072fc7c0e5f8f40000d01000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001ef85f413f802827f0e5c011990500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000201000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800025ddf7c101fecc203fe180015405000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000266a6f80d16a941a2d5240000d01000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000178000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000060709c148e518291c58c005eb050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000172ec3811ab97423572e40000d01000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001710000000000000000000000000000000000028000133273c11ab21423562a8001ec03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280001b716b80ee12d41dc2104005eb050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002844f44002e378005c6d40002501000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002145de808e2cec11c59dc0000d01000000000000000000000000000000028000117b4e80f580941eaf31c0119905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800016e07fc0d92b681b256cc0000d01000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000080000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000084000000000000000000000000000000000002800017c1f380c44b4c188969c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000205e768069745c0d2f1d400b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000a04c6c0e6089c1cc13780030c050000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800020ef4f800beb74017d70400025010000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000280000f520c80c3f804187e6ec00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000164000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000145000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000b864e40a03bb81407754000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002800017394580352e4406a59140047905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000280000501b180a2243414448640000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000fdb288063da740c7be0400b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800009e517c0782f280f0553400b650300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000112f3040396138072c24c0007503000000000000000000000000000000028000129b33c012ae080255c140000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000147000000000000000000000000000000000002800000ac3dc07ef6cc0fdef18001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000003100000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000067b12806836a40d06d7400131050000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000e780840096578012caf40000d01000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003467bc061ec540c3da28001ec03000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001540000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000028000078d8d404bffe80980ddc011990500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000075ceec04930a409262c8001ec030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000ae266401a4818034871400b6503000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000aef05c00ce708019ce2c000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000083402802af05c055e0d40002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000218a8046e57408dcae40000d010000000000000000000000000000000280000999a5c00d71a801aec6c00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000083832401407780280ecc000750300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae00000000000000000000000000000000000200000000000000000000000000290000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800007914a400c4f780189ed4000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000062584801ddbcc03bae7c00b650300000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280000675c3c00c310801858f400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800005e0324011a488023492c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000550000000000000000000000000000000000028000008bcbc02923f8052510c00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000043488801943cc032879c0000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000010ba4801f571c03eae540002501000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000003a1801ca794039529c004790500000000000000000000000000000002800003ec0b4001223800247e40047905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003ac168006063400c0c640000d0100000000000000000000000000000002800002a6e840125b78024b6d400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000970000000000000000000000000000000000028000031cbb8006771400cee240000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800003039f800200b4004018400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000032000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000160000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000257a080061c1c00c3854000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000015f68c00d42c401a85080015405000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000176ca4009430801286340007503000000000000000000000000000000028000002809c00d8a2c01b12d8001ec0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000010454800a109c014215400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000080504008844801108ac0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000ea61c001dba8003b734000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000009f358000c5fc0018c140002501000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000089e78000213400042640000d010000000000000000000000000000000280000015a3c0039918007320c0007503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a000000000000000000000000000000000002800000530a8000facc001f57c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000021be8001d0ac003983c00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000012000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000090000000000000000000000000000000000020000000000000000000000000006000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000009dfc000f398001e7340000d01000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000010e3c0007f18001074c00b65030000000000000000000000000000000200000000000000000000000000100000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000080000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000092dc0001028000173400b65030000000000000000000000000000000280000004f4c00027840005088001ec030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000431c00008f800011d40002501000000000000000000000000000000028000000131800014bc00029740000d01
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert703 : batch 703 1014 data703=true := by decide +kernel
def data860 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af00000000000000000000000000000000000280006e97c0c0fe3d1c1fc7a3c0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280001c5108c31c0934638116c0014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a30000000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280005a146c41d281343a50b8400b65030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800013321c430604b460c128400b650300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800058439941ae085435c108c000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000257f27c2c165f4582d50400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280002751fe429e579c53caf5400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000269000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000351000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280006217254023ba3c047749c00075030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280005d2bddc07027fc0e041ec011990500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000015c32429844c4530806c00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b6000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001800000000000000000000000000000000000020000000000000000000000000088000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280004e963b40faaa6c1f5584c004790500000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000ecb26c24516dc48a2cbc0014d0300000000000000000000000000000002800041ac7bc16146242c28c4c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280004c2a7f40cd6bec19ad7d40000d0100000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d0000000000000000000000000000000280000f20eec228f4c4451f2a400b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015100000000000000000000000000000000000200000000000000000000000002470000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800022a9d9c1d0663c3a0cc740000d010000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280002b43f041935b04326b5ec00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000413edbc067fecc0d0023c005eb0500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d90000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800017765941aae1d4355c38c0002501000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001c4d6241937ed4326fda40000d0100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280003b2a7b406cf4ac0d9e9340007503000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000328fd1c0e88dcc1d1182400479050000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000020100000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280003451e4c0b04c64160a1e400b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000303948c0a45d9c148bb5c0007503000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000017800000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800030402d407c185c0f82fbc001b305000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800031c7fc40438f440871e6c0002501000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000017100000000000000000000000000000000000280002da6e9c076e8940edd1240000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000bb071c14aeb34295d7640014d030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800020561a40db336c1b65dbc00b65030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800028d261405d89ac0bb137400025010000000000000000000000000000000280001e8b2540d45b3c1a8b67c0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280002946fe403957a4071a12c151a507000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000080000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000084000000000000000000000000000000000002800027a69d402ca3ec05948d40014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000031455c1190acc231077c151a507000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000246e394037d41406e9a0c151a50700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000233c5bc0436bdc086d79400075030000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000280001b4170c099c0e413381c40000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000164000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000145000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001b1e44c02d911c05b191c00b65030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000280000c436a40abdfa4157bf2c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000028000118563c0863a6410c6bac00b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000092ed7c099b90413371ec000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000012b49c09a0a44134148c0000d010000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800013b0d44033b11406763240014d0300000000000000000000000000000002800012f5d2403cdd5c079bad40002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014700000000000000000000000000000000000280000a4bde4077a7fc0ef591400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000003100000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000108601402c08bc058085c00b65030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000c9ae6c0474fd408e9f8c0002501000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000427c5c06b537c0d6a6d400075030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015400000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000280000e4144c00f75dc01eebbc0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280000d874ac0180a040301d2400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800007424dc04a9bd409537a40000d0100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000010d1fc05764240aebf2c00b650300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000042233404acdf40959aec0014d03000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800009f909c02081fc0410d1400b65030000000000000000000000000000000280000a76b14013bae402767bc011990500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000013d8d4044246c08849d40014d0300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae0000000000000000000000000000000000020000000000000000000000000029000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000596c7c02e9d7c05d3b1400025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800007af25c014cd840299b0c0000d0100000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800006c0f440156e3402ae58400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000070bb7c001399c002731400075030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000055000000000000000000000000000000000002800005c4d24013aacc027549c001b3050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800002c0b8c026bc7c04d78dc00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000035034c01a9ba4035371c0013105000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000345354015624402ac45c0013105000000000000000000000000000000028000016ad3c01d5e6c03ab96400479050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000037ebc40103cc4020788c0014d030000000000000000000000000000000280000242a3c018506c030a0bc00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000097000000000000000000000000000000000002800001dcb44015ec6c02bd37c00715070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800002ee47400b91a40172c6400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000003200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000016000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000016f0a4010daa4021b52c000250100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000012450c0105204020a4240002501000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000021930c003b5140076a2c0000d0100000000000000000000000000000002800001e77c4006545c00ca8b40000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000013d76c00a7c84014f9040000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000014defc0042e0c00852fc00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000010cf8c0007384000e8040014d0300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000006fe1c003e564007caac000250100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000001ed5c0042d740085b0400025010000000000000000000000000000000280000026ec4003e664007c3ac00b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a0000000000000000000000000000000000028000001296c002bcdc005799c000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000004220c0014424002916400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000012000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000090000000000000000000000000000000000020000000000000000000000000006000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000012d84000f9a4001ea2c00b65030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000049a4000bc84001871401199050000000000000000000000000000000200000000000000000000000000100000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000080000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000041c400043ec00087bc000250100000000000000000000000000000002800000001ec0003b2c000767400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000116400021b400043840002501000000000000000000000000000000028000000011400018cc00031940000d01
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert860 : batch 860 1014 data860=true := by decide +kernel
def data1052 : ℕ := 0x2000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000af00000000000000000000000000000000000280001f927bc37b18a46f6316c000750300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000625272c23ecd9447d9b0c000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001a3000000000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000769854c0e9110c1d223140014d030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800069eb4ac1aa1904354309c002210500000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800059a126c2264c7c44c98fc0000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280006edc084103d934207b0fc002210500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002a0000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001f000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000593eb0c1e897cc3d12fb400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000269000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000351000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000be61ac3049c7460938ec0000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000ff000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800027765242b45804568b02c000750300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000028000608e13c0fa0a341f41d8400b6503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000014e0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000001d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000002b60000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000018000000000000000000000000000000000000200000000000000000000000000880000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800049740ec1b0e9f4361d88c005eb0500000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000024d00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000506d6041351f5c26a47d400b65030000000000000000000000000000000280001aa208c26da8ac4db5a7400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000078c74c281ea9c503cc1c00b650300000000000000000000000000000002000000000000000000000000000000170000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001d0000000000000000000000000000000280004f12e841053a6420a74ec0007503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000023200000000000000000000000000000000000200000000000000000000000000db0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015100000000000000000000000000000000000200000000000000000000000002470000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800042ebca414b5274296a50400025010000000000000000000000000000000200000000000000000000000000d1000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000028000367c70c19545ac32a947400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000029c000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000488dd14065a1440cb411c002210500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001410000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001d9000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000d0f1ac1f2a7c43e54f840000d010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800020d7e0c1b8244437156a4151a50700000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000018b000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001148d541d365043a6d32400b6503000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280003c4b9ec0c85574190a1cc00b65030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000020100000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000280003c3257409ab3d413575b40119905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000024b000000000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000022c0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800022e75841550f642aa1ecc0000d01000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000017800000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002800021761f414799fc28f33dc0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800028da10c11281dc224fa9c00b6503000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001710000000000000000000000000000000000028000149989c1631e042c632ec00b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800034ae304014930c0291cfc00b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000025b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000096000000000000000000000000000000000002000000000000000000000000020d0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800016a0bec1391a442723da400b650300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000054e85c15117242a22e2c00025010000000000000000000000000000000280002b913f4080332410022c40546d070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000244302c0d031cc1a06cb400b6503000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008000000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008400000000000000000000000000000000000280002ac4fec055235c0aa469c0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000280002571c8409e852c13d18640119905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000200000000000000000000000001ae00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000165b2bc0f7908c1ef211c0000d0100000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000236f88c089f214113e42c0000d010000000000000000000000000000000200000000000000000000000000a000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000004b00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002800016a106c0dddb0c1bbbf3400b650300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000001300000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000002020000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000570000000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000017000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000001aa000000000000000000000000000000000002000000000000000000000000018c00000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000001640000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000001450000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800013d5fd40a8b2a4151573c011990500000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000001100000000000000000000000000000002800006daebc0cfb8ec19f71bc0002501000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000008f000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002800007954a40c3c10c1877ea4004790500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000106000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000d500000000000000000000000000000000000200000000000000000000000000dc000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280001984d4401d184c03a277c00b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000b000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000008a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000c024b4093672c126ce540000d010000000000000000000000000000000200000000000000000000000000000013000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800010a292c073b0540e760d4001310500000000000000000000000000000002800016adf8401aabd403557c400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000147000000000000000000000000000000000002800015b43bc006476400c936c005eb0500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000e30000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000310000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800008de88c07c44840f8892400025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000a500000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000012c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000faa3ac03c0d4c07823b400b6503000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000f2d7a403a1dac0743b5c0000d010000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000015400000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000130000000000000000000000000000000280000c37a34049596c092a4cc011990500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000000903c06e51c40dca36c00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000125000000000000000000000000000000000002000000000000000000000000010c000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000dfdfac00940b40127df40047905000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000bc17dc0304fc4060966c00b650300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000280000109fec058a77c0b14efc0000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000b572c401ea4cc03d407c00b65030000000000000000000000000000000280000ba8b640134c040269cac005eb0500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000df0000000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000d00000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000074920c0374cdc06e9e5c005eb0500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000011000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ae00000000000000000000000000000000000200000000000000000000000000290000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002563ec0416ae4083e3e4151a50700000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000063f7ec02f35a405e6b64000250100000000000000000000000000000002000000000000000000000000006e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000eb000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000082bc74000f954001e98c00b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002800007c926c002b7040056e040000d010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000550000000000000000000000000000000000028000028445402f42dc05e824400479050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800000c267c02fc14c05f82bc00075030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000025000000000000000000000000000000000002000000000000000000000000001a000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000ca0000000000000000000000000000000000020000000000000000000000000000000d000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004ce73c013433402681c4005eb05000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800004e552c0016e4c002ce8c01199050000000000000000000000000000000280000164b5c020e154041c2a40000d01000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800003e753401187c40230fa40002501000000000000000000000000000000028000034bb6c0160dc402c24a400b65030000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000970000000000000000000000000000000000028000031413c011df94023bf44000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000035541c00b8b9c017175400025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000d0000000000000000000000000000000200000000000000000000000000320000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000001600000000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002d05c40086a44010d46c00025010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800002d03240017ffc003036c0047905000000000000000000000000000000020000000000000000000000000089000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000017331c00d99e401b32cc0014d030000000000000000000000000000000280000180bc400caaf401955e40000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000028000021e5bc00102ec00205bc00025010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000049000000000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002800000d583400999d401333cc0007503000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002700000000000000000000000000000000000200000000000000000000000000280000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000003c000000000000000000000000000000000002000000000000000000000000002e0000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002800000021340085814010a70c00b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000700000000000000000000000000000002000000000000000000000000004200000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000003b000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000046794005297c00a531c000750300000000000000000000000000000002000000000000000000000000000000070000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000d8cc004b3d400967cc00075030000000000000000000000000000000280000092244001d1dc00395ac0119905000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000002a00000000000000000000000000000000000280000065c940012f540025e8c000250100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000028000002eaac0021e0c0043c140000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000007000000000000000000000000000000020000000000000000000000000012000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000090000000000000000000000000000000000020000000000000000000000000006000000000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000014214001167400223cc00b650300000000000000000000000000000002000000000000000000000000000000050000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000001cf8c0004334000856c0014d0300000000000000000000000000000002000000000000000000000000001000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000800000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000028000000b3dc0000efc0001df40000d010000000000000000000000000000000280000004ddc000377c0006ef40000d0100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000280000004bcc00011d400023ac0000d010000000000000000000000000000000280000003cfc00002d400005c40002501
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cert1052 : batch 1052 1014 data1052=true := by decide +kernel
theorem bounded {m p : ℕ} (hm : m ∈ seeds) (h₀ : Hard m) (hp : Inert p)
    (hu : p≤1024) (hh : Hard (p^4*m)) : 1 < a (p^4*m) := by
  have hd : ∃ r, batch m 1014 r=true := by
    simp only [seeds,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · unfold Hard at h₀;omega
    · exact ⟨_,cert23⟩
    · exact ⟨_,cert28⟩
    · exact ⟨_,cert79⟩
    · exact ⟨_,cert119⟩
    · exact ⟨_,cert191⟩
    · exact ⟨_,cert223⟩
    · exact ⟨_,cert263⟩
    · exact ⟨_,cert463⟩
    · exact ⟨_,cert703⟩
    · exact ⟨_,cert860⟩
    · exact ⟨_,cert1052⟩
  obtain ⟨r,hr⟩ := hd
  obtain ⟨c,hc⟩ := batch_ok hr (Brun.qualify hp).2 (by omega)
  exact sound hm hp hh hc

theorem remaining
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → ∃ M, Sum.enough n M)
    (hseed : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, Inert p → 1024 < p →
      Hard (p^4*m) → 1 < a (p^4*m)) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply critical_iff.mpr
  rintro n ⟨hn,hh,h|⟨p,m,hp,hm,h₀,rfl⟩⟩
  · obtain ⟨M,hM⟩ := hfree n hn hh h
    exact Sum.two_viable hh hM
  by_cases hu : p ≤ 1024
  · exact bounded hm h₀ hp hu hh
  exact hseed m hm h₀ p hp (by omega) hh
end A282161.Pack
