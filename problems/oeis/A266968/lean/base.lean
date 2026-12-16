import Mathlib

/-!
# A266968: Number of ordered ways to write n as x^5+y^4+z^3+w*(w+1)/2, where x, y, z and w are nonnegative integers with z > 0 and w > 0.

Source: https://oeis.org/A266968
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A266968 (Zhi-Wei Sun, Mar 28 2016), part (i): a(n) > 0
for all n > 1, and a(n) = 1 only for n = 2, 6, 7, 14, 21, 22, 26, 41, 51, 184, 189, 206, 225, 229,
526, 708.

Conventions:
* The sequence has offset 0 (data 0, 0, 1, 2, 2, 2, 1, 1, 2, 2, 2, 3, ...). `a n` is the number of
  quadruples (x, y, z, w) of natural numbers with z > 0, w > 0 and n = x^5 + y^4 + z^3 +
  w*(w+1)/2, exactly as in the OEIS name.
* The division by 2 is natural-number division, which is exact because w*(w+1) is even.
* Only part (i) of the conjecture is formalized; parts (ii)-(v) concern other polynomials.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a266968

/-- The condition in the name of A266968 on a tuple, for a given n. -/
def P (n : ℕ) (x y z w : ℕ) : Prop :=
  0 < z ∧ 0 < w ∧ x ^ 5 + y ^ 4 + z ^ 3 + w * (w + 1) / 2 = n

/-- A266968: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

end OMA.S_oeis_a266968

namespace MixedWaring
open OMA.S_oeis_a266968

theorem rep_of_pos {n : ℕ} (h : 0 < a n) : ∃ x y z w, P n x y z w := by
  unfold a at h
  obtain ⟨⟨x, y, z, w⟩, he⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  exact ⟨x, y, z, w, he⟩

abbrev M : ℕ := 2^45
abbrev R : ℕ := 2^42

theorem scale {n x y z w : ℕ} (h : P n x y z w) :
    ∃ s c y' x' : ℕ, 0 < s ∧ 0 < c ∧
      s^2 + c^3 + (y'^4 + y'^4 + x'^5) = M * n + R := by
  obtain ⟨hz, _, rfl⟩ := h
  refine ⟨2^21 * (2*w + 1), 2^15*z, 2^11*y, 2^9*x, by positivity, by positivity, ?_⟩
  have hw := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one w)
  unfold M R
  linear_combination 2^44 * hw.symm

theorem eleventh_root {m : ℕ} (ho : Odd m) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 2*M ∧ u^11 ≡ m [MOD M] := by
  let e : ℕ := 3198579280803
  have hp : 0 < M := by decide
  have hr := Nat.mod_lt (m^e) hp
  refine ⟨m^e % M + M, by omega, by omega, ?_⟩
  have hbase : m^e % M + M ≡ m^e [MOD M] := by
    simp [Nat.ModEq]
  refine (hbase.pow 11).trans ?_
  have he : e * 11 = M.totient * 2 + 1 := by
    rw [show M = 2 ^ (44 + 1) by rfl, Nat.totient_prime_pow_succ Nat.prime_two]
    decide
  have ht := Nat.ModEq.pow_totient (ho.coprime_two_right.pow_right 45)
  rw [← pow_mul, he, pow_succ, pow_mul]
  simpa only [one_pow, one_mul] using (ht.pow 2).mul_right m

def A : ℕ := 3^44 - 2^44
def B : ℕ := (3^55 - 1) / 2
def D : ℕ := (3*A)^4 * (3*B)^5

theorem fourth_terms (t y : ℕ) (ht : 0 < t) :
    ∃ p b : ℕ, 0 < p ∧ 0 < b ∧
      y^4 + y^4 + (D*t^20)^11 = p^4 + p^4 + ((3*A)^4*b^5*t^20)^11 := by
  by_cases hy : y = 0
  · subst y
    have ha : 0 < A := by decide
    have hb : 0 < B := by decide
    refine ⟨(3*A)^11*B^14*t^55, B, by positivity, hb, ?_⟩
    have h : D^11 = ((3*A)^11*B^14)^4 + ((3*A)^11*B^14)^4 +
        ((3*A)^4*B^5)^11 := by decide
    simp only [zero_pow (by decide : 4 ≠ 0), add_zero, zero_add, mul_pow D, h]
    ring
  · exact ⟨y, 3*B, Nat.pos_of_ne_zero hy, by decide, rfl⟩

theorem fifth_term (t b x : ℕ) (ht : 0 < t) (hb : 0 < b) :
    ∃ q v : ℕ, 0 < q ∧ 0 < v ∧
      x^5 + ((3*A)^4*b^5*t^20)^11 = q^5 + v^11 := by
  have ha : 0 < A := by decide
  by_cases hx : x = 0
  · subst x
    refine ⟨A^9*b^11*t^44, (2*A)^4*b^5*t^20, by positivity, by positivity, ?_⟩
    have h : ((3*A)^4)^11 = (A^9)^5 + ((2*A)^4)^11 := by decide
    rw [mul_pow _ (t^20), mul_pow _ (b^5), h]
    ring
  · exact ⟨x, (3*A)^4*b^5*t^20, Nat.pos_of_ne_zero hx, by positivity, rfl⟩

def threshold : ℕ := (D*2^20)^11 + R + (2*M)^11 + 2*M

theorem split_large (N : ℕ) (hN : threshold ≤ N) :
    ∃ t u n : ℕ, 0 < t ∧ 0 < u ∧ 1 < n ∧
      M*n + R + (D*t^20)^11 + u^11 = N := by
  obtain ⟨t, ht, hle, hpar⟩ :
      ∃ t : ℕ, 0 < t ∧ t ≤ 2 ∧ N % 2 ≠ ((D*t^20)^11 + R) % 2 := by
    by_cases h : N % 2 = 0
    · exact ⟨1, by decide, by decide, by rw [h]; decide⟩
    · exact ⟨2, by decide, by decide, by rw [show ((D*2^20)^11 + R) % 2 = 0 by decide]; exact h⟩
  have ht' := Nat.pow_le_pow_left (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hle 20)) 11
  unfold threshold at hN
  let m := N - ((D*t^20)^11 + R)
  have hm : Odd m := by rw [Nat.odd_iff]; dsimp [m]; omega
  obtain ⟨u, hu, hub, hmod⟩ := eleventh_root hm
  have hub' := Nat.pow_le_pow_left hub 11
  have hlow : u^11 + 2*M ≤ m := by dsimp [m]; omega
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' (by omega : u^11 ≤ m)).mp hmod
  have hn' : 2 ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < M)
    rw [← hn, Nat.mul_comm M 2]
    exact Nat.le_sub_of_add_le' hlow
  refine ⟨t, u, n, ht, hu, hn', ?_⟩
  dsimp [m] at hn hlow
  omega

/-- The positive-base case (2,3,4,4,5,11,11) of Waring's problem for mixed powers. -/
def Waring234451111 : Prop :=
  ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    ∃ s c p r q u v : ℕ,
      0 < s ∧ 0 < c ∧ 0 < p ∧ 0 < r ∧ 0 < q ∧ 0 < u ∧ 0 < v ∧
      s^2 + c^3 + p^4 + r^4 + q^5 + u^11 + v^11 = N

theorem waring_of_positivity (h : ∀ n : ℕ, 1 < n → 0 < a n) : Waring234451111 := by
  refine ⟨threshold, ?_⟩
  intro N hN
  obtain ⟨t, u, n, ht, hu, hn, hsum⟩ := split_large N hN
  obtain ⟨x, y, z, w, hw⟩ := rep_of_pos (h n hn)
  obtain ⟨s, c, Y, X, hs, hc, hscale⟩ := scale hw
  obtain ⟨p, b, hp, hb, hpowers⟩ := fourth_terms t Y ht
  obtain ⟨q, v, hq, hv, hfill⟩ := fifth_term t b X ht hb
  refine ⟨s, c, p, p, q, u, v, hs, hc, hp, hp, hq, hu, hv, ?_⟩
  omega

theorem waring_of_a266968 (h : ∀ n : ℕ, (1 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({2, 6, 7, 14, 21, 22, 26, 41, 51, 184, 189, 206, 225, 229, 526, 708} : Finset ℕ))) :
    Waring234451111 :=
  waring_of_positivity fun n => (h n).1

end MixedWaring
#print axioms MixedWaring.waring_of_a266968
