import Mathlib

/-!
# A261302: `a(n+1) = |a(n) - gcd(a(n), 2n+1)|`, `a(1) = 1`

Source: https://oeis.org/A261302
Credit: @Lenqth

A261302 is defined (offset 1) by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 2n+1)|`. The absolute
value only matters when `a(n) = 0`, in which case `a(n+1) = 2n + 1`. The sequence begins
`1, 0, 5, 4, 3, 2, 1, 0, 17, 16, ...`.

Formalizes the conjecture in the comments of A261302: for all `n`, `a(n) = 0` implies that
`2n + 1 = a(n+1)` is prime (cf. A186254).

The function `a` below is indexed from `1` as in the OEIS entry; the value at index `0` is an
unused placeholder, and the statement only concerns `n ≥ 1`.
-/

namespace OMA.S_oeis_a261302

/-- A261302 with offset 1: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (2n + 1)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => Int.natAbs ((a (n + 1) : ℤ) - (Nat.gcd (a (n + 1)) (2 * (n + 1) + 1) : ℤ))

end OMA.S_oeis_a261302

open OMA.S_oeis_a261302

namespace Investigation
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a261302.R1.lean#L19-L24 (via LTS Wiki)
theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (2*n+1) : ℤ)) := by
  cases n with
  | zero => omega
  | succ n => rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a261302.R1.lean#L26-L29 (via LTS Wiki)
theorem step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    a (n+1) = a n - Nat.gcd (a n) (2*n+1) := by
  rw [recurrence n hn, ← Int.ofNat_sub (Nat.gcd_le_left _ ha)]
  simp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a261302.R1.lean#L31-L35 (via LTS Wiki)
theorem restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) :
    a (n+1) = 2*n+1 := by
  rw [recurrence n hn, ha]
  simp only [Nat.cast_zero, Nat.gcd_zero_left, Int.zero_sub, Int.natAbs_neg, Int.natAbs_natCast]

theorem gcd_odd (n : ℕ) : Odd (Nat.gcd (a n) (2*n+1)) :=
  Odd.of_dvd_nat ⟨n, by omega⟩ (Nat.gcd_dvd_right _ _)

theorem parity (n : ℕ) : a n % 2 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; rfl
    have hn : 1 ≤ n := by omega
    obtain ⟨k, hk⟩ := gcd_odd n
    by_cases ha : a n = 0
    · rw [restart n hn ha]
      omega
    · rw [step n hn (by omega)]
      have := Nat.gcd_le_left (2*n+1) (by omega : 0 < a n)
      omega

theorem zero_even (n : ℕ) (hz : a n = 0) : n % 2 = 0 := by
  have := parity n
  omega

theorem zero_candidate_mod_four (n : ℕ) (hz : a n = 0) :
    (2*n+1) % 4 = 1 := by
  have := zero_even n hz
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a261302.R1.lean#L37-L48 (via LTS Wiki)
theorem block_terminates (k n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ k) :
    ∃ t : ℕ, n ≤ t ∧ t ≤ n + k ∧ a t = 0 := by
  induction k generalizing n with
  | zero => exact ⟨n, by omega, by omega, by omega⟩
  | succ k ih =>
    by_cases hz : a n = 0
    · exact ⟨n, by omega, by omega, hz⟩
    · have hp : 0 < a n := by omega
      have hs := step n hn hp
      have hg := Nat.gcd_pos_of_pos_left (2*n+1) hp
      obtain ⟨t, ht, hbound, hzero⟩ := ih (n+1) (by omega) (by omega)
      exact ⟨t, by omega, by omega, hzero⟩

theorem zeros_unbounded (N : ℕ) : ∃ n, N < n ∧ a n = 0 := by
  obtain ⟨n, hn, _, hz⟩ := block_terminates (a (N+1)) (N+1) (by omega) le_rfl
  exact ⟨n, by omega, hz⟩

theorem remainder_bound (n : ℕ) (hn : 1 ≤ n) : a n ≤ 2*n-1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; decide
    have hn' : 1 ≤ n := by omega
    by_cases ha : a n = 0
    · rw [restart n hn' ha]; omega
    · rw [step n hn' (by omega)]
      have := ih hn'
      omega

theorem zero_predecessor (n : ℕ) (hn : 1 ≤ n) (hz : a (n+1) = 0) :
    0 < a n ∧ a n ∣ 2*n+1 := by
  have hp : 0 < a n := by
    by_contra h
    have := restart n hn (by omega)
    omega
  have hle := Nat.gcd_le_left (2*n+1) hp
  have hs := step n hn hp
  have he : a n = Nat.gcd (a n) (2*n+1) := by omega
  exact ⟨hp, he ▸ Nat.gcd_dvd_right (a n) (2*n+1)⟩

theorem local_invariant_counterexample :
    let n := 28
    let x := 6
    let g := Nat.gcd x (2*n+1)
    let y := x-g
    x % 2 = n % 2 ∧ x ≤ 2*n-1 ∧ 1 < g ∧ 0 < y ∧
    (2*x+2*n+1).minFac ≤ x ∧
    ¬ (2*y+2*(n+1)+1).Prime ∧ y < (2*y+2*(n+1)+1).minFac := by
  norm_num [Nat.minFac]

theorem gcd_candidate (x n : ℕ) :
    Nat.gcd x (2*x+2*n+1) = Nat.gcd x (2*n+1) := by
  rw [show 2*x+2*n+1 = (2*n+1)+2*x by omega, Nat.gcd_add_mul_right_right]


theorem prime_unit_step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n)
    (hp : (2*a n+2*n+1).Prime) :
    a (n+1) = a n-1 := by
  have hsmall : a n < 2*a n+2*n+1 := by omega
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hsmall)
  have hg : Nat.gcd (a n) (2*n+1) = 1 := by
    rw [← gcd_candidate]
    exact hcop.symm.gcd_eq_one
  rw [step n hn ha, hg]

theorem prime_stretch (n k : ℕ) (hn : 1 ≤ n)
    (hp : (2*a n+2*n+1).Prime) (hk : k ≤ a n) :
    a (n+k) = a n-k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := ih (by omega)
    have hpos : 0 < a (n+k) := by omega
    have hconst : 2*a (n+k)+2*(n+k)+1 = 2*a n+2*n+1 := by omega
    have hs := prime_unit_step (n+k) (by omega) hpos (hconst.symm ▸ hp)
    rw [show n+(k+1) = (n+k)+1 by omega, hs]
    omega

theorem prime_stretch_zero (n : ℕ) (hn : 1 ≤ n)
    (hp : (2*a n+2*n+1).Prime) :
    a (n+a n) = 0 ∧ (2*(n+a n)+1).Prime := by
  constructor
  · simpa using prime_stretch n (a n) hn hp le_rfl
  · convert hp using 1; congr 1; omega

theorem unit_stretch (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
    (hu : ∀ j < k, Nat.gcd (a n-j) (2*a n+2*n+1) = 1) :
    a (n+k) = a n-k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := ih (by omega) (fun j hj => hu j (by omega))
    have hpos : 0 < a (n+k) := by omega
    have hconst : 2*a (n+k)+2*(n+k)+1 = 2*a n+2*n+1 := by omega
    have hg : Nat.gcd (a (n+k)) (2*(n+k)+1) = 1 := by
      rw [← gcd_candidate, hconst, he]
      exact hu k (by omega)
    rw [show n+(k+1) = (n+k)+1 by omega, step (n+k) (by omega) hpos, hg]
    omega

theorem small_remainder_zero (n : ℕ) (hn : 1 ≤ n)
    (hm : a n < (2*a n+2*n+1).minFac) : a (n+a n) = 0 := by
  have he := unit_stretch n (a n) hn le_rfl (fun j hj =>
    (Nat.coprime_of_lt_minFac (by omega : a n-j ≠ 0) (by omega)).symm.gcd_eq_one)
  simpa using he

theorem main_iff_factor_bound :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ n : ℕ, 1 ≤ n → ¬ (2*a n+2*n+1).Prime →
      (2*a n+2*n+1).minFac ≤ a n) := by
  constructor
  · intro h n hn hc
    by_contra hf
    have hz := small_remainder_zero n hn (by omega)
    have hp := h (n+a n) (by omega) hz
    have he : 2*(n+a n)+1 = 2*a n+2*n+1 := by omega
    exact hc (he ▸ hp)
  · intro h n hn hz
    by_contra hc
    have hd : 2*a n+2*n+1 = 2*n+1 := by omega
    have hf := h n hn (hd.symm ▸ hc)
    have hp := Nat.minFac_pos (2*a n+2*n+1)
    omega

theorem unit_stretch_of_remainders (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
    (hm : ∀ q : ℕ, q.Prime → q ∣ 2*a n+2*n+1 → k ≤ a n % q) :
    ∀ j ≤ k, a (n+j) = a n-j := by
  intro j hj
  apply unit_stretch n j hn (by omega)
  intro i hi
  apply Nat.Coprime.gcd_eq_one
  apply Nat.coprime_of_dvd
  intro q hq hqa hqD
  have hkm := hm q hq hqD
  have hmq := Nat.mod_lt (a n) hq.pos
  have hiq : i < q := by omega
  have he : a n = (a n-i)+i := by omega
  have hr : a n % q = i := by
    conv_lhs => rw [he, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hqa,
      Nat.mod_eq_of_lt hiq, Nat.zero_add, Nat.mod_eq_of_lt hiq]
  omega

def Prefix (N : ℕ) : Prop := ∀ n, 1 ≤ n → n ≤ N → a n = 0 → (2*n+1).Prime

theorem prefix_step (n : ℕ) (h : Prefix n)
    (hs : a (n+1) = 0 → (2*(n+1)+1).Prime) : Prefix (n+1) := by
  intro m hm hmn hz
  by_cases he : m = n+1
  · subst m; exact hs hz
  · exact h m hm (by omega) hz

theorem advance_stretch (n x k : ℕ) (hn : 1 ≤ n) (ha : a n = x)
    (hprefix : Prefix n) (hk : k ≤ x)
    (hm : ∀ q : ℕ, q.Prime → q ∣ 2*x+2*n+1 → k ≤ x % q)
    (hp : x = k → (2*x+2*n+1).Prime) :
    a (n+k) = x-k ∧ Prefix (n+k) := by
  have hu : ∀ j ≤ k, a (n+j) = x-j := by
    simpa only [ha] using unit_stretch_of_remainders n k hn (by omega) (by simpa only [ha] using hm)
  refine ⟨hu k le_rfl, ?_⟩
  intro m hmpos hmle hz
  by_cases hmn : m ≤ n
  · exact hprefix m hmpos hmn hz
  · have he := hu (m-n) (by omega)
    have hind : n+(m-n) = m := by omega
    rw [hind, hz] at he
    have hxk : x = k := by omega
    have hmk : m = n+k := by omega
    have hpr := hp hxk
    convert hpr using 1; congr 1; omega

theorem advance_once (n x y : ℕ) (hn : 1 ≤ n) (ha : a n = x)
    (hprefix : Prefix n)
    (hy : Int.natAbs ((x : ℤ)-(Nat.gcd x (2*n+1) : ℤ)) = y)
    (hp : y = 0 → (2*(n+1)+1).Prime) :
    a (n+1) = y ∧ Prefix (n+1) := by
  have he : a (n+1) = y := by rw [recurrence n hn, ha, hy]
  exact ⟨he, prefix_step n hprefix (fun hz => hp (he.symm.trans hz))⟩
end Investigation


namespace CertifiedPrefix
open Investigation
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem prime_17 : Nat.Prime 17 := by norm_num

theorem prime_19 : Nat.Prime 19 := by norm_num

theorem prime_23 : Nat.Prime 23 := by norm_num

theorem prime_29 : Nat.Prime 29 := by norm_num

theorem prime_31 : Nat.Prime 31 := by norm_num

theorem prime_37 : Nat.Prime 37 := by norm_num

theorem prime_41 : Nat.Prime 41 := by norm_num

theorem prime_43 : Nat.Prime 43 := by norm_num

theorem prime_47 : Nat.Prime 47 := by norm_num

theorem prime_53 : Nat.Prime 53 := by norm_num

theorem prime_59 : Nat.Prime 59 := by norm_num

theorem prime_61 : Nat.Prime 61 := by norm_num

theorem prime_67 : Nat.Prime 67 := by norm_num

theorem prime_71 : Nat.Prime 71 := by norm_num

theorem prime_73 : Nat.Prime 73 := by norm_num

theorem prime_79 : Nat.Prime 79 := by norm_num

theorem prime_83 : Nat.Prime 83 := by norm_num

theorem prime_89 : Nat.Prime 89 := by norm_num

theorem prime_97 : Nat.Prime 97 := by norm_num

theorem prime_101 : Nat.Prime 101 := by
  apply lucas_primality 101 (2 : ZMod 101)
  · change (2 : ZMod 101)^100 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 101-1 = 2^2 * 5^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 101)^50 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 101)^20 ≠ 1
      reduce_mod_char <;> decide

theorem prime_103 : Nat.Prime 103 := by
  apply lucas_primality 103 (5 : ZMod 103)
  · change (5 : ZMod 103)^102 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 103-1 = 2^1 * 3^1 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 103)^51 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 103)^34 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 103)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_107 : Nat.Prime 107 := by
  apply lucas_primality 107 (2 : ZMod 107)
  · change (2 : ZMod 107)^106 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 107-1 = 2^1 * 53^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 107)^53 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (2 : ZMod 107)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_109 : Nat.Prime 109 := by
  apply lucas_primality 109 (6 : ZMod 109)
  · change (6 : ZMod 109)^108 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 109-1 = 2^2 * 3^3 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 109)^54 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 109)^36 ≠ 1
      reduce_mod_char <;> decide

theorem prime_113 : Nat.Prime 113 := by
  apply lucas_primality 113 (3 : ZMod 113)
  · change (3 : ZMod 113)^112 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 113-1 = 2^4 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 113)^56 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 113)^16 ≠ 1
      reduce_mod_char <;> decide

theorem prime_127 : Nat.Prime 127 := by
  apply lucas_primality 127 (3 : ZMod 127)
  · change (3 : ZMod 127)^126 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 127-1 = 2^1 * 3^2 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 127)^63 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 127)^42 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 127)^18 ≠ 1
      reduce_mod_char <;> decide

theorem prime_131 : Nat.Prime 131 := by
  apply lucas_primality 131 (2 : ZMod 131)
  · change (2 : ZMod 131)^130 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 131-1 = 2^1 * 5^1 * 13^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 131)^65 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 131)^26 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 131)^10 ≠ 1
      reduce_mod_char <;> decide

theorem prime_137 : Nat.Prime 137 := by
  apply lucas_primality 137 (3 : ZMod 137)
  · change (3 : ZMod 137)^136 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 137-1 = 2^3 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 137)^68 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (3 : ZMod 137)^8 ≠ 1
      reduce_mod_char <;> decide

theorem prime_139 : Nat.Prime 139 := by
  apply lucas_primality 139 (2 : ZMod 139)
  · change (2 : ZMod 139)^138 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 139-1 = 2^1 * 3^1 * 23^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 139)^69 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 139)^46 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 139)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_149 : Nat.Prime 149 := by
  apply lucas_primality 149 (2 : ZMod 149)
  · change (2 : ZMod 149)^148 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 149-1 = 2^2 * 37^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 149)^74 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 149)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_151 : Nat.Prime 151 := by
  apply lucas_primality 151 (6 : ZMod 151)
  · change (6 : ZMod 151)^150 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 151-1 = 2^1 * 3^1 * 5^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 151)^75 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 151)^50 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 151)^30 ≠ 1
      reduce_mod_char <;> decide

theorem prime_157 : Nat.Prime 157 := by
  apply lucas_primality 157 (5 : ZMod 157)
  · change (5 : ZMod 157)^156 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 157-1 = 2^2 * 3^1 * 13^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 157)^78 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 157)^52 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 157)^12 ≠ 1
      reduce_mod_char <;> decide

theorem prime_163 : Nat.Prime 163 := by
  apply lucas_primality 163 (2 : ZMod 163)
  · change (2 : ZMod 163)^162 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 163-1 = 2^1 * 3^4 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 163)^81 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 163)^54 ≠ 1
      reduce_mod_char <;> decide

theorem prime_167 : Nat.Prime 167 := by
  apply lucas_primality 167 (5 : ZMod 167)
  · change (5 : ZMod 167)^166 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 167-1 = 2^1 * 83^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 167)^83 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (5 : ZMod 167)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_173 : Nat.Prime 173 := by
  apply lucas_primality 173 (2 : ZMod 173)
  · change (2 : ZMod 173)^172 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 173-1 = 2^2 * 43^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 173)^86 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (2 : ZMod 173)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_179 : Nat.Prime 179 := by
  apply lucas_primality 179 (2 : ZMod 179)
  · change (2 : ZMod 179)^178 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 179-1 = 2^1 * 89^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 179)^89 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (2 : ZMod 179)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_191 : Nat.Prime 191 := by
  apply lucas_primality 191 (19 : ZMod 191)
  · change (19 : ZMod 191)^190 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 191-1 = 2^1 * 5^1 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (19 : ZMod 191)^95 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (19 : ZMod 191)^38 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (19 : ZMod 191)^10 ≠ 1
      reduce_mod_char <;> decide

theorem prime_193 : Nat.Prime 193 := by
  apply lucas_primality 193 (5 : ZMod 193)
  · change (5 : ZMod 193)^192 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 193-1 = 2^6 * 3^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 193)^96 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 193)^64 ≠ 1
      reduce_mod_char <;> decide

theorem prime_197 : Nat.Prime 197 := by
  apply lucas_primality 197 (2 : ZMod 197)
  · change (2 : ZMod 197)^196 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 197-1 = 2^2 * 7^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 197)^98 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 197)^28 ≠ 1
      reduce_mod_char <;> decide

theorem prime_199 : Nat.Prime 199 := by
  apply lucas_primality 199 (3 : ZMod 199)
  · change (3 : ZMod 199)^198 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 199-1 = 2^1 * 3^2 * 11^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 199)^99 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 199)^66 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 199)^18 ≠ 1
      reduce_mod_char <;> decide

theorem prime_211 : Nat.Prime 211 := by
  apply lucas_primality 211 (2 : ZMod 211)
  · change (2 : ZMod 211)^210 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 211-1 = 2^1 * 3^1 * 5^1 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 211)^105 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 211)^70 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 211)^42 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 211)^30 ≠ 1
      reduce_mod_char <;> decide

theorem prime_223 : Nat.Prime 223 := by
  apply lucas_primality 223 (3 : ZMod 223)
  · change (3 : ZMod 223)^222 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 223-1 = 2^1 * 3^1 * 37^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 223)^111 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 223)^74 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (3 : ZMod 223)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_227 : Nat.Prime 227 := by
  apply lucas_primality 227 (2 : ZMod 227)
  · change (2 : ZMod 227)^226 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 227-1 = 2^1 * 113^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 227)^113 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113 hd
      subst q
      change (2 : ZMod 227)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_229 : Nat.Prime 229 := by
  apply lucas_primality 229 (6 : ZMod 229)
  · change (6 : ZMod 229)^228 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 229-1 = 2^2 * 3^1 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 229)^114 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 229)^76 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (6 : ZMod 229)^12 ≠ 1
      reduce_mod_char <;> decide

theorem prime_233 : Nat.Prime 233 := by
  apply lucas_primality 233 (3 : ZMod 233)
  · change (3 : ZMod 233)^232 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 233-1 = 2^3 * 29^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 233)^116 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (3 : ZMod 233)^8 ≠ 1
      reduce_mod_char <;> decide

theorem prime_239 : Nat.Prime 239 := by
  apply lucas_primality 239 (7 : ZMod 239)
  · change (7 : ZMod 239)^238 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 239-1 = 2^1 * 7^1 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 239)^119 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 239)^34 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (7 : ZMod 239)^14 ≠ 1
      reduce_mod_char <;> decide

theorem prime_241 : Nat.Prime 241 := by
  apply lucas_primality 241 (7 : ZMod 241)
  · change (7 : ZMod 241)^240 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 241-1 = 2^4 * 3^1 * 5^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 241)^120 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 241)^80 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 241)^48 ≠ 1
      reduce_mod_char <;> decide

theorem prime_251 : Nat.Prime 251 := by
  apply lucas_primality 251 (6 : ZMod 251)
  · change (6 : ZMod 251)^250 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 251-1 = 2^1 * 5^3 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 251)^125 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 251)^50 ≠ 1
      reduce_mod_char <;> decide

theorem prime_263 : Nat.Prime 263 := by
  apply lucas_primality 263 (5 : ZMod 263)
  · change (5 : ZMod 263)^262 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 263-1 = 2^1 * 131^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 263)^131 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131 hd
      subst q
      change (5 : ZMod 263)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_271 : Nat.Prime 271 := by
  apply lucas_primality 271 (6 : ZMod 271)
  · change (6 : ZMod 271)^270 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 271-1 = 2^1 * 3^3 * 5^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 271)^135 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 271)^90 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 271)^54 ≠ 1
      reduce_mod_char <;> decide

theorem prime_277 : Nat.Prime 277 := by
  apply lucas_primality 277 (5 : ZMod 277)
  · change (5 : ZMod 277)^276 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 277-1 = 2^2 * 3^1 * 23^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 277)^138 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 277)^92 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (5 : ZMod 277)^12 ≠ 1
      reduce_mod_char <;> decide

theorem prime_281 : Nat.Prime 281 := by
  apply lucas_primality 281 (3 : ZMod 281)
  · change (3 : ZMod 281)^280 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 281-1 = 2^3 * 5^1 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 281)^140 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 281)^56 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 281)^40 ≠ 1
      reduce_mod_char <;> decide

theorem prime_307 : Nat.Prime 307 := by
  apply lucas_primality 307 (5 : ZMod 307)
  · change (5 : ZMod 307)^306 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 307-1 = 2^1 * 3^2 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 307)^153 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 307)^102 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 307)^18 ≠ 1
      reduce_mod_char <;> decide

theorem prime_313 : Nat.Prime 313 := by
  apply lucas_primality 313 (10 : ZMod 313)
  · change (10 : ZMod 313)^312 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 313-1 = 2^3 * 3^1 * 13^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 313)^156 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 313)^104 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (10 : ZMod 313)^24 ≠ 1
      reduce_mod_char <;> decide

theorem prime_331 : Nat.Prime 331 := by
  apply lucas_primality 331 (3 : ZMod 331)
  · change (3 : ZMod 331)^330 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 331-1 = 2^1 * 3^1 * 5^1 * 11^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 331)^165 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 331)^110 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 331)^66 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 331)^30 ≠ 1
      reduce_mod_char <;> decide

theorem prime_337 : Nat.Prime 337 := by
  apply lucas_primality 337 (10 : ZMod 337)
  · change (10 : ZMod 337)^336 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 337-1 = 2^4 * 3^1 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 337)^168 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 337)^112 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (10 : ZMod 337)^48 ≠ 1
      reduce_mod_char <;> decide

theorem prime_359 : Nat.Prime 359 := by
  apply lucas_primality 359 (7 : ZMod 359)
  · change (7 : ZMod 359)^358 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 359-1 = 2^1 * 179^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 359)^179 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_179 hd
      subst q
      change (7 : ZMod 359)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_367 : Nat.Prime 367 := by
  apply lucas_primality 367 (6 : ZMod 367)
  · change (6 : ZMod 367)^366 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 367-1 = 2^1 * 3^1 * 61^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 367)^183 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 367)^122 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      change (6 : ZMod 367)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_373 : Nat.Prime 373 := by
  apply lucas_primality 373 (2 : ZMod 373)
  · change (2 : ZMod 373)^372 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 373-1 = 2^2 * 3^1 * 31^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 373)^186 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 373)^124 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (2 : ZMod 373)^12 ≠ 1
      reduce_mod_char <;> decide

theorem prime_379 : Nat.Prime 379 := by
  apply lucas_primality 379 (2 : ZMod 379)
  · change (2 : ZMod 379)^378 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 379-1 = 2^1 * 3^3 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 379)^189 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 379)^126 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 379)^54 ≠ 1
      reduce_mod_char <;> decide

theorem prime_383 : Nat.Prime 383 := by
  apply lucas_primality 383 (5 : ZMod 383)
  · change (5 : ZMod 383)^382 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 383-1 = 2^1 * 191^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 383)^191 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_191 hd
      subst q
      change (5 : ZMod 383)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_389 : Nat.Prime 389 := by
  apply lucas_primality 389 (2 : ZMod 389)
  · change (2 : ZMod 389)^388 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 389-1 = 2^2 * 97^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 389)^194 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
      subst q
      change (2 : ZMod 389)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_397 : Nat.Prime 397 := by
  apply lucas_primality 397 (5 : ZMod 397)
  · change (5 : ZMod 397)^396 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 397-1 = 2^2 * 3^2 * 11^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 397)^198 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 397)^132 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (5 : ZMod 397)^36 ≠ 1
      reduce_mod_char <;> decide

theorem prime_401 : Nat.Prime 401 := by
  apply lucas_primality 401 (3 : ZMod 401)
  · change (3 : ZMod 401)^400 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 401-1 = 2^4 * 5^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 401)^200 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 401)^80 ≠ 1
      reduce_mod_char <;> decide

theorem prime_421 : Nat.Prime 421 := by
  apply lucas_primality 421 (2 : ZMod 421)
  · change (2 : ZMod 421)^420 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 421-1 = 2^2 * 3^1 * 5^1 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 421)^210 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 421)^140 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 421)^84 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 421)^60 ≠ 1
      reduce_mod_char <;> decide

theorem prime_431 : Nat.Prime 431 := by
  apply lucas_primality 431 (7 : ZMod 431)
  · change (7 : ZMod 431)^430 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 431-1 = 2^1 * 5^1 * 43^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 431)^215 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 431)^86 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (7 : ZMod 431)^10 ≠ 1
      reduce_mod_char <;> decide

theorem prime_439 : Nat.Prime 439 := by
  apply lucas_primality 439 (15 : ZMod 439)
  · change (15 : ZMod 439)^438 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 439-1 = 2^1 * 3^1 * 73^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (15 : ZMod 439)^219 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (15 : ZMod 439)^146 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      change (15 : ZMod 439)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_443 : Nat.Prime 443 := by
  apply lucas_primality 443 (2 : ZMod 443)
  · change (2 : ZMod 443)^442 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 443-1 = 2^1 * 13^1 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 443)^221 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 443)^34 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 443)^26 ≠ 1
      reduce_mod_char <;> decide

theorem prime_449 : Nat.Prime 449 := by
  apply lucas_primality 449 (3 : ZMod 449)
  · change (3 : ZMod 449)^448 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 449-1 = 2^6 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 449)^224 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 449)^64 ≠ 1
      reduce_mod_char <;> decide

theorem prime_487 : Nat.Prime 487 := by
  apply lucas_primality 487 (3 : ZMod 487)
  · change (3 : ZMod 487)^486 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 487-1 = 2^1 * 3^5 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 487)^243 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 487)^162 ≠ 1
      reduce_mod_char <;> decide

theorem prime_491 : Nat.Prime 491 := by
  apply lucas_primality 491 (2 : ZMod 491)
  · change (2 : ZMod 491)^490 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 491-1 = 2^1 * 5^1 * 7^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 491)^245 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 491)^98 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 491)^70 ≠ 1
      reduce_mod_char <;> decide

theorem prime_499 : Nat.Prime 499 := by
  apply lucas_primality 499 (7 : ZMod 499)
  · change (7 : ZMod 499)^498 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 499-1 = 2^1 * 3^1 * 83^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 499)^249 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 499)^166 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (7 : ZMod 499)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_503 : Nat.Prime 503 := by
  apply lucas_primality 503 (5 : ZMod 503)
  · change (5 : ZMod 503)^502 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 503-1 = 2^1 * 251^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 503)^251 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_251 hd
      subst q
      change (5 : ZMod 503)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_521 : Nat.Prime 521 := by
  apply lucas_primality 521 (3 : ZMod 521)
  · change (3 : ZMod 521)^520 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 521-1 = 2^3 * 5^1 * 13^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 521)^260 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 521)^104 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (3 : ZMod 521)^40 ≠ 1
      reduce_mod_char <;> decide

theorem prime_523 : Nat.Prime 523 := by
  apply lucas_primality 523 (2 : ZMod 523)
  · change (2 : ZMod 523)^522 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 523-1 = 2^1 * 3^2 * 29^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 523)^261 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 523)^174 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 523)^18 ≠ 1
      reduce_mod_char <;> decide

theorem prime_557 : Nat.Prime 557 := by
  apply lucas_primality 557 (2 : ZMod 557)
  · change (2 : ZMod 557)^556 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 557-1 = 2^2 * 139^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 557)^278 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_139 hd
      subst q
      change (2 : ZMod 557)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_563 : Nat.Prime 563 := by
  apply lucas_primality 563 (2 : ZMod 563)
  · change (2 : ZMod 563)^562 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 563-1 = 2^1 * 281^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 563)^281 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_281 hd
      subst q
      change (2 : ZMod 563)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_569 : Nat.Prime 569 := by
  apply lucas_primality 569 (3 : ZMod 569)
  · change (3 : ZMod 569)^568 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 569-1 = 2^3 * 71^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 569)^284 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      change (3 : ZMod 569)^8 ≠ 1
      reduce_mod_char <;> decide

theorem prime_571 : Nat.Prime 571 := by
  apply lucas_primality 571 (3 : ZMod 571)
  · change (3 : ZMod 571)^570 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 571-1 = 2^1 * 3^1 * 5^1 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 571)^285 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 571)^190 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 571)^114 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 571)^30 ≠ 1
      reduce_mod_char <;> decide

theorem prime_577 : Nat.Prime 577 := by
  apply lucas_primality 577 (5 : ZMod 577)
  · change (5 : ZMod 577)^576 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 577-1 = 2^6 * 3^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 577)^288 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 577)^192 ≠ 1
      reduce_mod_char <;> decide

theorem prime_659 : Nat.Prime 659 := by
  apply lucas_primality 659 (2 : ZMod 659)
  · change (2 : ZMod 659)^658 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 659-1 = 2^1 * 7^1 * 47^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 659)^329 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 659)^94 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (2 : ZMod 659)^14 ≠ 1
      reduce_mod_char <;> decide

theorem prime_683 : Nat.Prime 683 := by
  apply lucas_primality 683 (5 : ZMod 683)
  · change (5 : ZMod 683)^682 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 683-1 = 2^1 * 11^1 * 31^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 683)^341 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (5 : ZMod 683)^62 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (5 : ZMod 683)^22 ≠ 1
      reduce_mod_char <;> decide

theorem prime_701 : Nat.Prime 701 := by
  apply lucas_primality 701 (2 : ZMod 701)
  · change (2 : ZMod 701)^700 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 701-1 = 2^2 * 5^2 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 701)^350 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 701)^140 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 701)^100 ≠ 1
      reduce_mod_char <;> decide

theorem prime_709 : Nat.Prime 709 := by
  apply lucas_primality 709 (2 : ZMod 709)
  · change (2 : ZMod 709)^708 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 709-1 = 2^2 * 3^1 * 59^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 709)^354 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 709)^236 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (2 : ZMod 709)^12 ≠ 1
      reduce_mod_char <;> decide

theorem prime_743 : Nat.Prime 743 := by
  apply lucas_primality 743 (5 : ZMod 743)
  · change (5 : ZMod 743)^742 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 743-1 = 2^1 * 7^1 * 53^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 743)^371 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 743)^106 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (5 : ZMod 743)^14 ≠ 1
      reduce_mod_char <;> decide

theorem prime_761 : Nat.Prime 761 := by
  apply lucas_primality 761 (6 : ZMod 761)
  · change (6 : ZMod 761)^760 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 761-1 = 2^3 * 5^1 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 761)^380 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 761)^152 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (6 : ZMod 761)^40 ≠ 1
      reduce_mod_char <;> decide

theorem prime_811 : Nat.Prime 811 := by
  apply lucas_primality 811 (3 : ZMod 811)
  · change (3 : ZMod 811)^810 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 811-1 = 2^1 * 3^4 * 5^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 811)^405 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 811)^270 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 811)^162 ≠ 1
      reduce_mod_char <;> decide

theorem prime_821 : Nat.Prime 821 := by
  apply lucas_primality 821 (2 : ZMod 821)
  · change (2 : ZMod 821)^820 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 821-1 = 2^2 * 5^1 * 41^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 821)^410 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 821)^164 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (2 : ZMod 821)^20 ≠ 1
      reduce_mod_char <;> decide

theorem prime_829 : Nat.Prime 829 := by
  apply lucas_primality 829 (2 : ZMod 829)
  · change (2 : ZMod 829)^828 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 829-1 = 2^2 * 3^2 * 23^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 829)^414 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 829)^276 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 829)^36 ≠ 1
      reduce_mod_char <;> decide

theorem prime_863 : Nat.Prime 863 := by
  apply lucas_primality 863 (5 : ZMod 863)
  · change (5 : ZMod 863)^862 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 863-1 = 2^1 * 431^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 863)^431 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_431 hd
      subst q
      change (5 : ZMod 863)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_887 : Nat.Prime 887 := by
  apply lucas_primality 887 (5 : ZMod 887)
  · change (5 : ZMod 887)^886 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 887-1 = 2^1 * 443^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 887)^443 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_443 hd
      subst q
      change (5 : ZMod 887)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_907 : Nat.Prime 907 := by
  apply lucas_primality 907 (2 : ZMod 907)
  · change (2 : ZMod 907)^906 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 907-1 = 2^1 * 3^1 * 151^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 907)^453 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 907)^302 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_151 hd
      subst q
      change (2 : ZMod 907)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_947 : Nat.Prime 947 := by
  apply lucas_primality 947 (2 : ZMod 947)
  · change (2 : ZMod 947)^946 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 947-1 = 2^1 * 11^1 * 43^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 947)^473 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 947)^86 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (2 : ZMod 947)^22 ≠ 1
      reduce_mod_char <;> decide

theorem prime_953 : Nat.Prime 953 := by
  apply lucas_primality 953 (3 : ZMod 953)
  · change (3 : ZMod 953)^952 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 953-1 = 2^3 * 7^1 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 953)^476 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 953)^136 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (3 : ZMod 953)^56 ≠ 1
      reduce_mod_char <;> decide

theorem prime_983 : Nat.Prime 983 := by
  apply lucas_primality 983 (5 : ZMod 983)
  · change (5 : ZMod 983)^982 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 983-1 = 2^1 * 491^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 983)^491 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_491 hd
      subst q
      change (5 : ZMod 983)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_991 : Nat.Prime 991 := by
  apply lucas_primality 991 (6 : ZMod 991)
  · change (6 : ZMod 991)^990 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 991-1 = 2^1 * 3^2 * 5^1 * 11^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 991)^495 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 991)^330 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 991)^198 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (6 : ZMod 991)^90 ≠ 1
      reduce_mod_char <;> decide

theorem prime_997 : Nat.Prime 997 := by
  apply lucas_primality 997 (7 : ZMod 997)
  · change (7 : ZMod 997)^996 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 997-1 = 2^2 * 3^1 * 83^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 997)^498 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 997)^332 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (7 : ZMod 997)^12 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1009 : Nat.Prime 1009 := by
  apply lucas_primality 1009 (11 : ZMod 1009)
  · change (11 : ZMod 1009)^1008 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1009-1 = 2^4 * 3^2 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 1009)^504 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 1009)^336 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (11 : ZMod 1009)^144 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1013 : Nat.Prime 1013 := by
  apply lucas_primality 1013 (3 : ZMod 1013)
  · change (3 : ZMod 1013)^1012 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1013-1 = 2^2 * 11^1 * 23^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1013)^506 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 1013)^92 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (3 : ZMod 1013)^44 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1031 : Nat.Prime 1031 := by
  apply lucas_primality 1031 (14 : ZMod 1031)
  · change (14 : ZMod 1031)^1030 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1031-1 = 2^1 * 5^1 * 103^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (14 : ZMod 1031)^515 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (14 : ZMod 1031)^206 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_103 hd
      subst q
      change (14 : ZMod 1031)^10 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1033 : Nat.Prime 1033 := by
  apply lucas_primality 1033 (5 : ZMod 1033)
  · change (5 : ZMod 1033)^1032 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1033-1 = 2^3 * 3^1 * 43^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1033)^516 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 1033)^344 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (5 : ZMod 1033)^24 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1039 : Nat.Prime 1039 := by
  apply lucas_primality 1039 (3 : ZMod 1039)
  · change (3 : ZMod 1039)^1038 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1039-1 = 2^1 * 3^1 * 173^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1039)^519 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1039)^346 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_173 hd
      subst q
      change (3 : ZMod 1039)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1061 : Nat.Prime 1061 := by
  apply lucas_primality 1061 (2 : ZMod 1061)
  · change (2 : ZMod 1061)^1060 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1061-1 = 2^2 * 5^1 * 53^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1061)^530 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 1061)^212 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (2 : ZMod 1061)^20 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1063 : Nat.Prime 1063 := by
  apply lucas_primality 1063 (3 : ZMod 1063)
  · change (3 : ZMod 1063)^1062 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1063-1 = 2^1 * 3^2 * 59^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1063)^531 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1063)^354 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (3 : ZMod 1063)^18 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1103 : Nat.Prime 1103 := by
  apply lucas_primality 1103 (5 : ZMod 1103)
  · change (5 : ZMod 1103)^1102 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1103-1 = 2^1 * 19^1 * 29^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1103)^551 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (5 : ZMod 1103)^58 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (5 : ZMod 1103)^38 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1109 : Nat.Prime 1109 := by
  apply lucas_primality 1109 (2 : ZMod 1109)
  · change (2 : ZMod 1109)^1108 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1109-1 = 2^2 * 277^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1109)^554 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_277 hd
      subst q
      change (2 : ZMod 1109)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1123 : Nat.Prime 1123 := by
  apply lucas_primality 1123 (2 : ZMod 1123)
  · change (2 : ZMod 1123)^1122 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1123-1 = 2^1 * 3^1 * 11^1 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1123)^561 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 1123)^374 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 1123)^102 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 1123)^66 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1223 : Nat.Prime 1223 := by
  apply lucas_primality 1223 (5 : ZMod 1223)
  · change (5 : ZMod 1223)^1222 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1223-1 = 2^1 * 13^1 * 47^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1223)^611 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 1223)^94 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (5 : ZMod 1223)^26 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1249 : Nat.Prime 1249 := by
  apply lucas_primality 1249 (7 : ZMod 1249)
  · change (7 : ZMod 1249)^1248 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1249-1 = 2^5 * 3^1 * 13^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 1249)^624 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 1249)^416 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (7 : ZMod 1249)^96 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1289 : Nat.Prime 1289 := by
  apply lucas_primality 1289 (6 : ZMod 1289)
  · change (6 : ZMod 1289)^1288 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1289-1 = 2^3 * 7^1 * 23^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 1289)^644 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 1289)^184 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (6 : ZMod 1289)^56 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1301 : Nat.Prime 1301 := by
  apply lucas_primality 1301 (2 : ZMod 1301)
  · change (2 : ZMod 1301)^1300 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1301-1 = 2^2 * 5^2 * 13^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1301)^650 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 1301)^260 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 1301)^100 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1319 : Nat.Prime 1319 := by
  apply lucas_primality 1319 (13 : ZMod 1319)
  · change (13 : ZMod 1319)^1318 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1319-1 = 2^1 * 659^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 1319)^659 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_659 hd
      subst q
      change (13 : ZMod 1319)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1367 : Nat.Prime 1367 := by
  apply lucas_primality 1367 (5 : ZMod 1367)
  · change (5 : ZMod 1367)^1366 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1367-1 = 2^1 * 683^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1367)^683 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_683 hd
      subst q
      change (5 : ZMod 1367)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1409 : Nat.Prime 1409 := by
  apply lucas_primality 1409 (3 : ZMod 1409)
  · change (3 : ZMod 1409)^1408 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1409-1 = 2^7 * 11^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1409)^704 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 1409)^128 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1487 : Nat.Prime 1487 := by
  apply lucas_primality 1487 (5 : ZMod 1487)
  · change (5 : ZMod 1487)^1486 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1487-1 = 2^1 * 743^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1487)^743 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_743 hd
      subst q
      change (5 : ZMod 1487)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1489 : Nat.Prime 1489 := by
  apply lucas_primality 1489 (14 : ZMod 1489)
  · change (14 : ZMod 1489)^1488 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1489-1 = 2^4 * 3^1 * 31^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (14 : ZMod 1489)^744 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (14 : ZMod 1489)^496 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (14 : ZMod 1489)^48 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1523 : Nat.Prime 1523 := by
  apply lucas_primality 1523 (2 : ZMod 1523)
  · change (2 : ZMod 1523)^1522 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1523-1 = 2^1 * 761^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1523)^761 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_761 hd
      subst q
      change (2 : ZMod 1523)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1579 : Nat.Prime 1579 := by
  apply lucas_primality 1579 (3 : ZMod 1579)
  · change (3 : ZMod 1579)^1578 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1579-1 = 2^1 * 3^1 * 263^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1579)^789 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1579)^526 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_263 hd
      subst q
      change (3 : ZMod 1579)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1583 : Nat.Prime 1583 := by
  apply lucas_primality 1583 (5 : ZMod 1583)
  · change (5 : ZMod 1583)^1582 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1583-1 = 2^1 * 7^1 * 113^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1583)^791 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 1583)^226 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113 hd
      subst q
      change (5 : ZMod 1583)^14 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1597 : Nat.Prime 1597 := by
  apply lucas_primality 1597 (11 : ZMod 1597)
  · change (11 : ZMod 1597)^1596 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1597-1 = 2^2 * 3^1 * 7^1 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 1597)^798 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 1597)^532 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (11 : ZMod 1597)^228 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (11 : ZMod 1597)^84 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1601 : Nat.Prime 1601 := by
  apply lucas_primality 1601 (3 : ZMod 1601)
  · change (3 : ZMod 1601)^1600 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1601-1 = 2^6 * 5^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1601)^800 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 1601)^320 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1607 : Nat.Prime 1607 := by
  apply lucas_primality 1607 (5 : ZMod 1607)
  · change (5 : ZMod 1607)^1606 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1607-1 = 2^1 * 11^1 * 73^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1607)^803 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (5 : ZMod 1607)^146 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      change (5 : ZMod 1607)^22 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1609 : Nat.Prime 1609 := by
  apply lucas_primality 1609 (7 : ZMod 1609)
  · change (7 : ZMod 1609)^1608 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1609-1 = 2^3 * 3^1 * 67^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 1609)^804 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 1609)^536 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (7 : ZMod 1609)^24 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1627 : Nat.Prime 1627 := by
  apply lucas_primality 1627 (3 : ZMod 1627)
  · change (3 : ZMod 1627)^1626 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1627-1 = 2^1 * 3^1 * 271^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1627)^813 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1627)^542 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_271 hd
      subst q
      change (3 : ZMod 1627)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1663 : Nat.Prime 1663 := by
  apply lucas_primality 1663 (3 : ZMod 1663)
  · change (3 : ZMod 1663)^1662 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1663-1 = 2^1 * 3^1 * 277^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1663)^831 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1663)^554 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_277 hd
      subst q
      change (3 : ZMod 1663)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1721 : Nat.Prime 1721 := by
  apply lucas_primality 1721 (3 : ZMod 1721)
  · change (3 : ZMod 1721)^1720 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1721-1 = 2^3 * 5^1 * 43^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1721)^860 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 1721)^344 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (3 : ZMod 1721)^40 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1723 : Nat.Prime 1723 := by
  apply lucas_primality 1723 (3 : ZMod 1723)
  · change (3 : ZMod 1723)^1722 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1723-1 = 2^1 * 3^1 * 7^1 * 41^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1723)^861 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1723)^574 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 1723)^246 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (3 : ZMod 1723)^42 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1913 : Nat.Prime 1913 := by
  apply lucas_primality 1913 (3 : ZMod 1913)
  · change (3 : ZMod 1913)^1912 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1913-1 = 2^3 * 239^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1913)^956 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_239 hd
      subst q
      change (3 : ZMod 1913)^8 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1993 : Nat.Prime 1993 := by
  apply lucas_primality 1993 (5 : ZMod 1993)
  · change (5 : ZMod 1993)^1992 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1993-1 = 2^3 * 3^1 * 83^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1993)^996 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 1993)^664 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (5 : ZMod 1993)^24 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1999 : Nat.Prime 1999 := by
  apply lucas_primality 1999 (3 : ZMod 1999)
  · change (3 : ZMod 1999)^1998 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1999-1 = 2^1 * 3^3 * 37^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1999)^999 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1999)^666 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (3 : ZMod 1999)^54 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2017 : Nat.Prime 2017 := by
  apply lucas_primality 2017 (5 : ZMod 2017)
  · change (5 : ZMod 2017)^2016 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2017-1 = 2^5 * 3^2 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 2017)^1008 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 2017)^672 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 2017)^288 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2027 : Nat.Prime 2027 := by
  apply lucas_primality 2027 (2 : ZMod 2027)
  · change (2 : ZMod 2027)^2026 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2027-1 = 2^1 * 1013^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2027)^1013 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1013 hd
      subst q
      change (2 : ZMod 2027)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2129 : Nat.Prime 2129 := by
  apply lucas_primality 2129 (3 : ZMod 2129)
  · change (3 : ZMod 2129)^2128 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2129-1 = 2^4 * 7^1 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2129)^1064 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 2129)^304 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 2129)^112 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2131 : Nat.Prime 2131 := by
  apply lucas_primality 2131 (2 : ZMod 2131)
  · change (2 : ZMod 2131)^2130 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2131-1 = 2^1 * 3^1 * 5^1 * 71^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2131)^1065 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 2131)^710 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 2131)^426 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      change (2 : ZMod 2131)^30 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2161 : Nat.Prime 2161 := by
  apply lucas_primality 2161 (23 : ZMod 2161)
  · change (23 : ZMod 2161)^2160 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2161-1 = 2^4 * 3^3 * 5^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (23 : ZMod 2161)^1080 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (23 : ZMod 2161)^720 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (23 : ZMod 2161)^432 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2309 : Nat.Prime 2309 := by
  apply lucas_primality 2309 (2 : ZMod 2309)
  · change (2 : ZMod 2309)^2308 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2309-1 = 2^2 * 577^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2309)^1154 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_577 hd
      subst q
      change (2 : ZMod 2309)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2333 : Nat.Prime 2333 := by
  apply lucas_primality 2333 (2 : ZMod 2333)
  · change (2 : ZMod 2333)^2332 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2333-1 = 2^2 * 11^1 * 53^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2333)^1166 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 2333)^212 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (2 : ZMod 2333)^44 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2339 : Nat.Prime 2339 := by
  apply lucas_primality 2339 (2 : ZMod 2339)
  · change (2 : ZMod 2339)^2338 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2339-1 = 2^1 * 7^1 * 167^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2339)^1169 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 2339)^334 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_167 hd
      subst q
      change (2 : ZMod 2339)^14 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2341 : Nat.Prime 2341 := by
  apply lucas_primality 2341 (7 : ZMod 2341)
  · change (7 : ZMod 2341)^2340 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2341-1 = 2^2 * 3^2 * 5^1 * 13^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 2341)^1170 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 2341)^780 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 2341)^468 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (7 : ZMod 2341)^180 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2609 : Nat.Prime 2609 := by
  apply lucas_primality 2609 (3 : ZMod 2609)
  · change (3 : ZMod 2609)^2608 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2609-1 = 2^4 * 163^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2609)^1304 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_163 hd
      subst q
      change (3 : ZMod 2609)^16 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2741 : Nat.Prime 2741 := by
  apply lucas_primality 2741 (2 : ZMod 2741)
  · change (2 : ZMod 2741)^2740 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2741-1 = 2^2 * 5^1 * 137^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2741)^1370 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 2741)^548 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_137 hd
      subst q
      change (2 : ZMod 2741)^20 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2789 : Nat.Prime 2789 := by
  apply lucas_primality 2789 (2 : ZMod 2789)
  · change (2 : ZMod 2789)^2788 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2789-1 = 2^2 * 17^1 * 41^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2789)^1394 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 2789)^164 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (2 : ZMod 2789)^68 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2791 : Nat.Prime 2791 := by
  apply lucas_primality 2791 (6 : ZMod 2791)
  · change (6 : ZMod 2791)^2790 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2791-1 = 2^1 * 3^2 * 5^1 * 31^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 2791)^1395 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 2791)^930 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 2791)^558 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (6 : ZMod 2791)^90 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2819 : Nat.Prime 2819 := by
  apply lucas_primality 2819 (2 : ZMod 2819)
  · change (2 : ZMod 2819)^2818 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2819-1 = 2^1 * 1409^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2819)^1409 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1409 hd
      subst q
      change (2 : ZMod 2819)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3109 : Nat.Prime 3109 := by
  apply lucas_primality 3109 (6 : ZMod 3109)
  · change (6 : ZMod 3109)^3108 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3109-1 = 2^2 * 3^1 * 7^1 * 37^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 3109)^1554 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 3109)^1036 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 3109)^444 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (6 : ZMod 3109)^84 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3167 : Nat.Prime 3167 := by
  apply lucas_primality 3167 (5 : ZMod 3167)
  · change (5 : ZMod 3167)^3166 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3167-1 = 2^1 * 1583^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 3167)^1583 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1583 hd
      subst q
      change (5 : ZMod 3167)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3299 : Nat.Prime 3299 := by
  apply lucas_primality 3299 (2 : ZMod 3299)
  · change (2 : ZMod 3299)^3298 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3299-1 = 2^1 * 17^1 * 97^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 3299)^1649 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 3299)^194 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
      subst q
      change (2 : ZMod 3299)^34 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3389 : Nat.Prime 3389 := by
  apply lucas_primality 3389 (3 : ZMod 3389)
  · change (3 : ZMod 3389)^3388 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3389-1 = 2^2 * 7^1 * 11^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 3389)^1694 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 3389)^484 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 3389)^308 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3697 : Nat.Prime 3697 := by
  apply lucas_primality 3697 (5 : ZMod 3697)
  · change (5 : ZMod 3697)^3696 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3697-1 = 2^4 * 3^1 * 7^1 * 11^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 3697)^1848 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 3697)^1232 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 3697)^528 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (5 : ZMod 3697)^336 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3761 : Nat.Prime 3761 := by
  apply lucas_primality 3761 (3 : ZMod 3761)
  · change (3 : ZMod 3761)^3760 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3761-1 = 2^4 * 5^1 * 47^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 3761)^1880 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 3761)^752 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (3 : ZMod 3761)^80 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3943 : Nat.Prime 3943 := by
  apply lucas_primality 3943 (3 : ZMod 3943)
  · change (3 : ZMod 3943)^3942 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3943-1 = 2^1 * 3^3 * 73^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 3943)^1971 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 3943)^1314 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      change (3 : ZMod 3943)^54 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4153 : Nat.Prime 4153 := by
  apply lucas_primality 4153 (5 : ZMod 4153)
  · change (5 : ZMod 4153)^4152 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4153-1 = 2^3 * 3^1 * 173^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 4153)^2076 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 4153)^1384 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_173 hd
      subst q
      change (5 : ZMod 4153)^24 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4243 : Nat.Prime 4243 := by
  apply lucas_primality 4243 (2 : ZMod 4243)
  · change (2 : ZMod 4243)^4242 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4243-1 = 2^1 * 3^1 * 7^1 * 101^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 4243)^2121 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 4243)^1414 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 4243)^606 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hd
      subst q
      change (2 : ZMod 4243)^42 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4253 : Nat.Prime 4253 := by
  apply lucas_primality 4253 (2 : ZMod 4253)
  · change (2 : ZMod 4253)^4252 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4253-1 = 2^2 * 1063^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 4253)^2126 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1063 hd
      subst q
      change (2 : ZMod 4253)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4451 : Nat.Prime 4451 := by
  apply lucas_primality 4451 (2 : ZMod 4451)
  · change (2 : ZMod 4451)^4450 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4451-1 = 2^1 * 5^2 * 89^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 4451)^2225 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 4451)^890 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (2 : ZMod 4451)^50 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4493 : Nat.Prime 4493 := by
  apply lucas_primality 4493 (2 : ZMod 4493)
  · change (2 : ZMod 4493)^4492 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4493-1 = 2^2 * 1123^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 4493)^2246 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1123 hd
      subst q
      change (2 : ZMod 4493)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4549 : Nat.Prime 4549 := by
  apply lucas_primality 4549 (6 : ZMod 4549)
  · change (6 : ZMod 4549)^4548 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4549-1 = 2^2 * 3^1 * 379^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 4549)^2274 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 4549)^1516 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_379 hd
      subst q
      change (6 : ZMod 4549)^12 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4679 : Nat.Prime 4679 := by
  apply lucas_primality 4679 (11 : ZMod 4679)
  · change (11 : ZMod 4679)^4678 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4679-1 = 2^1 * 2339^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 4679)^2339 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2339 hd
      subst q
      change (11 : ZMod 4679)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4817 : Nat.Prime 4817 := by
  apply lucas_primality 4817 (3 : ZMod 4817)
  · change (3 : ZMod 4817)^4816 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4817-1 = 2^4 * 7^1 * 43^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 4817)^2408 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 4817)^688 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (3 : ZMod 4817)^112 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4957 : Nat.Prime 4957 := by
  apply lucas_primality 4957 (2 : ZMod 4957)
  · change (2 : ZMod 4957)^4956 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4957-1 = 2^2 * 3^1 * 7^1 * 59^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 4957)^2478 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 4957)^1652 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 4957)^708 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (2 : ZMod 4957)^84 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4973 : Nat.Prime 4973 := by
  apply lucas_primality 4973 (2 : ZMod 4973)
  · change (2 : ZMod 4973)^4972 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4973-1 = 2^2 * 11^1 * 113^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 4973)^2486 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 4973)^452 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113 hd
      subst q
      change (2 : ZMod 4973)^44 ≠ 1
      reduce_mod_char <;> decide

theorem prime_5323 : Nat.Prime 5323 := by
  apply lucas_primality 5323 (5 : ZMod 5323)
  · change (5 : ZMod 5323)^5322 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5323-1 = 2^1 * 3^1 * 887^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 5323)^2661 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 5323)^1774 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_887 hd
      subst q
      change (5 : ZMod 5323)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_5711 : Nat.Prime 5711 := by
  apply lucas_primality 5711 (19 : ZMod 5711)
  · change (19 : ZMod 5711)^5710 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5711-1 = 2^1 * 5^1 * 571^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (19 : ZMod 5711)^2855 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (19 : ZMod 5711)^1142 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_571 hd
      subst q
      change (19 : ZMod 5711)^10 ≠ 1
      reduce_mod_char <;> decide

theorem prime_5897 : Nat.Prime 5897 := by
  apply lucas_primality 5897 (3 : ZMod 5897)
  · change (3 : ZMod 5897)^5896 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5897-1 = 2^3 * 11^1 * 67^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 5897)^2948 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 5897)^536 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (3 : ZMod 5897)^88 ≠ 1
      reduce_mod_char <;> decide

theorem prime_5953 : Nat.Prime 5953 := by
  apply lucas_primality 5953 (7 : ZMod 5953)
  · change (7 : ZMod 5953)^5952 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5953-1 = 2^6 * 3^1 * 31^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 5953)^2976 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 5953)^1984 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (7 : ZMod 5953)^192 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6067 : Nat.Prime 6067 := by
  apply lucas_primality 6067 (2 : ZMod 6067)
  · change (2 : ZMod 6067)^6066 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6067-1 = 2^1 * 3^2 * 337^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6067)^3033 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 6067)^2022 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_337 hd
      subst q
      change (2 : ZMod 6067)^18 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6113 : Nat.Prime 6113 := by
  apply lucas_primality 6113 (3 : ZMod 6113)
  · change (3 : ZMod 6113)^6112 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6113-1 = 2^5 * 191^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 6113)^3056 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_191 hd
      subst q
      change (3 : ZMod 6113)^32 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6257 : Nat.Prime 6257 := by
  apply lucas_primality 6257 (3 : ZMod 6257)
  · change (3 : ZMod 6257)^6256 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6257-1 = 2^4 * 17^1 * 23^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 6257)^3128 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (3 : ZMod 6257)^368 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (3 : ZMod 6257)^272 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6317 : Nat.Prime 6317 := by
  apply lucas_primality 6317 (2 : ZMod 6317)
  · change (2 : ZMod 6317)^6316 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6317-1 = 2^2 * 1579^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6317)^3158 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1579 hd
      subst q
      change (2 : ZMod 6317)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6323 : Nat.Prime 6323 := by
  apply lucas_primality 6323 (2 : ZMod 6323)
  · change (2 : ZMod 6323)^6322 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6323-1 = 2^1 * 29^1 * 109^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6323)^3161 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 6323)^218 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_109 hd
      subst q
      change (2 : ZMod 6323)^58 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6619 : Nat.Prime 6619 := by
  apply lucas_primality 6619 (2 : ZMod 6619)
  · change (2 : ZMod 6619)^6618 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6619-1 = 2^1 * 3^1 * 1103^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6619)^3309 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 6619)^2206 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1103 hd
      subst q
      change (2 : ZMod 6619)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6949 : Nat.Prime 6949 := by
  apply lucas_primality 6949 (2 : ZMod 6949)
  · change (2 : ZMod 6949)^6948 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6949-1 = 2^2 * 3^2 * 193^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6949)^3474 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 6949)^2316 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_193 hd
      subst q
      change (2 : ZMod 6949)^36 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6971 : Nat.Prime 6971 := by
  apply lucas_primality 6971 (2 : ZMod 6971)
  · change (2 : ZMod 6971)^6970 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6971-1 = 2^1 * 5^1 * 17^1 * 41^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6971)^3485 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 6971)^1394 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 6971)^410 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (2 : ZMod 6971)^170 ≠ 1
      reduce_mod_char <;> decide

theorem prime_7043 : Nat.Prime 7043 := by
  apply lucas_primality 7043 (2 : ZMod 7043)
  · change (2 : ZMod 7043)^7042 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 7043-1 = 2^1 * 7^1 * 503^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 7043)^3521 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 7043)^1006 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_503 hd
      subst q
      change (2 : ZMod 7043)^14 ≠ 1
      reduce_mod_char <;> decide

theorem prime_7193 : Nat.Prime 7193 := by
  apply lucas_primality 7193 (3 : ZMod 7193)
  · change (3 : ZMod 7193)^7192 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 7193-1 = 2^3 * 29^1 * 31^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 7193)^3596 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (3 : ZMod 7193)^248 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (3 : ZMod 7193)^232 ≠ 1
      reduce_mod_char <;> decide

theorem prime_7481 : Nat.Prime 7481 := by
  apply lucas_primality 7481 (6 : ZMod 7481)
  · change (6 : ZMod 7481)^7480 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 7481-1 = 2^3 * 5^1 * 11^1 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 7481)^3740 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 7481)^1496 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (6 : ZMod 7481)^680 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (6 : ZMod 7481)^440 ≠ 1
      reduce_mod_char <;> decide

theorem prime_7793 : Nat.Prime 7793 := by
  apply lucas_primality 7793 (3 : ZMod 7793)
  · change (3 : ZMod 7793)^7792 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 7793-1 = 2^4 * 487^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 7793)^3896 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_487 hd
      subst q
      change (3 : ZMod 7793)^16 ≠ 1
      reduce_mod_char <;> decide

theorem prime_8111 : Nat.Prime 8111 := by
  apply lucas_primality 8111 (11 : ZMod 8111)
  · change (11 : ZMod 8111)^8110 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 8111-1 = 2^1 * 5^1 * 811^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 8111)^4055 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 8111)^1622 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_811 hd
      subst q
      change (11 : ZMod 8111)^10 ≠ 1
      reduce_mod_char <;> decide

theorem prime_8161 : Nat.Prime 8161 := by
  apply lucas_primality 8161 (7 : ZMod 8161)
  · change (7 : ZMod 8161)^8160 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 8161-1 = 2^5 * 3^1 * 5^1 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 8161)^4080 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 8161)^2720 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 8161)^1632 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (7 : ZMod 8161)^480 ≠ 1
      reduce_mod_char <;> decide

theorem prime_8443 : Nat.Prime 8443 := by
  apply lucas_primality 8443 (2 : ZMod 8443)
  · change (2 : ZMod 8443)^8442 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 8443-1 = 2^1 * 3^2 * 7^1 * 67^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 8443)^4221 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 8443)^2814 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 8443)^1206 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (2 : ZMod 8443)^126 ≠ 1
      reduce_mod_char <;> decide

theorem prime_8663 : Nat.Prime 8663 := by
  apply lucas_primality 8663 (5 : ZMod 8663)
  · change (5 : ZMod 8663)^8662 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 8663-1 = 2^1 * 61^1 * 71^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 8663)^4331 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      change (5 : ZMod 8663)^142 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      change (5 : ZMod 8663)^122 ≠ 1
      reduce_mod_char <;> decide

theorem prime_9109 : Nat.Prime 9109 := by
  apply lucas_primality 9109 (10 : ZMod 9109)
  · change (10 : ZMod 9109)^9108 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 9109-1 = 2^2 * 3^2 * 11^1 * 23^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 9109)^4554 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 9109)^3036 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (10 : ZMod 9109)^828 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (10 : ZMod 9109)^396 ≠ 1
      reduce_mod_char <;> decide

theorem prime_9199 : Nat.Prime 9199 := by
  apply lucas_primality 9199 (3 : ZMod 9199)
  · change (3 : ZMod 9199)^9198 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 9199-1 = 2^1 * 3^2 * 7^1 * 73^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 9199)^4599 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 9199)^3066 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 9199)^1314 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      change (3 : ZMod 9199)^126 ≠ 1
      reduce_mod_char <;> decide

theorem prime_9433 : Nat.Prime 9433 := by
  apply lucas_primality 9433 (5 : ZMod 9433)
  · change (5 : ZMod 9433)^9432 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 9433-1 = 2^3 * 3^2 * 131^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 9433)^4716 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 9433)^3144 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131 hd
      subst q
      change (5 : ZMod 9433)^72 ≠ 1
      reduce_mod_char <;> decide

theorem prime_9949 : Nat.Prime 9949 := by
  apply lucas_primality 9949 (2 : ZMod 9949)
  · change (2 : ZMod 9949)^9948 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 9949-1 = 2^2 * 3^1 * 829^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 9949)^4974 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 9949)^3316 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_829 hd
      subst q
      change (2 : ZMod 9949)^12 ≠ 1
      reduce_mod_char <;> decide

theorem prime_10453 : Nat.Prime 10453 := by
  apply lucas_primality 10453 (5 : ZMod 10453)
  · change (5 : ZMod 10453)^10452 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 10453-1 = 2^2 * 3^1 * 13^1 * 67^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 10453)^5226 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 10453)^3484 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 10453)^804 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (5 : ZMod 10453)^156 ≠ 1
      reduce_mod_char <;> decide

theorem prime_11261 : Nat.Prime 11261 := by
  apply lucas_primality 11261 (2 : ZMod 11261)
  · change (2 : ZMod 11261)^11260 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 11261-1 = 2^2 * 5^1 * 563^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 11261)^5630 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 11261)^2252 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_563 hd
      subst q
      change (2 : ZMod 11261)^20 ≠ 1
      reduce_mod_char <;> decide

theorem prime_11383 : Nat.Prime 11383 := by
  apply lucas_primality 11383 (5 : ZMod 11383)
  · change (5 : ZMod 11383)^11382 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 11383-1 = 2^1 * 3^1 * 7^1 * 271^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 11383)^5691 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 11383)^3794 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 11383)^1626 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_271 hd
      subst q
      change (5 : ZMod 11383)^42 ≠ 1
      reduce_mod_char <;> decide

theorem prime_12433 : Nat.Prime 12433 := by
  apply lucas_primality 12433 (13 : ZMod 12433)
  · change (13 : ZMod 12433)^12432 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 12433-1 = 2^4 * 3^1 * 7^1 * 37^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 12433)^6216 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (13 : ZMod 12433)^4144 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (13 : ZMod 12433)^1776 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (13 : ZMod 12433)^336 ≠ 1
      reduce_mod_char <;> decide

theorem prime_12437 : Nat.Prime 12437 := by
  apply lucas_primality 12437 (2 : ZMod 12437)
  · change (2 : ZMod 12437)^12436 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 12437-1 = 2^2 * 3109^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 12437)^6218 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3109 hd
      subst q
      change (2 : ZMod 12437)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_12619 : Nat.Prime 12619 := by
  apply lucas_primality 12619 (2 : ZMod 12619)
  · change (2 : ZMod 12619)^12618 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 12619-1 = 2^1 * 3^2 * 701^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 12619)^6309 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 12619)^4206 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_701 hd
      subst q
      change (2 : ZMod 12619)^18 ≠ 1
      reduce_mod_char <;> decide

theorem prime_12967 : Nat.Prime 12967 := by
  apply lucas_primality 12967 (3 : ZMod 12967)
  · change (3 : ZMod 12967)^12966 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 12967-1 = 2^1 * 3^1 * 2161^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 12967)^6483 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 12967)^4322 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2161 hd
      subst q
      change (3 : ZMod 12967)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_14009 : Nat.Prime 14009 := by
  apply lucas_primality 14009 (3 : ZMod 14009)
  · change (3 : ZMod 14009)^14008 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 14009-1 = 2^3 * 17^1 * 103^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 14009)^7004 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (3 : ZMod 14009)^824 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_103 hd
      subst q
      change (3 : ZMod 14009)^136 ≠ 1
      reduce_mod_char <;> decide

theorem prime_14029 : Nat.Prime 14029 := by
  apply lucas_primality 14029 (6 : ZMod 14029)
  · change (6 : ZMod 14029)^14028 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 14029-1 = 2^2 * 3^1 * 7^1 * 167^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 14029)^7014 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 14029)^4676 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 14029)^2004 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_167 hd
      subst q
      change (6 : ZMod 14029)^84 ≠ 1
      reduce_mod_char <;> decide

theorem prime_14437 : Nat.Prime 14437 := by
  apply lucas_primality 14437 (5 : ZMod 14437)
  · change (5 : ZMod 14437)^14436 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 14437-1 = 2^2 * 3^2 * 401^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 14437)^7218 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 14437)^4812 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_401 hd
      subst q
      change (5 : ZMod 14437)^36 ≠ 1
      reduce_mod_char <;> decide

theorem prime_14741 : Nat.Prime 14741 := by
  apply lucas_primality 14741 (2 : ZMod 14741)
  · change (2 : ZMod 14741)^14740 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 14741-1 = 2^2 * 5^1 * 11^1 * 67^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 14741)^7370 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 14741)^2948 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 14741)^1340 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (2 : ZMod 14741)^220 ≠ 1
      reduce_mod_char <;> decide

theorem prime_15527 : Nat.Prime 15527 := by
  apply lucas_primality 15527 (5 : ZMod 15527)
  · change (5 : ZMod 15527)^15526 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 15527-1 = 2^1 * 7^1 * 1109^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 15527)^7763 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 15527)^2218 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1109 hd
      subst q
      change (5 : ZMod 15527)^14 ≠ 1
      reduce_mod_char <;> decide

theorem prime_15907 : Nat.Prime 15907 := by
  apply lucas_primality 15907 (2 : ZMod 15907)
  · change (2 : ZMod 15907)^15906 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 15907-1 = 2^1 * 3^1 * 11^1 * 241^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 15907)^7953 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 15907)^5302 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 15907)^1446 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_241 hd
      subst q
      change (2 : ZMod 15907)^66 ≠ 1
      reduce_mod_char <;> decide

theorem prime_15959 : Nat.Prime 15959 := by
  apply lucas_primality 15959 (11 : ZMod 15959)
  · change (11 : ZMod 15959)^15958 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 15959-1 = 2^1 * 79^1 * 101^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 15959)^7979 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79 hd
      subst q
      change (11 : ZMod 15959)^202 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hd
      subst q
      change (11 : ZMod 15959)^158 ≠ 1
      reduce_mod_char <;> decide

theorem prime_16091 : Nat.Prime 16091 := by
  apply lucas_primality 16091 (6 : ZMod 16091)
  · change (6 : ZMod 16091)^16090 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 16091-1 = 2^1 * 5^1 * 1609^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 16091)^8045 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 16091)^3218 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1609 hd
      subst q
      change (6 : ZMod 16091)^10 ≠ 1
      reduce_mod_char <;> decide

theorem prime_16747 : Nat.Prime 16747 := by
  apply lucas_primality 16747 (2 : ZMod 16747)
  · change (2 : ZMod 16747)^16746 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 16747-1 = 2^1 * 3^1 * 2791^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 16747)^8373 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 16747)^5582 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2791 hd
      subst q
      change (2 : ZMod 16747)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_16883 : Nat.Prime 16883 := by
  apply lucas_primality 16883 (2 : ZMod 16883)
  · change (2 : ZMod 16883)^16882 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 16883-1 = 2^1 * 23^1 * 367^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 16883)^8441 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 16883)^734 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_367 hd
      subst q
      change (2 : ZMod 16883)^46 ≠ 1
      reduce_mod_char <;> decide

theorem prime_17137 : Nat.Prime 17137 := by
  apply lucas_primality 17137 (5 : ZMod 17137)
  · change (5 : ZMod 17137)^17136 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 17137-1 = 2^4 * 3^2 * 7^1 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 17137)^8568 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 17137)^5712 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 17137)^2448 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 17137)^1008 ≠ 1
      reduce_mod_char <;> decide

theorem prime_17623 : Nat.Prime 17623 := by
  apply lucas_primality 17623 (3 : ZMod 17623)
  · change (3 : ZMod 17623)^17622 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 17623-1 = 2^1 * 3^2 * 11^1 * 89^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 17623)^8811 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 17623)^5874 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 17623)^1602 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (3 : ZMod 17623)^198 ≠ 1
      reduce_mod_char <;> decide

theorem prime_18691 : Nat.Prime 18691 := by
  apply lucas_primality 18691 (3 : ZMod 18691)
  · change (3 : ZMod 18691)^18690 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 18691-1 = 2^1 * 3^1 * 5^1 * 7^1 * 89^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 18691)^9345 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 18691)^6230 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 18691)^3738 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 18691)^2670 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (3 : ZMod 18691)^210 ≠ 1
      reduce_mod_char <;> decide

theorem prime_18803 : Nat.Prime 18803 := by
  apply lucas_primality 18803 (5 : ZMod 18803)
  · change (5 : ZMod 18803)^18802 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 18803-1 = 2^1 * 7^1 * 17^1 * 79^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 18803)^9401 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 18803)^2686 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 18803)^1106 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79 hd
      subst q
      change (5 : ZMod 18803)^238 ≠ 1
      reduce_mod_char <;> decide

theorem prime_19993 : Nat.Prime 19993 := by
  apply lucas_primality 19993 (10 : ZMod 19993)
  · change (10 : ZMod 19993)^19992 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 19993-1 = 2^3 * 3^1 * 7^2 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 19993)^9996 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 19993)^6664 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (10 : ZMod 19993)^2856 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (10 : ZMod 19993)^1176 ≠ 1
      reduce_mod_char <;> decide

theorem prime_20233 : Nat.Prime 20233 := by
  apply lucas_primality 20233 (5 : ZMod 20233)
  · change (5 : ZMod 20233)^20232 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 20233-1 = 2^3 * 3^2 * 281^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 20233)^10116 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 20233)^6744 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_281 hd
      subst q
      change (5 : ZMod 20233)^72 ≠ 1
      reduce_mod_char <;> decide

theorem prime_23321 : Nat.Prime 23321 := by
  apply lucas_primality 23321 (3 : ZMod 23321)
  · change (3 : ZMod 23321)^23320 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 23321-1 = 2^3 * 5^1 * 11^1 * 53^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 23321)^11660 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 23321)^4664 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 23321)^2120 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (3 : ZMod 23321)^440 ≠ 1
      reduce_mod_char <;> decide

theorem prime_23743 : Nat.Prime 23743 := by
  apply lucas_primality 23743 (3 : ZMod 23743)
  · change (3 : ZMod 23743)^23742 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 23743-1 = 2^1 * 3^2 * 1319^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 23743)^11871 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 23743)^7914 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1319 hd
      subst q
      change (3 : ZMod 23743)^18 ≠ 1
      reduce_mod_char <;> decide

theorem prime_30181 : Nat.Prime 30181 := by
  apply lucas_primality 30181 (2 : ZMod 30181)
  · change (2 : ZMod 30181)^30180 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 30181-1 = 2^2 * 3^1 * 5^1 * 503^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 30181)^15090 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 30181)^10060 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 30181)^6036 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_503 hd
      subst q
      change (2 : ZMod 30181)^60 ≠ 1
      reduce_mod_char <;> decide

theorem prime_31477 : Nat.Prime 31477 := by
  apply lucas_primality 31477 (6 : ZMod 31477)
  · change (6 : ZMod 31477)^31476 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 31477-1 = 2^2 * 3^1 * 43^1 * 61^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 31477)^15738 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 31477)^10492 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (6 : ZMod 31477)^732 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      change (6 : ZMod 31477)^516 ≠ 1
      reduce_mod_char <;> decide

theorem prime_32993 : Nat.Prime 32993 := by
  apply lucas_primality 32993 (3 : ZMod 32993)
  · change (3 : ZMod 32993)^32992 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 32993-1 = 2^5 * 1031^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 32993)^16496 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1031 hd
      subst q
      change (3 : ZMod 32993)^32 ≠ 1
      reduce_mod_char <;> decide

theorem prime_33767 : Nat.Prime 33767 := by
  apply lucas_primality 33767 (5 : ZMod 33767)
  · change (5 : ZMod 33767)^33766 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 33767-1 = 2^1 * 16883^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 33767)^16883 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_16883 hd
      subst q
      change (5 : ZMod 33767)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_33773 : Nat.Prime 33773 := by
  apply lucas_primality 33773 (2 : ZMod 33773)
  · change (2 : ZMod 33773)^33772 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 33773-1 = 2^2 * 8443^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 33773)^16886 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_8443 hd
      subst q
      change (2 : ZMod 33773)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_36527 : Nat.Prime 36527 := by
  apply lucas_primality 36527 (5 : ZMod 36527)
  · change (5 : ZMod 36527)^36526 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 36527-1 = 2^1 * 7^1 * 2609^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 36527)^18263 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 36527)^5218 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2609 hd
      subst q
      change (5 : ZMod 36527)^14 ≠ 1
      reduce_mod_char <;> decide

theorem prime_43319 : Nat.Prime 43319 := by
  apply lucas_primality 43319 (11 : ZMod 43319)
  · change (11 : ZMod 43319)^43318 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 43319-1 = 2^1 * 11^2 * 179^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 43319)^21659 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (11 : ZMod 43319)^3938 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_179 hd
      subst q
      change (11 : ZMod 43319)^242 ≠ 1
      reduce_mod_char <;> decide

theorem prime_45533 : Nat.Prime 45533 := by
  apply lucas_primality 45533 (2 : ZMod 45533)
  · change (2 : ZMod 45533)^45532 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 45533-1 = 2^2 * 11383^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 45533)^22766 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11383 hd
      subst q
      change (2 : ZMod 45533)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_49739 : Nat.Prime 49739 := by
  apply lucas_primality 49739 (2 : ZMod 49739)
  · change (2 : ZMod 49739)^49738 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 49739-1 = 2^1 * 13^1 * 1913^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 49739)^24869 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 49739)^3826 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1913 hd
      subst q
      change (2 : ZMod 49739)^26 ≠ 1
      reduce_mod_char <;> decide

theorem prime_50513 : Nat.Prime 50513 := by
  apply lucas_primality 50513 (3 : ZMod 50513)
  · change (3 : ZMod 50513)^50512 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 50513-1 = 2^4 * 7^1 * 11^1 * 41^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 50513)^25256 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 50513)^7216 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 50513)^4592 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (3 : ZMod 50513)^1232 ≠ 1
      reduce_mod_char <;> decide

theorem prime_52127 : Nat.Prime 52127 := by
  apply lucas_primality 52127 (5 : ZMod 52127)
  · change (5 : ZMod 52127)^52126 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 52127-1 = 2^1 * 67^1 * 389^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 52127)^26063 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (5 : ZMod 52127)^778 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_389 hd
      subst q
      change (5 : ZMod 52127)^134 ≠ 1
      reduce_mod_char <;> decide

theorem prime_52541 : Nat.Prime 52541 := by
  apply lucas_primality 52541 (2 : ZMod 52541)
  · change (2 : ZMod 52541)^52540 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 52541-1 = 2^2 * 5^1 * 37^1 * 71^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 52541)^26270 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 52541)^10508 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 52541)^1420 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      change (2 : ZMod 52541)^740 ≠ 1
      reduce_mod_char <;> decide

theorem prime_53047 : Nat.Prime 53047 := by
  apply lucas_primality 53047 (3 : ZMod 53047)
  · change (3 : ZMod 53047)^53046 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 53047-1 = 2^1 * 3^2 * 7^1 * 421^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 53047)^26523 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 53047)^17682 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 53047)^7578 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_421 hd
      subst q
      change (3 : ZMod 53047)^126 ≠ 1
      reduce_mod_char <;> decide

theorem prime_60527 : Nat.Prime 60527 := by
  apply lucas_primality 60527 (5 : ZMod 60527)
  · change (5 : ZMod 60527)^60526 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 60527-1 = 2^1 * 53^1 * 571^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 60527)^30263 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (5 : ZMod 60527)^1142 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_571 hd
      subst q
      change (5 : ZMod 60527)^106 ≠ 1
      reduce_mod_char <;> decide

theorem prime_60637 : Nat.Prime 60637 := by
  apply lucas_primality 60637 (2 : ZMod 60637)
  · change (2 : ZMod 60637)^60636 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 60637-1 = 2^2 * 3^1 * 31^1 * 163^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 60637)^30318 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 60637)^20212 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (2 : ZMod 60637)^1956 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_163 hd
      subst q
      change (2 : ZMod 60637)^372 ≠ 1
      reduce_mod_char <;> decide

theorem prime_65449 : Nat.Prime 65449 := by
  apply lucas_primality 65449 (11 : ZMod 65449)
  · change (11 : ZMod 65449)^65448 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 65449-1 = 2^3 * 3^4 * 101^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 65449)^32724 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 65449)^21816 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hd
      subst q
      change (11 : ZMod 65449)^648 ≠ 1
      reduce_mod_char <;> decide

theorem prime_77521 : Nat.Prime 77521 := by
  apply lucas_primality 77521 (7 : ZMod 77521)
  · change (7 : ZMod 77521)^77520 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 77521-1 = 2^4 * 3^1 * 5^1 * 17^1 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 77521)^38760 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 77521)^25840 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 77521)^15504 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (7 : ZMod 77521)^4560 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (7 : ZMod 77521)^4080 ≠ 1
      reduce_mod_char <;> decide

theorem prime_78509 : Nat.Prime 78509 := by
  apply lucas_primality 78509 (3 : ZMod 78509)
  · change (3 : ZMod 78509)^78508 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 78509-1 = 2^2 * 19^1 * 1033^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 78509)^39254 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 78509)^4132 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1033 hd
      subst q
      change (3 : ZMod 78509)^76 ≠ 1
      reduce_mod_char <;> decide

theorem prime_80849 : Nat.Prime 80849 := by
  apply lucas_primality 80849 (3 : ZMod 80849)
  · change (3 : ZMod 80849)^80848 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 80849-1 = 2^4 * 31^1 * 163^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 80849)^40424 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (3 : ZMod 80849)^2608 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_163 hd
      subst q
      change (3 : ZMod 80849)^496 ≠ 1
      reduce_mod_char <;> decide

theorem prime_83653 : Nat.Prime 83653 := by
  apply lucas_primality 83653 (5 : ZMod 83653)
  · change (5 : ZMod 83653)^83652 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 83653-1 = 2^2 * 3^1 * 6971^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 83653)^41826 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 83653)^27884 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6971 hd
      subst q
      change (5 : ZMod 83653)^12 ≠ 1
      reduce_mod_char <;> decide

theorem prime_93901 : Nat.Prime 93901 := by
  apply lucas_primality 93901 (2 : ZMod 93901)
  · change (2 : ZMod 93901)^93900 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 93901-1 = 2^2 * 3^1 * 5^2 * 313^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 93901)^46950 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 93901)^31300 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 93901)^18780 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_313 hd
      subst q
      change (2 : ZMod 93901)^300 ≠ 1
      reduce_mod_char <;> decide

theorem prime_101027 : Nat.Prime 101027 := by
  apply lucas_primality 101027 (2 : ZMod 101027)
  · change (2 : ZMod 101027)^101026 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 101027-1 = 2^1 * 50513^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 101027)^50513 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_50513 hd
      subst q
      change (2 : ZMod 101027)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_101117 : Nat.Prime 101117 := by
  apply lucas_primality 101117 (2 : ZMod 101117)
  · change (2 : ZMod 101117)^101116 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 101117-1 = 2^2 * 17^1 * 1487^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 101117)^50558 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 101117)^5948 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1487 hd
      subst q
      change (2 : ZMod 101117)^68 ≠ 1
      reduce_mod_char <;> decide

theorem prime_118399 : Nat.Prime 118399 := by
  apply lucas_primality 118399 (17 : ZMod 118399)
  · change (17 : ZMod 118399)^118398 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 118399-1 = 2^1 * 3^1 * 7^1 * 2819^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (17 : ZMod 118399)^59199 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (17 : ZMod 118399)^39466 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (17 : ZMod 118399)^16914 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2819 hd
      subst q
      change (17 : ZMod 118399)^42 ≠ 1
      reduce_mod_char <;> decide

theorem prime_119737 : Nat.Prime 119737 := by
  apply lucas_primality 119737 (10 : ZMod 119737)
  · change (10 : ZMod 119737)^119736 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 119737-1 = 2^3 * 3^2 * 1663^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 119737)^59868 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 119737)^39912 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1663 hd
      subst q
      change (10 : ZMod 119737)^72 ≠ 1
      reduce_mod_char <;> decide

theorem prime_124181 : Nat.Prime 124181 := by
  apply lucas_primality 124181 (2 : ZMod 124181)
  · change (2 : ZMod 124181)^124180 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 124181-1 = 2^2 * 5^1 * 7^1 * 887^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 124181)^62090 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 124181)^24836 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 124181)^17740 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_887 hd
      subst q
      change (2 : ZMod 124181)^140 ≠ 1
      reduce_mod_char <;> decide

theorem prime_128311 : Nat.Prime 128311 := by
  apply lucas_primality 128311 (7 : ZMod 128311)
  · change (7 : ZMod 128311)^128310 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 128311-1 = 2^1 * 3^1 * 5^1 * 7^1 * 13^1 * 47^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 128311)^64155 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 128311)^42770 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 128311)^25662 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 128311)^18330 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (7 : ZMod 128311)^9870 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (7 : ZMod 128311)^2730 ≠ 1
      reduce_mod_char <;> decide

theorem prime_129719 : Nat.Prime 129719 := by
  apply lucas_primality 129719 (7 : ZMod 129719)
  · change (7 : ZMod 129719)^129718 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 129719-1 = 2^1 * 79^1 * 821^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 129719)^64859 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79 hd
      subst q
      change (7 : ZMod 129719)^1642 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_821 hd
      subst q
      change (7 : ZMod 129719)^158 ≠ 1
      reduce_mod_char <;> decide

theorem prime_141697 : Nat.Prime 141697 := by
  apply lucas_primality 141697 (10 : ZMod 141697)
  · change (10 : ZMod 141697)^141696 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 141697-1 = 2^7 * 3^3 * 41^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 141697)^70848 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 141697)^47232 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (10 : ZMod 141697)^3456 ≠ 1
      reduce_mod_char <;> decide

theorem prime_145723 : Nat.Prime 145723 := by
  apply lucas_primality 145723 (3 : ZMod 145723)
  · change (3 : ZMod 145723)^145722 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 145723-1 = 2^1 * 3^1 * 149^1 * 163^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 145723)^72861 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 145723)^48574 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_149 hd
      subst q
      change (3 : ZMod 145723)^978 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_163 hd
      subst q
      change (3 : ZMod 145723)^894 ≠ 1
      reduce_mod_char <;> decide

theorem prime_157019 : Nat.Prime 157019 := by
  apply lucas_primality 157019 (2 : ZMod 157019)
  · change (2 : ZMod 157019)^157018 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 157019-1 = 2^1 * 78509^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 157019)^78509 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_78509 hd
      subst q
      change (2 : ZMod 157019)^2 ≠ 1
      reduce_mod_char <;> decide

theorem prime_161569 : Nat.Prime 161569 := by
  apply lucas_primality 161569 (13 : ZMod 161569)
  · change (13 : ZMod 161569)^161568 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 161569-1 = 2^5 * 3^3 * 11^1 * 17^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 161569)^80784 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (13 : ZMod 161569)^53856 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (13 : ZMod 161569)^14688 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (13 : ZMod 161569)^9504 ≠ 1
      reduce_mod_char <;> decide

theorem prime_167471 : Nat.Prime 167471 := by
  apply lucas_primality 167471 (19 : ZMod 167471)
  · change (19 : ZMod 167471)^167470 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 167471-1 = 2^1 * 5^1 * 16747^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (19 : ZMod 167471)^83735 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (19 : ZMod 167471)^33494 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_16747 hd
      subst q
      change (19 : ZMod 167471)^10 ≠ 1
      reduce_mod_char <;> decide

theorem prime_181537 : Nat.Prime 181537 := by
  apply lucas_primality 181537 (5 : ZMod 181537)
  · change (5 : ZMod 181537)^181536 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 181537-1 = 2^5 * 3^1 * 31^1 * 61^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 181537)^90768 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 181537)^60512 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (5 : ZMod 181537)^5856 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      change (5 : ZMod 181537)^2976 ≠ 1
      reduce_mod_char <;> decide

theorem prime_181609 : Nat.Prime 181609 := by
  apply lucas_primality 181609 (11 : ZMod 181609)
  · change (11 : ZMod 181609)^181608 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 181609-1 = 2^3 * 3^1 * 7^1 * 23^1 * 47^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 181609)^90804 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 181609)^60536 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (11 : ZMod 181609)^25944 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (11 : ZMod 181609)^7896 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (11 : ZMod 181609)^3864 ≠ 1
      reduce_mod_char <;> decide

theorem prime_186283 : Nat.Prime 186283 := by
  apply lucas_primality 186283 (3 : ZMod 186283)
  · change (3 : ZMod 186283)^186282 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 186283-1 = 2^1 * 3^2 * 79^1 * 131^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 186283)^93141 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 186283)^62094 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79 hd
      subst q
      change (3 : ZMod 186283)^2358 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131 hd
      subst q
      change (3 : ZMod 186283)^1422 ≠ 1
      reduce_mod_char <;> decide

theorem prime_210809 : Nat.Prime 210809 := by
  apply lucas_primality 210809 (3 : ZMod 210809)
  · change (3 : ZMod 210809)^210808 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 210809-1 = 2^3 * 13^1 * 2027^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 210809)^105404 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (3 : ZMod 210809)^16216 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2027 hd
      subst q
      change (3 : ZMod 210809)^104 ≠ 1
      reduce_mod_char <;> decide

theorem prime_256589 : Nat.Prime 256589 := by
  apply lucas_primality 256589 (2 : ZMod 256589)
  · change (2 : ZMod 256589)^256588 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 256589-1 = 2^2 * 23^1 * 2789^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 256589)^128294 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 256589)^11156 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2789 hd
      subst q
      change (2 : ZMod 256589)^92 ≠ 1
      reduce_mod_char <;> decide

theorem prime_265339 : Nat.Prime 265339 := by
  apply lucas_primality 265339 (2 : ZMod 265339)
  · change (2 : ZMod 265339)^265338 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 265339-1 = 2^1 * 3^2 * 14741^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 265339)^132669 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 265339)^88446 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_14741 hd
      subst q
      change (2 : ZMod 265339)^18 ≠ 1
      reduce_mod_char <;> decide

theorem prime_275963 : Nat.Prime 275963 := by
  apply lucas_primality 275963 (2 : ZMod 275963)
  · change (2 : ZMod 275963)^275962 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 275963-1 = 2^1 * 31^1 * 4451^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 275963)^137981 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (2 : ZMod 275963)^8902 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4451 hd
      subst q
      change (2 : ZMod 275963)^62 ≠ 1
      reduce_mod_char <;> decide

theorem prime_302681 : Nat.Prime 302681 := by
  apply lucas_primality 302681 (3 : ZMod 302681)
  · change (3 : ZMod 302681)^302680 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 302681-1 = 2^3 * 5^1 * 7^1 * 23^1 * 47^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 302681)^151340 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 302681)^60536 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 302681)^43240 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (3 : ZMod 302681)^13160 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (3 : ZMod 302681)^6440 ≠ 1
      reduce_mod_char <;> decide

theorem prime_330839 : Nat.Prime 330839 := by
  apply lucas_primality 330839 (11 : ZMod 330839)
  · change (11 : ZMod 330839)^330838 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 330839-1 = 2^1 * 83^1 * 1993^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 330839)^165419 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (11 : ZMod 330839)^3986 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1993 hd
      subst q
      change (11 : ZMod 330839)^166 ≠ 1
      reduce_mod_char <;> decide

theorem prime_387631 : Nat.Prime 387631 := by
  apply lucas_primality 387631 (6 : ZMod 387631)
  · change (6 : ZMod 387631)^387630 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 387631-1 = 2^1 * 3^2 * 5^1 * 59^1 * 73^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 387631)^193815 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 387631)^129210 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 387631)^77526 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (6 : ZMod 387631)^6570 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      change (6 : ZMod 387631)^5310 ≠ 1
      reduce_mod_char <;> decide

theorem prime_417017 : Nat.Prime 417017 := by
  apply lucas_primality 417017 (3 : ZMod 417017)
  · change (3 : ZMod 417017)^417016 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 417017-1 = 2^3 * 52127^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 417017)^208508 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_52127 hd
      subst q
      change (3 : ZMod 417017)^8 ≠ 1
      reduce_mod_char <;> decide

theorem prime_496747 : Nat.Prime 496747 := by
  apply lucas_primality 496747 (2 : ZMod 496747)
  · change (2 : ZMod 496747)^496746 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 496747-1 = 2^1 * 3^3 * 9199^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 496747)^248373 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 496747)^165582 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9199 hd
      subst q
      change (2 : ZMod 496747)^54 ≠ 1
      reduce_mod_char <;> decide

theorem prime_625489 : Nat.Prime 625489 := by
  apply lucas_primality 625489 (13 : ZMod 625489)
  · change (13 : ZMod 625489)^625488 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 625489-1 = 2^4 * 3^1 * 83^1 * 157^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 625489)^312744 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (13 : ZMod 625489)^208496 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (13 : ZMod 625489)^7536 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_157 hd
      subst q
      change (13 : ZMod 625489)^3984 ≠ 1
      reduce_mod_char <;> decide

theorem prime_633791 : Nat.Prime 633791 := by
  apply lucas_primality 633791 (11 : ZMod 633791)
  · change (11 : ZMod 633791)^633790 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 633791-1 = 2^1 * 5^1 * 61^1 * 1039^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 633791)^316895 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 633791)^126758 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      change (11 : ZMod 633791)^10390 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1039 hd
      subst q
      change (11 : ZMod 633791)^610 ≠ 1
      reduce_mod_char <;> decide

theorem prime_662477 : Nat.Prime 662477 := by
  apply lucas_primality 662477 (2 : ZMod 662477)
  · change (2 : ZMod 662477)^662476 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 662477-1 = 2^2 * 29^1 * 5711^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 662477)^331238 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 662477)^22844 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5711 hd
      subst q
      change (2 : ZMod 662477)^116 ≠ 1
      reduce_mod_char <;> decide

theorem prime_680767 : Nat.Prime 680767 := by
  apply lucas_primality 680767 (19 : ZMod 680767)
  · change (19 : ZMod 680767)^680766 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 680767-1 = 2^1 * 3^1 * 83^1 * 1367^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (19 : ZMod 680767)^340383 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (19 : ZMod 680767)^226922 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (19 : ZMod 680767)^8202 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1367 hd
      subst q
      change (19 : ZMod 680767)^498 ≠ 1
      reduce_mod_char <;> decide

theorem prime_718423 : Nat.Prime 718423 := by
  apply lucas_primality 718423 (3 : ZMod 718423)
  · change (3 : ZMod 718423)^718422 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 718423-1 = 2^1 * 3^1 * 119737^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 718423)^359211 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 718423)^239474 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_119737 hd
      subst q
      change (3 : ZMod 718423)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_745133 : Nat.Prime 745133 := by
  apply lucas_primality 745133 (2 : ZMod 745133)
  · change (2 : ZMod 745133)^745132 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 745133-1 = 2^2 * 186283^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 745133)^372566 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_186283 hd
      subst q
      change (2 : ZMod 745133)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_790021 : Nat.Prime 790021 := by
  apply lucas_primality 790021 (17 : ZMod 790021)
  · change (17 : ZMod 790021)^790020 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 790021-1 = 2^2 * 3^3 * 5^1 * 7^1 * 11^1 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (17 : ZMod 790021)^395010 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (17 : ZMod 790021)^263340 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (17 : ZMod 790021)^158004 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (17 : ZMod 790021)^112860 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (17 : ZMod 790021)^71820 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (17 : ZMod 790021)^41580 ≠ 1
      reduce_mod_char <;> decide

theorem prime_823981 : Nat.Prime 823981 := by
  apply lucas_primality 823981 (6 : ZMod 823981)
  · change (6 : ZMod 823981)^823980 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 823981-1 = 2^2 * 3^1 * 5^1 * 31^1 * 443^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 823981)^411990 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 823981)^274660 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 823981)^164796 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (6 : ZMod 823981)^26580 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_443 hd
      subst q
      change (6 : ZMod 823981)^1860 ≠ 1
      reduce_mod_char <;> decide

theorem prime_907691 : Nat.Prime 907691 := by
  apply lucas_primality 907691 (2 : ZMod 907691)
  · change (2 : ZMod 907691)^907690 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 907691-1 = 2^1 * 5^1 * 7^1 * 12967^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 907691)^453845 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 907691)^181538 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 907691)^129670 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_12967 hd
      subst q
      change (2 : ZMod 907691)^70 ≠ 1
      reduce_mod_char <;> decide

theorem prime_907727 : Nat.Prime 907727 := by
  apply lucas_primality 907727 (5 : ZMod 907727)
  · change (5 : ZMod 907727)^907726 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 907727-1 = 2^1 * 97^1 * 4679^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 907727)^453863 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
      subst q
      change (5 : ZMod 907727)^9358 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4679 hd
      subst q
      change (5 : ZMod 907727)^194 ≠ 1
      reduce_mod_char <;> decide

theorem prime_907757 : Nat.Prime 907757 := by
  apply lucas_primality 907757 (2 : ZMod 907757)
  · change (2 : ZMod 907757)^907756 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 907757-1 = 2^2 * 229^1 * 991^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 907757)^453878 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_229 hd
      subst q
      change (2 : ZMod 907757)^3964 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_991 hd
      subst q
      change (2 : ZMod 907757)^916 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1046369 : Nat.Prime 1046369 := by
  apply lucas_primality 1046369 (3 : ZMod 1046369)
  · change (3 : ZMod 1046369)^1046368 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1046369-1 = 2^5 * 19^1 * 1721^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1046369)^523184 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 1046369)^55072 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1721 hd
      subst q
      change (3 : ZMod 1046369)^608 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1065677 : Nat.Prime 1065677 := by
  apply lucas_primality 1065677 (2 : ZMod 1065677)
  · change (2 : ZMod 1065677)^1065676 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1065677-1 = 2^2 * 263^1 * 1013^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1065677)^532838 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_263 hd
      subst q
      change (2 : ZMod 1065677)^4052 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1013 hd
      subst q
      change (2 : ZMod 1065677)^1052 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1095811 : Nat.Prime 1095811 := by
  apply lucas_primality 1095811 (2 : ZMod 1095811)
  · change (2 : ZMod 1095811)^1095810 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1095811-1 = 2^1 * 3^1 * 5^1 * 36527^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1095811)^547905 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 1095811)^365270 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 1095811)^219162 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_36527 hd
      subst q
      change (2 : ZMod 1095811)^30 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1098709 : Nat.Prime 1098709 := by
  apply lucas_primality 1098709 (2 : ZMod 1098709)
  · change (2 : ZMod 1098709)^1098708 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1098709-1 = 2^2 * 3^1 * 13^1 * 7043^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1098709)^549354 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 1098709)^366236 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 1098709)^84516 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7043 hd
      subst q
      change (2 : ZMod 1098709)^156 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1476203 : Nat.Prime 1476203 := by
  apply lucas_primality 1476203 (2 : ZMod 1476203)
  · change (2 : ZMod 1476203)^1476202 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1476203-1 = 2^1 * 7^1 * 13^1 * 8111^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1476203)^738101 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 1476203)^210886 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 1476203)^113554 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_8111 hd
      subst q
      change (2 : ZMod 1476203)^182 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2493721 : Nat.Prime 2493721 := by
  apply lucas_primality 2493721 (7 : ZMod 2493721)
  · change (7 : ZMod 2493721)^2493720 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2493721-1 = 2^3 * 3^3 * 5^1 * 2309^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 2493721)^1246860 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 2493721)^831240 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 2493721)^498744 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2309 hd
      subst q
      change (7 : ZMod 2493721)^1080 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2602711 : Nat.Prime 2602711 := by
  apply lucas_primality 2602711 (3 : ZMod 2602711)
  · change (3 : ZMod 2602711)^2602710 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2602711-1 = 2^1 * 3^2 * 5^1 * 11^2 * 239^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2602711)^1301355 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 2602711)^867570 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 2602711)^520542 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 2602711)^236610 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_239 hd
      subst q
      change (3 : ZMod 2602711)^10890 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2723069 : Nat.Prime 2723069 := by
  apply lucas_primality 2723069 (2 : ZMod 2723069)
  · change (2 : ZMod 2723069)^2723068 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2723069-1 = 2^2 * 680767^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2723069)^1361534 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_680767 hd
      subst q
      change (2 : ZMod 2723069)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3196511 : Nat.Prime 3196511 := by
  apply lucas_primality 3196511 (13 : ZMod 3196511)
  · change (13 : ZMod 3196511)^3196510 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3196511-1 = 2^1 * 5^1 * 17^1 * 18803^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 3196511)^1598255 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (13 : ZMod 3196511)^639302 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (13 : ZMod 3196511)^188030 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_18803 hd
      subst q
      change (13 : ZMod 3196511)^170 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3502943 : Nat.Prime 3502943 := by
  apply lucas_primality 3502943 (5 : ZMod 3502943)
  · change (5 : ZMod 3502943)^3502942 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3502943-1 = 2^1 * 277^1 * 6323^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 3502943)^1751471 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_277 hd
      subst q
      change (5 : ZMod 3502943)^12646 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6323 hd
      subst q
      change (5 : ZMod 3502943)^554 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3599639 : Nat.Prime 3599639 := by
  apply lucas_primality 3599639 (7 : ZMod 3599639)
  · change (7 : ZMod 3599639)^3599638 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3599639-1 = 2^1 * 7^2 * 23^1 * 1597^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 3599639)^1799819 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 3599639)^514234 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (7 : ZMod 3599639)^156506 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1597 hd
      subst q
      change (7 : ZMod 3599639)^2254 ≠ 1
      reduce_mod_char <;> decide

theorem prime_5176763 : Nat.Prime 5176763 := by
  apply lucas_primality 5176763 (2 : ZMod 5176763)
  · change (2 : ZMod 5176763)^5176762 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5176763-1 = 2^1 * 569^1 * 4549^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 5176763)^2588381 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_569 hd
      subst q
      change (2 : ZMod 5176763)^9098 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4549 hd
      subst q
      change (2 : ZMod 5176763)^1138 ≠ 1
      reduce_mod_char <;> decide

theorem prime_5821129 : Nat.Prime 5821129 := by
  apply lucas_primality 5821129 (14 : ZMod 5821129)
  · change (14 : ZMod 5821129)^5821128 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5821129-1 = 2^3 * 3^2 * 80849^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (14 : ZMod 5821129)^2910564 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (14 : ZMod 5821129)^1940376 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_80849 hd
      subst q
      change (14 : ZMod 5821129)^72 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6057991 : Nat.Prime 6057991 := by
  apply lucas_primality 6057991 (3 : ZMod 6057991)
  · change (3 : ZMod 6057991)^6057990 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6057991-1 = 2^1 * 3^7 * 5^1 * 277^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 6057991)^3028995 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 6057991)^2019330 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 6057991)^1211598 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_277 hd
      subst q
      change (3 : ZMod 6057991)^21870 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6126649 : Nat.Prime 6126649 := by
  apply lucas_primality 6126649 (31 : ZMod 6126649)
  · change (31 : ZMod 6126649)^6126648 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6126649-1 = 2^3 * 3^1 * 11^1 * 23^1 * 1009^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (31 : ZMod 6126649)^3063324 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (31 : ZMod 6126649)^2042216 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (31 : ZMod 6126649)^556968 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (31 : ZMod 6126649)^266376 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1009 hd
      subst q
      change (31 : ZMod 6126649)^6072 ≠ 1
      reduce_mod_char <;> decide

theorem prime_8169137 : Nat.Prime 8169137 := by
  apply lucas_primality 8169137 (3 : ZMod 8169137)
  · change (3 : ZMod 8169137)^8169136 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 8169137-1 = 2^4 * 103^1 * 4957^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 8169137)^4084568 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_103 hd
      subst q
      change (3 : ZMod 8169137)^79312 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4957 hd
      subst q
      change (3 : ZMod 8169137)^1648 ≠ 1
      reduce_mod_char <;> decide

theorem prime_14280611 : Nat.Prime 14280611 := by
  apply lucas_primality 14280611 (2 : ZMod 14280611)
  · change (2 : ZMod 14280611)^14280610 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 14280611-1 = 2^1 * 5^1 * 521^1 * 2741^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 14280611)^7140305 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 14280611)^2856122 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_521 hd
      subst q
      change (2 : ZMod 14280611)^27410 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2741 hd
      subst q
      change (2 : ZMod 14280611)^5210 ≠ 1
      reduce_mod_char <;> decide

theorem prime_15387863 : Nat.Prime 15387863 := by
  apply lucas_primality 15387863 (5 : ZMod 15387863)
  · change (5 : ZMod 15387863)^15387862 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 15387863-1 = 2^1 * 7^2 * 157019^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 15387863)^7693931 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 15387863)^2198266 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_157019 hd
      subst q
      change (5 : ZMod 15387863)^98 ≠ 1
      reduce_mod_char <;> decide

theorem prime_17793833 : Nat.Prime 17793833 := by
  apply lucas_primality 17793833 (5 : ZMod 17793833)
  · change (5 : ZMod 17793833)^17793832 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 17793833-1 = 2^3 * 7^1 * 17^1 * 18691^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 17793833)^8896916 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 17793833)^2541976 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 17793833)^1046696 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_18691 hd
      subst q
      change (5 : ZMod 17793833)^952 ≠ 1
      reduce_mod_char <;> decide

theorem prime_21327109 : Nat.Prime 21327109 := by
  apply lucas_primality 21327109 (2 : ZMod 21327109)
  · change (2 : ZMod 21327109)^21327108 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 21327109-1 = 2^2 * 3^1 * 11^1 * 161569^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 21327109)^10663554 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 21327109)^7109036 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 21327109)^1938828 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_161569 hd
      subst q
      change (2 : ZMod 21327109)^132 ≠ 1
      reduce_mod_char <;> decide

theorem prime_21576097 : Nat.Prime 21576097 := by
  apply lucas_primality 21576097 (17 : ZMod 21576097)
  · change (17 : ZMod 21576097)^21576096 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 21576097-1 = 2^5 * 3^2 * 19^1 * 3943^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (17 : ZMod 21576097)^10788048 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (17 : ZMod 21576097)^7192032 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (17 : ZMod 21576097)^1135584 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3943 hd
      subst q
      change (17 : ZMod 21576097)^5472 ≠ 1
      reduce_mod_char <;> decide

theorem prime_22894073 : Nat.Prime 22894073 := by
  apply lucas_primality 22894073 (3 : ZMod 22894073)
  · change (3 : ZMod 22894073)^22894072 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 22894073-1 = 2^3 * 41^1 * 223^1 * 313^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 22894073)^11447036 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (3 : ZMod 22894073)^558392 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_223 hd
      subst q
      change (3 : ZMod 22894073)^102664 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_313 hd
      subst q
      change (3 : ZMod 22894073)^73144 ≠ 1
      reduce_mod_char <;> decide

theorem prime_24506597 : Nat.Prime 24506597 := by
  apply lucas_primality 24506597 (2 : ZMod 24506597)
  · change (2 : ZMod 24506597)^24506596 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 24506597-1 = 2^2 * 6126649^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 24506597)^12253298 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6126649 hd
      subst q
      change (2 : ZMod 24506597)^4 ≠ 1
      reduce_mod_char <;> decide

theorem prime_26467121 : Nat.Prime 26467121 := by
  apply lucas_primality 26467121 (3 : ZMod 26467121)
  · change (3 : ZMod 26467121)^26467120 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 26467121-1 = 2^4 * 5^1 * 330839^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 26467121)^13233560 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 26467121)^5293424 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_330839 hd
      subst q
      change (3 : ZMod 26467121)^80 ≠ 1
      reduce_mod_char <;> decide

theorem prime_36090959 : Nat.Prime 36090959 := by
  apply lucas_primality 36090959 (7 : ZMod 36090959)
  · change (7 : ZMod 36090959)^36090958 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 36090959-1 = 2^1 * 4243^1 * 4253^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 36090959)^18045479 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4243 hd
      subst q
      change (7 : ZMod 36090959)^8506 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4253 hd
      subst q
      change (7 : ZMod 36090959)^8486 ≠ 1
      reduce_mod_char <;> decide

theorem prime_42234151 : Nat.Prime 42234151 := by
  apply lucas_primality 42234151 (3 : ZMod 42234151)
  · change (3 : ZMod 42234151)^42234150 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 42234151-1 = 2^1 * 3^1 * 5^2 * 7^1 * 19^1 * 29^1 * 73^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 42234151)^21117075 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 42234151)^14078050 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 42234151)^8446830 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 42234151)^6033450 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 42234151)^2222850 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (3 : ZMod 42234151)^1456350 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      change (3 : ZMod 42234151)^578550 ≠ 1
      reduce_mod_char <;> decide

theorem prime_50898293 : Nat.Prime 50898293 := by
  apply lucas_primality 50898293 (2 : ZMod 50898293)
  · change (2 : ZMod 50898293)^50898292 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 50898293-1 = 2^2 * 67^1 * 179^1 * 1061^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 50898293)^25449146 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (2 : ZMod 50898293)^759676 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_179 hd
      subst q
      change (2 : ZMod 50898293)^284348 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1061 hd
      subst q
      change (2 : ZMod 50898293)^47972 ≠ 1
      reduce_mod_char <;> decide

theorem prime_70058861 : Nat.Prime 70058861 := by
  apply lucas_primality 70058861 (2 : ZMod 70058861)
  · change (2 : ZMod 70058861)^70058860 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 70058861-1 = 2^2 * 5^1 * 3502943^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 70058861)^35029430 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 70058861)^14011772 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3502943 hd
      subst q
      change (2 : ZMod 70058861)^20 ≠ 1
      reduce_mod_char <;> decide

theorem prime_73519751 : Nat.Prime 73519751 := by
  apply lucas_primality 73519751 (7 : ZMod 73519751)
  · change (7 : ZMod 73519751)^73519750 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 73519751-1 = 2^1 * 5^3 * 47^1 * 6257^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 73519751)^36759875 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 73519751)^14703950 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (7 : ZMod 73519751)^1564250 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6257 hd
      subst q
      change (7 : ZMod 73519751)^11750 ≠ 1
      reduce_mod_char <;> decide

theorem prime_73519757 : Nat.Prime 73519757 := by
  apply lucas_primality 73519757 (2 : ZMod 73519757)
  · change (2 : ZMod 73519757)^73519756 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 73519757-1 = 2^2 * 29^1 * 633791^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 73519757)^36759878 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 73519757)^2535164 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_633791 hd
      subst q
      change (2 : ZMod 73519757)^116 ≠ 1
      reduce_mod_char <;> decide

theorem prime_73519793 : Nat.Prime 73519793 := by
  apply lucas_primality 73519793 (3 : ZMod 73519793)
  · change (3 : ZMod 73519793)^73519792 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 73519793-1 = 2^4 * 97^1 * 127^1 * 373^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 73519793)^36759896 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
      subst q
      change (3 : ZMod 73519793)^757936 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_127 hd
      subst q
      change (3 : ZMod 73519793)^578896 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_373 hd
      subst q
      change (3 : ZMod 73519793)^197104 ≠ 1
      reduce_mod_char <;> decide

theorem prime_110278061 : Nat.Prime 110278061 := by
  apply lucas_primality 110278061 (3 : ZMod 110278061)
  · change (3 : ZMod 110278061)^110278060 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 110278061-1 = 2^2 * 5^1 * 1627^1 * 3389^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 110278061)^55139030 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 110278061)^22055612 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1627 hd
      subst q
      change (3 : ZMod 110278061)^67780 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3389 hd
      subst q
      change (3 : ZMod 110278061)^32540 ≠ 1
      reduce_mod_char <;> decide

theorem prime_162902797 : Nat.Prime 162902797 := by
  apply lucas_primality 162902797 (2 : ZMod 162902797)
  · change (2 : ZMod 162902797)^162902796 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 162902797-1 = 2^2 * 3^1 * 7^1 * 307^1 * 6317^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 162902797)^81451398 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 162902797)^54300932 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 162902797)^23271828 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_307 hd
      subst q
      change (2 : ZMod 162902797)^530628 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6317 hd
      subst q
      change (2 : ZMod 162902797)^25788 ≠ 1
      reduce_mod_char <;> decide

theorem prime_202245377 : Nat.Prime 202245377 := by
  apply lucas_primality 202245377 (3 : ZMod 202245377)
  · change (3 : ZMod 202245377)^202245376 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 202245377-1 = 2^8 * 790021^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 202245377)^101122688 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_790021 hd
      subst q
      change (3 : ZMod 202245377)^256 ≠ 1
      reduce_mod_char <;> decide

theorem prime_220559369 : Nat.Prime 220559369 := by
  apply lucas_primality 220559369 (3 : ZMod 220559369)
  · change (3 : ZMod 220559369)^220559368 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 220559369-1 = 2^3 * 37^1 * 745133^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 220559369)^110279684 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (3 : ZMod 220559369)^5961064 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_745133 hd
      subst q
      change (3 : ZMod 220559369)^296 ≠ 1
      reduce_mod_char <;> decide

theorem prime_283571819 : Nat.Prime 283571819 := by
  apply lucas_primality 283571819 (2 : ZMod 283571819)
  · change (2 : ZMod 283571819)^283571818 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 283571819-1 = 2^1 * 31^1 * 59^1 * 77521^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 283571819)^141785909 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (2 : ZMod 283571819)^9147478 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (2 : ZMod 283571819)^4806302 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_77521 hd
      subst q
      change (2 : ZMod 283571819)^3658 ≠ 1
      reduce_mod_char <;> decide

theorem prime_415465331 : Nat.Prime 415465331 := by
  apply lucas_primality 415465331 (2 : ZMod 415465331)
  · change (2 : ZMod 415465331)^415465330 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 415465331-1 = 2^1 * 5^1 * 7^1 * 23^1 * 211^1 * 1223^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 415465331)^207732665 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 415465331)^83093066 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 415465331)^59352190 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 415465331)^18063710 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_211 hd
      subst q
      change (2 : ZMod 415465331)^1969030 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1223 hd
      subst q
      change (2 : ZMod 415465331)^339710 ≠ 1
      reduce_mod_char <;> decide

theorem prime_425357341 : Nat.Prime 425357341 := by
  apply lucas_primality 425357341 (2 : ZMod 425357341)
  · change (2 : ZMod 425357341)^425357340 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 425357341-1 = 2^2 * 3^1 * 5^1 * 17^1 * 417017^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 425357341)^212678670 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 425357341)^141785780 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 425357341)^85071468 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 425357341)^25021020 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_417017 hd
      subst q
      change (2 : ZMod 425357341)^1020 ≠ 1
      reduce_mod_char <;> decide

theorem prime_661667021 : Nat.Prime 661667021 := by
  apply lucas_primality 661667021 (3 : ZMod 661667021)
  · change (3 : ZMod 661667021)^661667020 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 661667021-1 = 2^2 * 5^1 * 7^1 * 19^1 * 41^1 * 6067^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 661667021)^330833510 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 661667021)^132333404 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 661667021)^94523860 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 661667021)^34824580 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (3 : ZMod 661667021)^16138220 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6067 hd
      subst q
      change (3 : ZMod 661667021)^109060 ≠ 1
      reduce_mod_char <;> decide

theorem prime_661667579 : Nat.Prime 661667579 := by
  apply lucas_primality 661667579 (2 : ZMod 661667579)
  · change (2 : ZMod 661667579)^661667578 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 661667579-1 = 2^1 * 11^1 * 13^1 * 149^1 * 15527^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 661667579)^330833789 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 661667579)^60151598 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 661667579)^50897506 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_149 hd
      subst q
      change (2 : ZMod 661667579)^4440722 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_15527 hd
      subst q
      change (2 : ZMod 661667579)^42614 ≠ 1
      reduce_mod_char <;> decide

theorem prime_661668367 : Nat.Prime 661668367 := by
  apply lucas_primality 661668367 (3 : ZMod 661668367)
  · change (3 : ZMod 661668367)^661668366 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 661668367-1 = 2^1 * 3^1 * 110278061^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 661668367)^330834183 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 661668367)^220556122 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_110278061 hd
      subst q
      change (3 : ZMod 661668367)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_661677761 : Nat.Prime 661677761 := by
  apply lucas_primality 661677761 (7 : ZMod 661677761)
  · change (7 : ZMod 661677761)^661677760 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 661677761-1 = 2^6 * 5^1 * 227^1 * 9109^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 661677761)^330838880 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 661677761)^132335552 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_227 hd
      subst q
      change (7 : ZMod 661677761)^2914880 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9109 hd
      subst q
      change (7 : ZMod 661677761)^72640 ≠ 1
      reduce_mod_char <;> decide

theorem prime_812045833 : Nat.Prime 812045833 := by
  apply lucas_primality 812045833 (5 : ZMod 812045833)
  · change (5 : ZMod 812045833)^812045832 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 812045833-1 = 2^3 * 3^1 * 13^1 * 2602711^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 812045833)^406022916 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 812045833)^270681944 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 812045833)^62465064 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2602711 hd
      subst q
      change (5 : ZMod 812045833)^312 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1339875503 : Nat.Prime 1339875503 := by
  apply lucas_primality 1339875503 (5 : ZMod 1339875503)
  · change (5 : ZMod 1339875503)^1339875502 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1339875503-1 = 2^1 * 7^2 * 17^1 * 179^1 * 4493^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1339875503)^669937751 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 1339875503)^191410786 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 1339875503)^78816206 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_179 hd
      subst q
      change (5 : ZMod 1339875503)^7485338 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4493 hd
      subst q
      change (5 : ZMod 1339875503)^298214 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1591931293 : Nat.Prime 1591931293 := by
  apply lucas_primality 1591931293 (2 : ZMod 1591931293)
  · change (2 : ZMod 1591931293)^1591931292 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1591931293-1 = 2^2 * 3^1 * 7^1 * 23^1 * 823981^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1591931293)^795965646 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 1591931293)^530643764 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 1591931293)^227418756 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 1591931293)^69214404 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_823981 hd
      subst q
      change (2 : ZMod 1591931293)^1932 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1985000929 : Nat.Prime 1985000929 := by
  apply lucas_primality 1985000929 (11 : ZMod 1985000929)
  · change (11 : ZMod 1985000929)^1985000928 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1985000929-1 = 2^5 * 3^1 * 31^1 * 313^1 * 2131^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 1985000929)^992500464 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 1985000929)^661666976 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (11 : ZMod 1985000929)^64032288 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_313 hd
      subst q
      change (11 : ZMod 1985000929)^6341856 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2131 hd
      subst q
      change (11 : ZMod 1985000929)^931488 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1985001013 : Nat.Prime 1985001013 := by
  apply lucas_primality 1985001013 (2 : ZMod 1985001013)
  · change (2 : ZMod 1985001013)^1985001012 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1985001013-1 = 2^2 * 3^3 * 37^1 * 496747^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1985001013)^992500506 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 1985001013)^661667004 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 1985001013)^53648676 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_496747 hd
      subst q
      change (2 : ZMod 1985001013)^3996 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1985001917 : Nat.Prime 1985001917 := by
  apply lucas_primality 1985001917 (2 : ZMod 1985001917)
  · change (2 : ZMod 1985001917)^1985001916 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1985001917-1 = 2^2 * 199^1 * 2493721^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1985001917)^992500958 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_199 hd
      subst q
      change (2 : ZMod 1985001917)^9974884 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2493721 hd
      subst q
      change (2 : ZMod 1985001917)^796 ≠ 1
      reduce_mod_char <;> decide

theorem prime_2473616317 : Nat.Prime 2473616317 := by
  apply lucas_primality 2473616317 (2 : ZMod 2473616317)
  · change (2 : ZMod 2473616317)^2473616316 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2473616317-1 = 2^2 * 3^1 * 197^1 * 1046369^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2473616317)^1236808158 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 2473616317)^824538772 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_197 hd
      subst q
      change (2 : ZMod 2473616317)^12556428 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1046369 hd
      subst q
      change (2 : ZMod 2473616317)^2364 ≠ 1
      reduce_mod_char <;> decide

theorem prime_3573001669 : Nat.Prime 3573001669 := by
  apply lucas_primality 3573001669 (2 : ZMod 3573001669)
  · change (2 : ZMod 3573001669)^3573001668 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3573001669-1 = 2^2 * 3^1 * 271^1 * 1098709^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 3573001669)^1786500834 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 3573001669)^1191000556 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_271 hd
      subst q
      change (2 : ZMod 3573001669)^13184508 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1098709 hd
      subst q
      change (2 : ZMod 3573001669)^3252 ≠ 1
      reduce_mod_char <;> decide

theorem prime_4872274999 : Nat.Prime 4872274999 := by
  apply lucas_primality 4872274999 (3 : ZMod 4872274999)
  · change (3 : ZMod 4872274999)^4872274998 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4872274999-1 = 2^1 * 3^1 * 812045833^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 4872274999)^2436137499 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 4872274999)^1624091666 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_812045833 hd
      subst q
      change (3 : ZMod 4872274999)^6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_5955002773 : Nat.Prime 5955002773 := by
  apply lucas_primality 5955002773 (13 : ZMod 5955002773)
  · change (13 : ZMod 5955002773)^5955002772 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5955002773-1 = 2^2 * 3^1 * 23^1 * 21576097^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 5955002773)^2977501386 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (13 : ZMod 5955002773)^1985000924 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (13 : ZMod 5955002773)^258913164 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_21576097 hd
      subst q
      change (13 : ZMod 5955002773)^276 ≠ 1
      reduce_mod_char <;> decide

theorem prime_5955002903 : Nat.Prime 5955002903 := by
  apply lucas_primality 5955002903 (5 : ZMod 5955002903)
  · change (5 : ZMod 5955002903)^5955002902 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5955002903-1 = 2^1 * 2017^1 * 1476203^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 5955002903)^2977501451 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2017 hd
      subst q
      change (5 : ZMod 5955002903)^2952406 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1476203 hd
      subst q
      change (5 : ZMod 5955002903)^4034 ≠ 1
      reduce_mod_char <;> decide

theorem prime_5955003077 : Nat.Prime 5955003077 := by
  apply lucas_primality 5955003077 (2 : ZMod 5955003077)
  · change (2 : ZMod 5955003077)^5955003076 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5955003077-1 = 2^2 * 11^1 * 127^1 * 1065677^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 5955003077)^2977501538 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 5955003077)^541363916 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_127 hd
      subst q
      change (2 : ZMod 5955003077)^46889788 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1065677 hd
      subst q
      change (2 : ZMod 5955003077)^5588 ≠ 1
      reduce_mod_char <;> decide

theorem prime_17865008323 : Nat.Prime 17865008323 := by
  apply lucas_primality 17865008323 (2 : ZMod 17865008323)
  · change (2 : ZMod 17865008323)^17865008322 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 17865008323-1 = 2^1 * 3^1 * 7^1 * 425357341^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 17865008323)^8932504161 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 17865008323)^5955002774 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 17865008323)^2552144046 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_425357341 hd
      subst q
      change (2 : ZMod 17865008323)^42 ≠ 1
      reduce_mod_char <;> decide

theorem prime_17865008333 : Nat.Prime 17865008333 := by
  apply lucas_primality 17865008333 (2 : ZMod 17865008333)
  · change (2 : ZMod 17865008333)^17865008332 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 17865008333-1 = 2^2 * 251^1 * 17793833^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 17865008333)^8932504166 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_251 hd
      subst q
      change (2 : ZMod 17865008333)^71175332 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17793833 hd
      subst q
      change (2 : ZMod 17865008333)^1004 ≠ 1
      reduce_mod_char <;> decide

theorem prime_53595020201 : Nat.Prime 53595020201 := by
  apply lucas_primality 53595020201 (3 : ZMod 53595020201)
  · change (3 : ZMod 53595020201)^53595020200 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 53595020201-1 = 2^3 * 5^2 * 191^1 * 659^1 * 2129^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 53595020201)^26797510100 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 53595020201)^10719004040 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_191 hd
      subst q
      change (3 : ZMod 53595020201)^280602200 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_659 hd
      subst q
      change (3 : ZMod 53595020201)^81327800 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2129 hd
      subst q
      change (3 : ZMod 53595020201)^25173800 ≠ 1
      reduce_mod_char <;> decide

theorem prime_160785060361 : Nat.Prime 160785060361 := by
  apply lucas_primality 160785060361 (19 : ZMod 160785060361)
  · change (19 : ZMod 160785060361)^160785060360 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 160785060361-1 = 2^3 * 3^1 * 5^1 * 1339875503^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (19 : ZMod 160785060361)^80392530180 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (19 : ZMod 160785060361)^53595020120 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (19 : ZMod 160785060361)^32157012072 ≠ 1
      reduce_mod_char <;> decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1339875503 hd
      subst q
      change (19 : ZMod 160785060361)^120 ≠ 1
      reduce_mod_char <;> decide

theorem state_0 : a 1 = 1 ∧ Prefix 1 := by
  refine ⟨rfl, ?_⟩
  intro n hn hn1 hz
  have he : n = 1 := by omega
  subst n
  norm_num [a] at hz

theorem state_1 : a 2 = 0 ∧ Prefix 2 := by
  apply advance_stretch 1 1 1 (by decide) state_0.1 state_0.2 (by decide)
  · intro q hq hd
    change q ∣ 5 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp hd
    subst q
    decide
  · intro _
    exact prime_5

theorem state_2 : a 3 = 5 ∧ Prefix 3 := by
  exact advance_once 2 0 5 (by decide) state_1.1 state_1.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_3 : a 8 = 0 ∧ Prefix 8 := by
  apply advance_stretch 3 5 5 (by decide) state_2.1 state_2.2 (by decide)
  · intro q hq hd
    change q ∣ 17 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_17).mp hd
    subst q
    decide
  · intro _
    exact prime_17

theorem state_4 : a 9 = 17 ∧ Prefix 9 := by
  exact advance_once 8 0 17 (by decide) state_3.1 state_3.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_5 : a 26 = 0 ∧ Prefix 26 := by
  apply advance_stretch 9 17 17 (by decide) state_4.1 state_4.2 (by decide)
  · intro q hq hd
    change q ∣ 53 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_53).mp hd
    subst q
    decide
  · intro _
    exact prime_53

theorem state_6 : a 27 = 53 ∧ Prefix 27 := by
  exact advance_once 26 0 53 (by decide) state_5.1 state_5.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_7 : a 31 = 49 ∧ Prefix 31 := by
  apply advance_stretch 27 53 4 (by decide) state_6.1 state_6.2 (by decide)
  · intro q hq hd
    change q ∣ 161 at hd
    have he : 161 = 7^1 * 23^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_8 : a 32 = 42 ∧ Prefix 32 := by
  exact advance_once 31 49 42 (by decide) state_7.1 state_7.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_9 : a 74 = 0 ∧ Prefix 74 := by
  apply advance_stretch 32 42 42 (by decide) state_8.1 state_8.2 (by decide)
  · intro q hq hd
    change q ∣ 149 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_149).mp hd
    subst q
    decide
  · intro _
    exact prime_149

theorem state_10 : a 75 = 149 ∧ Prefix 75 := by
  exact advance_once 74 0 149 (by decide) state_9.1 state_9.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_11 : a 224 = 0 ∧ Prefix 224 := by
  apply advance_stretch 75 149 149 (by decide) state_10.1 state_10.2 (by decide)
  · intro q hq hd
    change q ∣ 449 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_449).mp hd
    subst q
    decide
  · intro _
    exact prime_449

theorem state_12 : a 225 = 449 ∧ Prefix 225 := by
  exact advance_once 224 0 449 (by decide) state_11.1 state_11.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_13 : a 237 = 437 ∧ Prefix 237 := by
  apply advance_stretch 225 449 12 (by decide) state_12.1 state_12.2 (by decide)
  · intro q hq hd
    change q ∣ 1349 at hd
    have he : 1349 = 19^1 * 71^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_14 : a 238 = 418 ∧ Prefix 238 := by
  exact advance_once 237 437 418 (by decide) state_13.1 state_13.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_15 : a 240 = 416 ∧ Prefix 240 := by
  apply advance_stretch 238 418 2 (by decide) state_14.1 state_14.2 (by decide)
  · intro q hq hd
    change q ∣ 1313 at hd
    have he : 1313 = 13^1 * 101^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_16 : a 241 = 403 ∧ Prefix 241 := by
  exact advance_once 240 416 403 (by decide) state_15.1 state_15.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_17 : a 644 = 0 ∧ Prefix 644 := by
  apply advance_stretch 241 403 403 (by decide) state_16.1 state_16.2 (by decide)
  · intro q hq hd
    change q ∣ 1289 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1289).mp hd
    subst q
    decide
  · intro _
    exact prime_1289

theorem state_18 : a 645 = 1289 ∧ Prefix 645 := by
  exact advance_once 644 0 1289 (by decide) state_17.1 state_17.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_19 : a 662 = 1272 ∧ Prefix 662 := by
  apply advance_stretch 645 1289 17 (by decide) state_18.1 state_18.2 (by decide)
  · intro q hq hd
    change q ∣ 3869 at hd
    have he : 3869 = 53^1 * 73^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_20 : a 663 = 1219 ∧ Prefix 663 := by
  exact advance_once 662 1272 1219 (by decide) state_19.1 state_19.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_21 : a 664 = 1218 ∧ Prefix 664 := by
  apply advance_stretch 663 1219 1 (by decide) state_20.1 state_20.2 (by decide)
  · intro q hq hd
    change q ∣ 3765 at hd
    have he : 3765 = 3^1 * 5^1 * 251^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_251 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_22 : a 665 = 1215 ∧ Prefix 665 := by
  exact advance_once 664 1218 1215 (by decide) state_21.1 state_21.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_23 : a 1880 = 0 ∧ Prefix 1880 := by
  apply advance_stretch 665 1215 1215 (by decide) state_22.1 state_22.2 (by decide)
  · intro q hq hd
    change q ∣ 3761 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_3761).mp hd
    subst q
    decide
  · intro _
    exact prime_3761

theorem state_24 : a 1881 = 3761 ∧ Prefix 1881 := by
  exact advance_once 1880 0 3761 (by decide) state_23.1 state_23.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_25 : a 1882 = 3760 ∧ Prefix 1882 := by
  apply advance_stretch 1881 3761 1 (by decide) state_24.1 state_24.2 (by decide)
  · intro q hq hd
    change q ∣ 11285 at hd
    have he : 11285 = 5^1 * 37^1 * 61^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_26 : a 1883 = 3755 ∧ Prefix 1883 := by
  exact advance_once 1882 3760 3755 (by decide) state_25.1 state_25.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_27 : a 1885 = 3753 ∧ Prefix 1885 := by
  apply advance_stretch 1883 3755 2 (by decide) state_26.1 state_26.2 (by decide)
  · intro q hq hd
    change q ∣ 11277 at hd
    have he : 11277 = 3^2 * 7^1 * 179^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_179 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_28 : a 1886 = 3744 ∧ Prefix 1886 := by
  exact advance_once 1885 3753 3744 (by decide) state_27.1 state_27.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_29 : a 5630 = 0 ∧ Prefix 5630 := by
  apply advance_stretch 1886 3744 3744 (by decide) state_28.1 state_28.2 (by decide)
  · intro q hq hd
    change q ∣ 11261 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_11261).mp hd
    subst q
    decide
  · intro _
    exact prime_11261

theorem state_30 : a 5631 = 11261 ∧ Prefix 5631 := by
  exact advance_once 5630 0 11261 (by decide) state_29.1 state_29.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_31 : a 5632 = 11260 ∧ Prefix 5632 := by
  apply advance_stretch 5631 11261 1 (by decide) state_30.1 state_30.2 (by decide)
  · intro q hq hd
    change q ∣ 33785 at hd
    have he : 33785 = 5^1 * 29^1 * 233^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_233 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_32 : a 5633 = 11255 ∧ Prefix 5633 := by
  exact advance_once 5632 11260 11255 (by decide) state_31.1 state_31.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_33 : a 5635 = 11253 ∧ Prefix 5635 := by
  apply advance_stretch 5633 11255 2 (by decide) state_32.1 state_32.2 (by decide)
  · intro q hq hd
    change q ∣ 33777 at hd
    have he : 33777 = 3^5 * 139^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_139 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_34 : a 5636 = 11250 ∧ Prefix 5636 := by
  exact advance_once 5635 11253 11250 (by decide) state_33.1 state_33.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_35 : a 16886 = 0 ∧ Prefix 16886 := by
  apply advance_stretch 5636 11250 11250 (by decide) state_34.1 state_34.2 (by decide)
  · intro q hq hd
    change q ∣ 33773 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_33773).mp hd
    subst q
    decide
  · intro _
    exact prime_33773

theorem state_36 : a 16887 = 33773 ∧ Prefix 16887 := by
  exact advance_once 16886 0 33773 (by decide) state_35.1 state_35.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_37 : a 16890 = 33770 ∧ Prefix 16890 := by
  apply advance_stretch 16887 33773 3 (by decide) state_36.1 state_36.2 (by decide)
  · intro q hq hd
    change q ∣ 101321 at hd
    have he : 101321 = 11^1 * 61^1 * 151^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_151 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_38 : a 16891 = 33759 ∧ Prefix 16891 := by
  exact advance_once 16890 33770 33759 (by decide) state_37.1 state_37.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_39 : a 16892 = 33756 ∧ Prefix 16892 := by
  exact advance_once 16891 33759 33756 (by decide) state_38.1 state_38.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_40 : a 16893 = 33727 ∧ Prefix 16893 := by
  exact advance_once 16892 33756 33727 (by decide) state_39.1 state_39.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_41 : a 16894 = 33726 ∧ Prefix 16894 := by
  apply advance_stretch 16893 33727 1 (by decide) state_40.1 state_40.2 (by decide)
  · intro q hq hd
    change q ∣ 101241 at hd
    have he : 101241 = 3^2 * 7^1 * 1607^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1607 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_42 : a 16895 = 33705 ∧ Prefix 16895 := by
  exact advance_once 16894 33726 33705 (by decide) state_41.1 state_41.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_43 : a 16906 = 33694 ∧ Prefix 16906 := by
  apply advance_stretch 16895 33705 11 (by decide) state_42.1 state_42.2 (by decide)
  · intro q hq hd
    change q ∣ 101201 at hd
    have he : 101201 = 17^1 * 5953^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5953 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_44 : a 16907 = 33677 ∧ Prefix 16907 := by
  exact advance_once 16906 33694 33677 (by decide) state_43.1 state_43.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_45 : a 16909 = 33675 ∧ Prefix 16909 := by
  apply advance_stretch 16907 33677 2 (by decide) state_44.1 state_44.2 (by decide)
  · intro q hq hd
    change q ∣ 101169 at hd
    have he : 101169 = 3^4 * 1249^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1249 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_46 : a 16910 = 33672 ∧ Prefix 16910 := by
  exact advance_once 16909 33675 33672 (by decide) state_45.1 state_45.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_47 : a 16912 = 33670 ∧ Prefix 16912 := by
  apply advance_stretch 16910 33672 2 (by decide) state_46.1 state_46.2 (by decide)
  · intro q hq hd
    change q ∣ 101165 at hd
    have he : 101165 = 5^1 * 20233^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_20233 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_48 : a 16913 = 33665 ∧ Prefix 16913 := by
  exact advance_once 16912 33670 33665 (by decide) state_47.1 state_47.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_49 : a 16915 = 33663 ∧ Prefix 16915 := by
  apply advance_stretch 16913 33665 2 (by decide) state_48.1 state_48.2 (by decide)
  · intro q hq hd
    change q ∣ 101157 at hd
    have he : 101157 = 3^1 * 7^1 * 4817^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4817 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_50 : a 16916 = 33642 ∧ Prefix 16916 := by
  exact advance_once 16915 33663 33642 (by decide) state_49.1 state_49.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_51 : a 50558 = 0 ∧ Prefix 50558 := by
  apply advance_stretch 16916 33642 33642 (by decide) state_50.1 state_50.2 (by decide)
  · intro q hq hd
    change q ∣ 101117 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_101117).mp hd
    subst q
    decide
  · intro _
    exact prime_101117

theorem state_52 : a 50559 = 101117 ∧ Prefix 50559 := by
  exact advance_once 50558 0 101117 (by decide) state_51.1 state_51.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_53 : a 50599 = 101077 ∧ Prefix 50599 := by
  apply advance_stretch 50559 101117 40 (by decide) state_52.1 state_52.2 (by decide)
  · intro q hq hd
    change q ∣ 303353 at hd
    have he : 303353 = 61^1 * 4973^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4973 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_54 : a 50600 = 101016 ∧ Prefix 50600 := by
  exact advance_once 50599 101077 101016 (by decide) state_53.1 state_53.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_55 : a 50606 = 101010 ∧ Prefix 50606 := by
  apply advance_stretch 50600 101016 6 (by decide) state_54.1 state_54.2 (by decide)
  · intro q hq hd
    change q ∣ 303233 at hd
    have he : 303233 = 7^1 * 43319^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43319 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_56 : a 50607 = 101003 ∧ Prefix 50607 := by
  exact advance_once 50606 101010 101003 (by decide) state_55.1 state_55.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_57 : a 50625 = 100985 ∧ Prefix 50625 := by
  apply advance_stretch 50607 101003 18 (by decide) state_56.1 state_56.2 (by decide)
  · intro q hq hd
    change q ∣ 303221 at hd
    have he : 303221 = 19^1 * 15959^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_15959 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_58 : a 50626 = 100966 ∧ Prefix 50626 := by
  exact advance_once 50625 100985 100966 (by decide) state_57.1 state_57.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_59 : a 50627 = 100965 ∧ Prefix 50627 := by
  apply advance_stretch 50626 100966 1 (by decide) state_58.1 state_58.2 (by decide)
  · intro q hq hd
    change q ∣ 303185 at hd
    have he : 303185 = 5^1 * 60637^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_60637 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_60 : a 50628 = 100960 ∧ Prefix 50628 := by
  exact advance_once 50627 100965 100960 (by decide) state_59.1 state_59.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_61 : a 50629 = 100959 ∧ Prefix 50629 := by
  apply advance_stretch 50628 100960 1 (by decide) state_60.1 state_60.2 (by decide)
  · intro q hq hd
    change q ∣ 303177 at hd
    have he : 303177 = 3^1 * 7^1 * 14437^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_14437 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_62 : a 50630 = 100956 ∧ Prefix 50630 := by
  exact advance_once 50629 100959 100956 (by decide) state_61.1 state_61.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_63 : a 50641 = 100945 ∧ Prefix 50641 := by
  apply advance_stretch 50630 100956 11 (by decide) state_62.1 state_62.2 (by decide)
  · intro q hq hd
    change q ∣ 303173 at hd
    have he : 303173 = 13^1 * 23321^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23321 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_64 : a 50642 = 100932 ∧ Prefix 50642 := by
  exact advance_once 50641 100945 100932 (by decide) state_63.1 state_63.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_65 : a 50648 = 100926 ∧ Prefix 50648 := by
  apply advance_stretch 50642 100932 6 (by decide) state_64.1 state_64.2 (by decide)
  · intro q hq hd
    change q ∣ 303149 at hd
    have he : 303149 = 7^1 * 11^1 * 31^1 * 127^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_127 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_66 : a 50649 = 100919 ∧ Prefix 50649 := by
  exact advance_once 50648 100926 100919 (by decide) state_65.1 state_65.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_67 : a 50677 = 100891 ∧ Prefix 50677 := by
  apply advance_stretch 50649 100919 28 (by decide) state_66.1 state_66.2 (by decide)
  · intro q hq hd
    change q ∣ 303137 at hd
    have he : 303137 = 29^1 * 10453^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_10453 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_68 : a 50678 = 100862 ∧ Prefix 50678 := by
  exact advance_once 50677 100891 100862 (by decide) state_67.1 state_67.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_69 : a 50680 = 100860 ∧ Prefix 50680 := by
  apply advance_stretch 50678 100862 2 (by decide) state_68.1 state_68.2 (by decide)
  · intro q hq hd
    change q ∣ 303081 at hd
    have he : 303081 = 3^1 * 101027^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101027 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_70 : a 50681 = 100857 ∧ Prefix 50681 := by
  exact advance_once 50680 100860 100857 (by decide) state_69.1 state_69.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_71 : a 50844 = 100694 ∧ Prefix 50844 := by
  apply advance_stretch 50681 100857 163 (by decide) state_70.1 state_70.2 (by decide)
  · intro q hq hd
    change q ∣ 303077 at hd
    have he : 303077 = 199^1 * 1523^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_199 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1523 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_72 : a 50845 = 100495 ∧ Prefix 50845 := by
  exact advance_once 50844 100694 100495 (by decide) state_71.1 state_71.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_73 : a 151340 = 0 ∧ Prefix 151340 := by
  apply advance_stretch 50845 100495 100495 (by decide) state_72.1 state_72.2 (by decide)
  · intro q hq hd
    change q ∣ 302681 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_302681).mp hd
    subst q
    decide
  · intro _
    exact prime_302681

theorem state_74 : a 151341 = 302681 ∧ Prefix 151341 := by
  exact advance_once 151340 0 302681 (by decide) state_73.1 state_73.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_75 : a 151342 = 302680 ∧ Prefix 151342 := by
  apply advance_stretch 151341 302681 1 (by decide) state_74.1 state_74.2 (by decide)
  · intro q hq hd
    change q ∣ 908045 at hd
    have he : 908045 = 5^1 * 181609^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_181609 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_76 : a 151343 = 302675 ∧ Prefix 151343 := by
  exact advance_once 151342 302680 302675 (by decide) state_75.1 state_75.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_77 : a 151345 = 302673 ∧ Prefix 151345 := by
  apply advance_stretch 151343 302675 2 (by decide) state_76.1 state_76.2 (by decide)
  · intro q hq hd
    change q ∣ 908037 at hd
    have he : 908037 = 3^3 * 13^2 * 199^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_199 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_78 : a 151346 = 302670 ∧ Prefix 151346 := by
  exact advance_once 151345 302673 302670 (by decide) state_77.1 state_77.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_79 : a 151350 = 302666 ∧ Prefix 151350 := by
  apply advance_stretch 151346 302670 4 (by decide) state_78.1 state_78.2 (by decide)
  · intro q hq hd
    change q ∣ 908033 at hd
    have he : 908033 = 7^1 * 129719^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_129719 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_80 : a 151351 = 302659 ∧ Prefix 151351 := by
  exact advance_once 151350 302666 302659 (by decide) state_79.1 state_79.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_81 : a 151357 = 302653 ∧ Prefix 151357 := by
  apply advance_stretch 151351 302659 6 (by decide) state_80.1 state_80.2 (by decide)
  · intro q hq hd
    change q ∣ 908021 at hd
    have he : 908021 = 17^1 * 31^1 * 1723^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1723 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_82 : a 151358 = 302622 ∧ Prefix 151358 := by
  exact advance_once 151357 302653 302622 (by decide) state_81.1 state_81.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_83 : a 151365 = 302615 ∧ Prefix 151365 := by
  apply advance_stretch 151358 302622 7 (by decide) state_82.1 state_82.2 (by decide)
  · intro q hq hd
    change q ∣ 907961 at hd
    have he : 907961 = 29^1 * 131^1 * 239^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_239 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_84 : a 151366 = 302586 ∧ Prefix 151366 := by
  exact advance_once 151365 302615 302586 (by decide) state_83.1 state_83.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_85 : a 151367 = 302583 ∧ Prefix 151367 := by
  exact advance_once 151366 302586 302583 (by decide) state_84.1 state_84.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_86 : a 151438 = 302512 ∧ Prefix 151438 := by
  apply advance_stretch 151367 302583 71 (by decide) state_85.1 state_85.2 (by decide)
  · intro q hq hd
    change q ∣ 907901 at hd
    have he : 907901 = 73^1 * 12437^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_12437 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_87 : a 151439 = 302439 ∧ Prefix 151439 := by
  exact advance_once 151438 302512 302439 (by decide) state_86.1 state_86.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_88 : a 453878 = 0 ∧ Prefix 453878 := by
  apply advance_stretch 151439 302439 302439 (by decide) state_87.1 state_87.2 (by decide)
  · intro q hq hd
    change q ∣ 907757 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_907757).mp hd
    subst q
    decide
  · intro _
    exact prime_907757

theorem state_89 : a 453879 = 907757 ∧ Prefix 453879 := by
  exact advance_once 453878 0 907757 (by decide) state_88.1 state_88.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_90 : a 453883 = 907753 ∧ Prefix 453883 := by
  apply advance_stretch 453879 907757 4 (by decide) state_89.1 state_89.2 (by decide)
  · intro q hq hd
    change q ∣ 2723273 at hd
    have he : 2723273 = 7^2 * 149^1 * 373^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_149 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_373 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_91 : a 453884 = 907746 ∧ Prefix 453884 := by
  exact advance_once 453883 907753 907746 (by decide) state_90.1 state_90.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_92 : a 453890 = 907740 ∧ Prefix 453890 := by
  apply advance_stretch 453884 907746 6 (by decide) state_91.1 state_91.2 (by decide)
  · intro q hq hd
    change q ∣ 2723261 at hd
    have he : 2723261 = 41^1 * 127^1 * 523^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_127 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_523 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_93 : a 453891 = 907699 ∧ Prefix 453891 := by
  exact advance_once 453890 907740 907699 (by decide) state_92.1 state_92.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_94 : a 453892 = 907698 ∧ Prefix 453892 := by
  apply advance_stretch 453891 907699 1 (by decide) state_93.1 state_93.2 (by decide)
  · intro q hq hd
    change q ∣ 2723181 at hd
    have he : 2723181 = 3^1 * 907727^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_907727 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_95 : a 453893 = 907695 ∧ Prefix 453893 := by
  exact advance_once 453892 907698 907695 (by decide) state_94.1 state_94.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_96 : a 453894 = 907672 ∧ Prefix 453894 := by
  exact advance_once 453893 907695 907672 (by decide) state_95.1 state_95.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_97 : a 453895 = 907671 ∧ Prefix 453895 := by
  apply advance_stretch 453894 907672 1 (by decide) state_96.1 state_96.2 (by decide)
  · intro q hq hd
    change q ∣ 2723133 at hd
    have he : 2723133 = 3^1 * 7^1 * 31^1 * 47^1 * 89^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_98 : a 453896 = 907668 ∧ Prefix 453896 := by
  exact advance_once 453895 907671 907668 (by decide) state_97.1 state_97.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_99 : a 453922 = 907642 ∧ Prefix 453922 := by
  apply advance_stretch 453896 907668 26 (by decide) state_98.1 state_98.2 (by decide)
  · intro q hq hd
    change q ∣ 2723129 at hd
    have he : 2723129 = 29^1 * 93901^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_93901 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_100 : a 453923 = 907613 ∧ Prefix 453923 := by
  exact advance_once 453922 907642 907613 (by decide) state_99.1 state_99.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_101 : a 453925 = 907611 ∧ Prefix 453925 := by
  apply advance_stretch 453923 907613 2 (by decide) state_100.1 state_100.2 (by decide)
  · intro q hq hd
    change q ∣ 2723073 at hd
    have he : 2723073 = 3^1 * 907691^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_907691 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_102 : a 453926 = 907608 ∧ Prefix 453926 := by
  exact advance_once 453925 907611 907608 (by decide) state_101.1 state_101.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_103 : a 1361534 = 0 ∧ Prefix 1361534 := by
  apply advance_stretch 453926 907608 907608 (by decide) state_102.1 state_102.2 (by decide)
  · intro q hq hd
    change q ∣ 2723069 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_2723069).mp hd
    subst q
    decide
  · intro _
    exact prime_2723069

theorem state_104 : a 1361535 = 2723069 ∧ Prefix 1361535 := by
  exact advance_once 1361534 0 2723069 (by decide) state_103.1 state_103.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_105 : a 1361542 = 2723062 ∧ Prefix 1361542 := by
  apply advance_stretch 1361535 2723069 7 (by decide) state_104.1 state_104.2 (by decide)
  · intro q hq hd
    change q ∣ 8169209 at hd
    have he : 8169209 = 23^1 * 41^1 * 8663^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_8663 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_106 : a 1361543 = 2723039 ∧ Prefix 1361543 := by
  exact advance_once 1361542 2723062 2723039 (by decide) state_105.1 state_105.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_107 : a 1361545 = 2723037 ∧ Prefix 1361545 := by
  apply advance_stretch 1361543 2723039 2 (by decide) state_106.1 state_106.2 (by decide)
  · intro q hq hd
    change q ∣ 8169165 at hd
    have he : 8169165 = 3^2 * 5^1 * 181537^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_181537 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_108 : a 1361546 = 2723034 ∧ Prefix 1361546 := by
  exact advance_once 1361545 2723037 2723034 (by decide) state_107.1 state_107.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_109 : a 1361548 = 2723032 ∧ Prefix 1361548 := by
  apply advance_stretch 1361546 2723034 2 (by decide) state_108.1 state_108.2 (by decide)
  · intro q hq hd
    change q ∣ 8169161 at hd
    have he : 8169161 = 7^1 * 11^1 * 13^1 * 8161^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_8161 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_110 : a 1361549 = 2723019 ∧ Prefix 1361549 := by
  exact advance_once 1361548 2723032 2723019 (by decide) state_109.1 state_109.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_111 : a 4084568 = 0 ∧ Prefix 4084568 := by
  apply advance_stretch 1361549 2723019 2723019 (by decide) state_110.1 state_110.2 (by decide)
  · intro q hq hd
    change q ∣ 8169137 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_8169137).mp hd
    subst q
    decide
  · intro _
    exact prime_8169137

theorem state_112 : a 4084569 = 8169137 ∧ Prefix 4084569 := by
  exact advance_once 4084568 0 8169137 (by decide) state_111.1 state_111.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_113 : a 4084573 = 8169133 ∧ Prefix 4084573 := by
  apply advance_stretch 4084569 8169137 4 (by decide) state_112.1 state_112.2 (by decide)
  · intro q hq hd
    change q ∣ 24507413 at hd
    have he : 24507413 = 7^1 * 947^1 * 3697^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_947 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3697 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_114 : a 4084574 = 8169126 ∧ Prefix 4084574 := by
  exact advance_once 4084573 8169133 8169126 (by decide) state_113.1 state_113.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_115 : a 4084630 = 8169070 ∧ Prefix 4084630 := by
  apply advance_stretch 4084574 8169126 56 (by decide) state_114.1 state_114.2 (by decide)
  · intro q hq hd
    change q ∣ 24507401 at hd
    have he : 24507401 = 191^1 * 128311^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_191 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_128311 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_116 : a 4084631 = 8168879 ∧ Prefix 4084631 := by
  exact advance_once 4084630 8169070 8168879 (by decide) state_115.1 state_115.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_117 : a 4084633 = 8168877 ∧ Prefix 4084633 := by
  apply advance_stretch 4084631 8168879 2 (by decide) state_116.1 state_116.2 (by decide)
  · intro q hq hd
    change q ∣ 24507021 at hd
    have he : 24507021 = 3^1 * 7^1 * 11^1 * 277^1 * 383^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_277 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_383 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_118 : a 4084634 = 8168874 ∧ Prefix 4084634 := by
  exact advance_once 4084633 8168877 8168874 (by decide) state_117.1 state_117.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_119 : a 4084643 = 8168865 ∧ Prefix 4084643 := by
  apply advance_stretch 4084634 8168874 9 (by decide) state_118.1 state_118.2 (by decide)
  · intro q hq hd
    change q ∣ 24507017 at hd
    have he : 24507017 = 19^1 * 211^1 * 6113^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_211 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6113 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_120 : a 4084644 = 8168654 ∧ Prefix 4084644 := by
  exact advance_once 4084643 8168865 8168654 (by decide) state_119.1 state_119.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_121 : a 12253298 = 0 ∧ Prefix 12253298 := by
  apply advance_stretch 4084644 8168654 8168654 (by decide) state_120.1 state_120.2 (by decide)
  · intro q hq hd
    change q ∣ 24506597 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_24506597).mp hd
    subst q
    decide
  · intro _
    exact prime_24506597

theorem state_122 : a 12253299 = 24506597 ∧ Prefix 12253299 := by
  exact advance_once 12253298 0 24506597 (by decide) state_121.1 state_121.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_123 : a 36759896 = 0 ∧ Prefix 36759896 := by
  apply advance_stretch 12253299 24506597 24506597 (by decide) state_122.1 state_122.2 (by decide)
  · intro q hq hd
    change q ∣ 73519793 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_73519793).mp hd
    subst q
    decide
  · intro _
    exact prime_73519793

theorem state_124 : a 36759897 = 73519793 ∧ Prefix 36759897 := by
  exact advance_once 36759896 0 73519793 (by decide) state_123.1 state_123.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_125 : a 36759901 = 73519789 ∧ Prefix 36759901 := by
  apply advance_stretch 36759897 73519793 4 (by decide) state_124.1 state_124.2 (by decide)
  · intro q hq hd
    change q ∣ 220559381 at hd
    have he : 220559381 = 7^1 * 3167^1 * 9949^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3167 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9949 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_126 : a 36759902 = 73519782 ∧ Prefix 36759902 := by
  exact advance_once 36759901 73519789 73519782 (by decide) state_125.1 state_125.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_127 : a 110279684 = 0 ∧ Prefix 110279684 := by
  apply advance_stretch 36759902 73519782 73519782 (by decide) state_126.1 state_126.2 (by decide)
  · intro q hq hd
    change q ∣ 220559369 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_220559369).mp hd
    subst q
    decide
  · intro _
    exact prime_220559369

theorem state_128 : a 110279685 = 220559369 ∧ Prefix 110279685 := by
  exact advance_once 110279684 0 220559369 (by decide) state_127.1 state_127.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_129 : a 110279713 = 220559341 ∧ Prefix 110279713 := by
  apply advance_stretch 110279685 220559369 28 (by decide) state_128.1 state_128.2 (by decide)
  · intro q hq hd
    change q ∣ 661678109 at hd
    have he : 661678109 = 43^1 * 15387863^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_15387863 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_130 : a 110279714 = 220559298 ∧ Prefix 110279714 := by
  exact advance_once 110279713 220559341 220559298 (by decide) state_129.1 state_129.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_131 : a 110279717 = 220559295 ∧ Prefix 110279717 := by
  apply advance_stretch 110279714 220559298 3 (by decide) state_130.1 state_130.2 (by decide)
  · intro q hq hd
    change q ∣ 661678025 at hd
    have he : 661678025 = 5^2 * 26467121^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_26467121 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_132 : a 110279718 = 220559290 ∧ Prefix 110279718 := by
  exact advance_once 110279717 220559295 220559290 (by decide) state_131.1 state_131.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_133 : a 110279719 = 220559241 ∧ Prefix 110279719 := by
  exact advance_once 110279718 220559290 220559241 (by decide) state_132.1 state_132.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_134 : a 110279720 = 220559238 ∧ Prefix 110279720 := by
  exact advance_once 110279719 220559241 220559238 (by decide) state_133.1 state_133.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_135 : a 110279723 = 220559235 ∧ Prefix 110279723 := by
  apply advance_stretch 110279720 220559238 3 (by decide) state_134.1 state_134.2 (by decide)
  · intro q hq hd
    change q ∣ 661677917 at hd
    have he : 661677917 = 53^1 * 251^1 * 49739^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_251 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_49739 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_136 : a 110279724 = 220559182 ∧ Prefix 110279724 := by
  exact advance_once 110279723 220559235 220559182 (by decide) state_135.1 state_135.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_137 : a 110279725 = 220559181 ∧ Prefix 110279725 := by
  apply advance_stretch 110279724 220559182 1 (by decide) state_136.1 state_136.2 (by decide)
  · intro q hq hd
    change q ∣ 661677813 at hd
    have he : 661677813 = 3^2 * 73519757^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73519757 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_138 : a 110279726 = 220559178 ∧ Prefix 110279726 := by
  exact advance_once 110279725 220559181 220559178 (by decide) state_137.1 state_137.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_139 : a 110279734 = 220559170 ∧ Prefix 110279734 := by
  apply advance_stretch 110279726 220559178 8 (by decide) state_138.1 state_138.2 (by decide)
  · intro q hq hd
    change q ∣ 661677809 at hd
    have he : 661677809 = 13^1 * 50898293^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_50898293 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_140 : a 110279735 = 220559157 ∧ Prefix 110279735 := by
  exact advance_once 110279734 220559170 220559157 (by decide) state_139.1 state_139.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_141 : a 110279737 = 220559155 ∧ Prefix 110279737 := by
  apply advance_stretch 110279735 220559157 2 (by decide) state_140.1 state_140.2 (by decide)
  · intro q hq hd
    change q ∣ 661677785 at hd
    have he : 661677785 = 5^1 * 9433^1 * 14029^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9433 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_14029 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_142 : a 110279738 = 220559150 ∧ Prefix 110279738 := by
  exact advance_once 110279737 220559155 220559150 (by decide) state_141.1 state_141.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_143 : a 110279740 = 220559148 ∧ Prefix 110279740 := by
  apply advance_stretch 110279738 220559150 2 (by decide) state_142.1 state_142.2 (by decide)
  · intro q hq hd
    change q ∣ 661677777 at hd
    have he : 661677777 = 3^2 * 23^1 * 3196511^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3196511 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_144 : a 110279741 = 220559139 ∧ Prefix 110279741 := by
  exact advance_once 110279740 220559148 220559139 (by decide) state_143.1 state_143.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_145 : a 330838880 = 0 ∧ Prefix 330838880 := by
  apply advance_stretch 110279741 220559139 220559139 (by decide) state_144.1 state_144.2 (by decide)
  · intro q hq hd
    change q ∣ 661677761 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_661677761).mp hd
    subst q
    decide
  · intro _
    exact prime_661677761

theorem state_146 : a 330838881 = 661677761 ∧ Prefix 330838881 := by
  exact advance_once 330838880 0 661677761 (by decide) state_145.1 state_145.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_147 : a 330838882 = 661677760 ∧ Prefix 330838882 := by
  apply advance_stretch 330838881 661677761 1 (by decide) state_146.1 state_146.2 (by decide)
  · intro q hq hd
    change q ∣ 1985033285 at hd
    have he : 1985033285 = 5^1 * 23^1 * 139^1 * 124181^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_139 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_124181 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_148 : a 330838883 = 661677755 ∧ Prefix 330838883 := by
  exact advance_once 330838882 661677760 661677755 (by decide) state_147.1 state_147.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_149 : a 330838885 = 661677753 ∧ Prefix 330838885 := by
  apply advance_stretch 330838883 661677755 2 (by decide) state_148.1 state_148.2 (by decide)
  · intro q hq hd
    change q ∣ 1985033277 at hd
    have he : 1985033277 = 3^3 * 73519751^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73519751 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_150 : a 330838886 = 661677750 ∧ Prefix 330838886 := by
  exact advance_once 330838885 661677753 661677750 (by decide) state_149.1 state_149.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_151 : a 330843548 = 661673088 ∧ Prefix 330843548 := by
  apply advance_stretch 330838886 661677750 4662 (by decide) state_150.1 state_150.2 (by decide)
  · intro q hq hd
    change q ∣ 1985033273 at hd
    have he : 1985033273 = 14009^1 * 141697^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_14009 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_141697 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_152 : a 330843549 = 661659079 ∧ Prefix 330843549 := by
  exact advance_once 330843548 661673088 661659079 (by decide) state_151.1 state_151.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_153 : a 330843550 = 661659078 ∧ Prefix 330843550 := by
  apply advance_stretch 330843549 661659079 1 (by decide) state_152.1 state_152.2 (by decide)
  · intro q hq hd
    change q ∣ 1985005257 at hd
    have he : 1985005257 = 3^1 * 107^1 * 1489^1 * 4153^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_107 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1489 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4153 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_154 : a 330843551 = 661659075 ∧ Prefix 330843551 := by
  exact advance_once 330843550 661659078 661659075 (by decide) state_153.1 state_153.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_155 : a 330843552 = 661658998 ∧ Prefix 330843552 := by
  exact advance_once 330843551 661659075 661658998 (by decide) state_154.1 state_154.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_156 : a 330843553 = 661658997 ∧ Prefix 330843553 := by
  apply advance_stretch 330843552 661658998 1 (by decide) state_155.1 state_155.2 (by decide)
  · intro q hq hd
    change q ∣ 1985005101 at hd
    have he : 1985005101 = 3^1 * 661668367^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_661668367 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_157 : a 330843554 = 661658994 ∧ Prefix 330843554 := by
  exact advance_once 330843553 661658997 661658994 (by decide) state_156.1 state_156.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_158 : a 330843598 = 661658950 ∧ Prefix 330843598 := by
  apply advance_stretch 330843554 661658994 44 (by decide) state_157.1 state_157.2 (by decide)
  · intro q hq hd
    change q ∣ 1985005097 at hd
    have he : 1985005097 = 47^1 * 42234151^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_42234151 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_159 : a 330843599 = 661658903 ∧ Prefix 330843599 := by
  exact advance_once 330843598 661658950 661658903 (by decide) state_158.1 state_158.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_160 : a 330843601 = 661658901 ∧ Prefix 330843601 := by
  apply advance_stretch 330843599 661658903 2 (by decide) state_159.1 state_159.2 (by decide)
  · intro q hq hd
    change q ∣ 1985005005 at hd
    have he : 1985005005 = 3^1 * 5^1 * 6619^1 * 19993^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6619 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19993 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_161 : a 330843602 = 661658898 ∧ Prefix 330843602 := by
  exact advance_once 330843601 661658901 661658898 (by decide) state_160.1 state_160.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_162 : a 330843607 = 661658893 ∧ Prefix 330843607 := by
  apply advance_stretch 330843602 661658898 5 (by decide) state_161.1 state_161.2 (by decide)
  · intro q hq hd
    change q ∣ 1985005001 at hd
    have he : 1985005001 = 7^1 * 43^1 * 1999^1 * 3299^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1999 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3299 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_163 : a 330843608 = 661658886 ∧ Prefix 330843608 := by
  exact advance_once 330843607 661658893 661658886 (by decide) state_162.1 state_162.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_164 : a 330843609 = 661658885 ∧ Prefix 330843609 := by
  apply advance_stretch 330843608 661658886 1 (by decide) state_163.1 state_163.2 (by decide)
  · intro q hq hd
    change q ∣ 1985004989 at hd
    have he : 1985004989 = 11^1 * 31^1 * 5821129^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5821129 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_165 : a 330843610 = 661658854 ∧ Prefix 330843610 := by
  exact advance_once 330843609 661658885 661658854 (by decide) state_164.1 state_164.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_166 : a 330843699 = 661658765 ∧ Prefix 330843699 := by
  apply advance_stretch 330843610 661658854 89 (by decide) state_165.1 state_165.2 (by decide)
  · intro q hq hd
    change q ∣ 1985004929 at hd
    have he : 1985004929 = 139^1 * 14280611^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_139 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_14280611 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_167 : a 330843700 = 661658626 ∧ Prefix 330843700 := by
  exact advance_once 330843699 661658765 661658626 (by decide) state_166.1 state_166.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_168 : a 330843956 = 661658370 ∧ Prefix 330843956 := by
  apply advance_stretch 330843700 661658626 256 (by decide) state_167.1 state_167.2 (by decide)
  · intro q hq hd
    change q ∣ 1985004653 at hd
    have he : 1985004653 = 953^1 * 1301^1 * 1601^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_953 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1301 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1601 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_169 : a 330843957 = 661657417 ∧ Prefix 330843957 := by
  exact advance_once 330843956 661658370 661657417 (by decide) state_168.1 state_168.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_170 : a 330843958 = 661657416 ∧ Prefix 330843958 := by
  apply advance_stretch 330843957 661657417 1 (by decide) state_169.1 state_169.2 (by decide)
  · intro q hq hd
    change q ∣ 1985002749 at hd
    have he : 1985002749 = 3^2 * 307^1 * 718423^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_307 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_718423 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_171 : a 330843959 = 661657413 ∧ Prefix 330843959 := by
  exact advance_once 330843958 661657416 661657413 (by decide) state_170.1 state_170.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_172 : a 330843962 = 661657410 ∧ Prefix 330843962 := by
  apply advance_stretch 330843959 661657413 3 (by decide) state_171.1 state_171.2 (by decide)
  · intro q hq hd
    change q ∣ 1985002745 at hd
    have he : 1985002745 = 5^1 * 11^1 * 36090959^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_36090959 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_173 : a 330843963 = 661657405 ∧ Prefix 330843963 := by
  exact advance_once 330843962 661657410 661657405 (by decide) state_172.1 state_172.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_174 : a 330843964 = 661657404 ∧ Prefix 330843964 := by
  apply advance_stretch 330843963 661657405 1 (by decide) state_173.1 state_173.2 (by decide)
  · intro q hq hd
    change q ∣ 1985002737 at hd
    have he : 1985002737 = 3^1 * 661667579^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_661667579 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_175 : a 330843965 = 661657401 ∧ Prefix 330843965 := by
  exact advance_once 330843964 661657404 661657401 (by decide) state_174.1 state_174.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_176 : a 330843971 = 661657395 ∧ Prefix 330843971 := by
  apply advance_stretch 330843965 661657401 6 (by decide) state_175.1 state_175.2 (by decide)
  · intro q hq hd
    change q ∣ 1985002733 at hd
    have he : 1985002733 = 7^1 * 283571819^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_283571819 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_177 : a 330843972 = 661657388 ∧ Prefix 330843972 := by
  exact advance_once 330843971 661657395 661657388 (by decide) state_176.1 state_176.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_178 : a 330843974 = 661657386 ∧ Prefix 330843974 := by
  apply advance_stretch 330843972 661657388 2 (by decide) state_177.1 state_177.2 (by decide)
  · intro q hq hd
    change q ∣ 1985002721 at hd
    have he : 1985002721 = 13^1 * 2333^1 * 65449^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2333 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_65449 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_179 : a 330843975 = 661657373 ∧ Prefix 330843975 := by
  exact advance_once 330843974 661657386 661657373 (by decide) state_178.1 state_178.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_180 : a 330844264 = 661657084 ∧ Prefix 330844264 := by
  apply advance_stretch 330843975 661657373 289 (by decide) state_179.1 state_179.2 (by decide)
  · intro q hq hd
    change q ∣ 1985002697 at hd
    have he : 1985002697 = 331^1 * 863^1 * 6949^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_331 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_863 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6949 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_181 : a 330844265 = 661656753 ∧ Prefix 330844265 := by
  exact advance_once 330844264 661657084 661656753 (by decide) state_180.1 state_180.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_182 : a 330844266 = 661656752 ∧ Prefix 330844266 := by
  apply advance_stretch 330844265 661656753 1 (by decide) state_181.1 state_181.2 (by decide)
  · intro q hq hd
    change q ∣ 1985002037 at hd
    have he : 1985002037 = 61^1 * 389^1 * 83653^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_389 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83653 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_183 : a 330844267 = 661656691 ∧ Prefix 330844267 := by
  exact advance_once 330844266 661656752 661656691 (by decide) state_182.1 state_182.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_184 : a 992500958 = 0 ∧ Prefix 992500958 := by
  apply advance_stretch 330844267 661656691 661656691 (by decide) state_183.1 state_183.2 (by decide)
  · intro q hq hd
    change q ∣ 1985001917 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1985001917).mp hd
    subst q
    decide
  · intro _
    exact prime_1985001917

theorem state_185 : a 992500959 = 1985001917 ∧ Prefix 992500959 := by
  exact advance_once 992500958 0 1985001917 (by decide) state_184.1 state_184.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_186 : a 992500988 = 1985001888 ∧ Prefix 992500988 := by
  apply advance_stretch 992500959 1985001917 29 (by decide) state_185.1 state_185.2 (by decide)
  · intro q hq hd
    change q ∣ 5955005753 at hd
    have he : 5955005753 = 89^1 * 101^1 * 662477^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_662477 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_187 : a 992500989 = 1985001799 ∧ Prefix 992500989 := by
  exact advance_once 992500988 1985001888 1985001799 (by decide) state_186.1 state_186.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_188 : a 992500990 = 1985001798 ∧ Prefix 992500990 := by
  apply advance_stretch 992500989 1985001799 1 (by decide) state_187.1 state_187.2 (by decide)
  · intro q hq hd
    change q ∣ 5955005577 at hd
    have he : 5955005577 = 3^1 * 7193^1 * 275963^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7193 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_275963 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_189 : a 992500991 = 1985001795 ∧ Prefix 992500991 := by
  exact advance_once 992500990 1985001798 1985001795 (by decide) state_188.1 state_188.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_190 : a 992500998 = 1985001788 ∧ Prefix 992500998 := by
  apply advance_stretch 992500991 1985001795 7 (by decide) state_189.1 state_189.2 (by decide)
  · intro q hq hd
    change q ∣ 5955005573 at hd
    have he : 5955005573 = 11^1 * 151^2 * 23743^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_151 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23743 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_191 : a 992500999 = 1985001777 ∧ Prefix 992500999 := by
  exact advance_once 992500998 1985001788 1985001777 (by decide) state_190.1 state_190.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_192 : a 992501000 = 1985001774 ∧ Prefix 992501000 := by
  exact advance_once 992500999 1985001777 1985001774 (by decide) state_191.1 state_191.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_193 : a 992501057 = 1985001717 ∧ Prefix 992501057 := by
  apply advance_stretch 992501000 1985001774 57 (by decide) state_192.1 state_192.2 (by decide)
  · intro q hq hd
    change q ∣ 5955005549 at hd
    have he : 5955005549 = 199^1 * 907^1 * 32993^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_199 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_907 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_32993 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_194 : a 992501058 = 1985001518 ∧ Prefix 992501058 := by
  exact advance_once 992501057 1985001717 1985001518 (by decide) state_193.1 state_193.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_195 : a 992501186 = 1985001390 ∧ Prefix 992501186 := by
  apply advance_stretch 992501058 1985001518 128 (by decide) state_194.1 state_194.2 (by decide)
  · intro q hq hd
    change q ∣ 5955005153 at hd
    have he : 5955005153 = 983^1 * 6057991^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_983 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6057991 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_196 : a 992501187 = 1985000407 ∧ Prefix 992501187 := by
  exact advance_once 992501186 1985001390 1985000407 (by decide) state_195.1 state_195.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_197 : a 992501188 = 1985000406 ∧ Prefix 992501188 := by
  apply advance_stretch 992501187 1985000407 1 (by decide) state_196.1 state_196.2 (by decide)
  · intro q hq hd
    change q ∣ 5955003189 at hd
    have he : 5955003189 = 3^2 * 661667021^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_661667021 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_198 : a 992501189 = 1985000403 ∧ Prefix 992501189 := by
  exact advance_once 992501188 1985000406 1985000403 (by decide) state_197.1 state_197.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_199 : a 992501192 = 1985000400 ∧ Prefix 992501192 := by
  apply advance_stretch 992501189 1985000403 3 (by decide) state_198.1 state_198.2 (by decide)
  · intro q hq hd
    change q ∣ 5955003185 at hd
    have he : 5955003185 = 5^1 * 17^1 * 70058861^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_70058861 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_200 : a 992501193 = 1985000395 ∧ Prefix 992501193 := by
  exact advance_once 992501192 1985000400 1985000395 (by decide) state_199.1 state_199.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_201 : a 992501194 = 1985000394 ∧ Prefix 992501194 := by
  apply advance_stretch 992501193 1985000395 1 (by decide) state_200.1 state_200.2 (by decide)
  · intro q hq hd
    change q ∣ 5955003177 at hd
    have he : 5955003177 = 3^1 * 7481^1 * 265339^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7481 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_265339 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_202 : a 992501195 = 1985000391 ∧ Prefix 992501195 := by
  exact advance_once 992501194 1985000394 1985000391 (by decide) state_201.1 state_201.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_203 : a 992501198 = 1985000388 ∧ Prefix 992501198 := by
  apply advance_stretch 992501195 1985000391 3 (by decide) state_202.1 state_202.2 (by decide)
  · intro q hq hd
    change q ∣ 5955003173 at hd
    have he : 5955003173 = 7^2 * 29^1 * 79^1 * 53047^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53047 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_204 : a 992501199 = 1985000339 ∧ Prefix 992501199 := by
  exact advance_once 992501198 1985000388 1985000339 (by decide) state_203.1 state_203.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_205 : a 2977501538 = 0 ∧ Prefix 2977501538 := by
  apply advance_stretch 992501199 1985000339 1985000339 (by decide) state_204.1 state_204.2 (by decide)
  · intro q hq hd
    change q ∣ 5955003077 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_5955003077).mp hd
    subst q
    decide
  · intro _
    exact prime_5955003077

theorem state_206 : a 2977501539 = 5955003077 ∧ Prefix 2977501539 := by
  exact advance_once 2977501538 0 5955003077 (by decide) state_205.1 state_205.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_207 : a 2977501567 = 5955003049 ∧ Prefix 2977501567 := by
  apply advance_stretch 2977501539 5955003077 28 (by decide) state_206.1 state_206.2 (by decide)
  · intro q hq hd
    change q ∣ 17865009233 at hd
    have he : 17865009233 = 43^1 * 415465331^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_415465331 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_208 : a 2977501568 = 5955003006 ∧ Prefix 2977501568 := by
  exact advance_once 2977501567 5955003049 5955003006 (by decide) state_207.1 state_207.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_209 : a 2977501572 = 5955003002 ∧ Prefix 2977501572 := by
  apply advance_stretch 2977501568 5955003006 4 (by decide) state_208.1 state_208.2 (by decide)
  · intro q hq hd
    change q ∣ 17865009149 at hd
    have he : 17865009149 = 13^1 * 30181^1 * 45533^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_30181 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_45533 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_210 : a 2977501573 = 5955002989 ∧ Prefix 2977501573 := by
  exact advance_once 2977501572 5955003002 5955002989 (by decide) state_209.1 state_209.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_211 : a 2977501577 = 5955002985 ∧ Prefix 2977501577 := by
  apply advance_stretch 2977501573 5955002989 4 (by decide) state_210.1 state_210.2 (by decide)
  · intro q hq hd
    change q ∣ 17865009125 at hd
    have he : 17865009125 = 5^3 * 557^1 * 256589^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_557 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_256589 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_212 : a 2977501578 = 5955002980 ∧ Prefix 2977501578 := by
  exact advance_once 2977501577 5955002985 5955002980 (by decide) state_211.1 state_211.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_213 : a 2977501579 = 5955002979 ∧ Prefix 2977501579 := by
  apply advance_stretch 2977501578 5955002980 1 (by decide) state_212.1 state_212.2 (by decide)
  · intro q hq hd
    change q ∣ 17865009117 at hd
    have he : 17865009117 = 3^2 * 1985001013^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1985001013 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_214 : a 2977501580 = 5955002976 ∧ Prefix 2977501580 := by
  exact advance_once 2977501579 5955002979 5955002976 (by decide) state_213.1 state_213.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_215 : a 2977501586 = 5955002970 ∧ Prefix 2977501586 := by
  apply advance_stretch 2977501580 5955002976 6 (by decide) state_214.1 state_214.2 (by decide)
  · intro q hq hd
    change q ∣ 17865009113 at hd
    have he : 17865009113 = 7^1 * 17^1 * 29^1 * 5176763^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5176763 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_216 : a 2977501587 = 5955002767 ∧ Prefix 2977501587 := by
  exact advance_once 2977501586 5955002970 5955002767 (by decide) state_215.1 state_215.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_217 : a 2977501588 = 5955002766 ∧ Prefix 2977501588 := by
  apply advance_stretch 2977501587 5955002767 1 (by decide) state_216.1 state_216.2 (by decide)
  · intro q hq hd
    change q ∣ 17865008709 at hd
    have he : 17865008709 = 3^1 * 5955002903^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5955002903 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_218 : a 2977501589 = 5955002763 ∧ Prefix 2977501589 := by
  exact advance_once 2977501588 5955002766 5955002763 (by decide) state_217.1 state_217.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_219 : a 2977501592 = 5955002760 ∧ Prefix 2977501592 := by
  apply advance_stretch 2977501589 5955002763 3 (by decide) state_218.1 state_218.2 (by decide)
  · intro q hq hd
    change q ∣ 17865008705 at hd
    have he : 17865008705 = 5^1 * 17^1 * 997^1 * 210809^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_997 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_210809 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_220 : a 2977501593 = 5955002675 ∧ Prefix 2977501593 := by
  exact advance_once 2977501592 5955002760 5955002675 (by decide) state_219.1 state_219.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_221 : a 2977501630 = 5955002638 ∧ Prefix 2977501630 := by
  apply advance_stretch 2977501593 5955002675 37 (by decide) state_220.1 state_220.2 (by decide)
  · intro q hq hd
    change q ∣ 17865008537 at hd
    have he : 17865008537 = 89^1 * 12619^1 * 15907^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_12619 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_15907 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_222 : a 2977501631 = 5955002549 ∧ Prefix 2977501631 := by
  exact advance_once 2977501630 5955002638 5955002549 (by decide) state_221.1 state_221.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_223 : a 2977501633 = 5955002547 ∧ Prefix 2977501633 := by
  apply advance_stretch 2977501631 5955002549 2 (by decide) state_222.1 state_222.2 (by decide)
  · intro q hq hd
    change q ∣ 17865008361 at hd
    have he : 17865008361 = 3^2 * 1985000929^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1985000929 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_224 : a 2977501634 = 5955002544 ∧ Prefix 2977501634 := by
  exact advance_once 2977501633 5955002547 5955002544 (by decide) state_223.1 state_223.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_225 : a 2977501635 = 5955002543 ∧ Prefix 2977501635 := by
  apply advance_stretch 2977501634 5955002544 1 (by decide) state_224.1 state_224.2 (by decide)
  · intro q hq hd
    change q ∣ 17865008357 at hd
    have he : 17865008357 = 7^1 * 709^1 * 3599639^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_709 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3599639 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_226 : a 2977501636 = 5955002536 ∧ Prefix 2977501636 := by
  exact advance_once 2977501635 5955002543 5955002536 (by decide) state_225.1 state_225.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_227 : a 2977501637 = 5955002535 ∧ Prefix 2977501637 := by
  apply advance_stretch 2977501636 5955002536 1 (by decide) state_226.1 state_226.2 (by decide)
  · intro q hq hd
    change q ∣ 17865008345 at hd
    have he : 17865008345 = 5^1 * 3573001669^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3573001669 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_228 : a 2977501638 = 5955002530 ∧ Prefix 2977501638 := by
  exact advance_once 2977501637 5955002535 5955002530 (by decide) state_227.1 state_227.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_229 : a 2977501639 = 5955002529 ∧ Prefix 2977501639 := by
  apply advance_stretch 2977501638 5955002530 1 (by decide) state_228.1 state_228.2 (by decide)
  · intro q hq hd
    change q ∣ 17865008337 at hd
    have he : 17865008337 = 3^1 * 11^2 * 53^1 * 397^1 * 2339^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_397 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2339 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_230 : a 2977501640 = 5955002526 ∧ Prefix 2977501640 := by
  exact advance_once 2977501639 5955002529 5955002526 (by decide) state_229.1 state_229.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_231 : a 8932504166 = 0 ∧ Prefix 8932504166 := by
  apply advance_stretch 2977501640 5955002526 5955002526 (by decide) state_230.1 state_230.2 (by decide)
  · intro q hq hd
    change q ∣ 17865008333 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_17865008333).mp hd
    subst q
    decide
  · intro _
    exact prime_17865008333

theorem state_232 : a 8932504167 = 17865008333 ∧ Prefix 8932504167 := by
  exact advance_once 8932504166 0 17865008333 (by decide) state_231.1 state_231.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_233 : a 8932504171 = 17865008329 ∧ Prefix 8932504171 := by
  apply advance_stretch 8932504167 17865008333 4 (by decide) state_232.1 state_232.2 (by decide)
  · intro q hq hd
    change q ∣ 53595025001 at hd
    have he : 53595025001 = 7^1 * 145723^1 * 52541^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_145723 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_52541 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_234 : a 8932504172 = 17865008322 ∧ Prefix 8932504172 := by
  exact advance_once 8932504171 17865008329 17865008322 (by decide) state_233.1 state_233.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_235 : a 8932504179 = 17865008315 ∧ Prefix 8932504179 := by
  apply advance_stretch 8932504172 17865008322 7 (by decide) state_234.1 state_234.2 (by decide)
  · intro q hq hd
    change q ∣ 53595024989 at hd
    have he : 53595024989 = 11^1 * 4872274999^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4872274999 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_236 : a 8932504180 = 17865008304 ∧ Prefix 8932504180 := by
  exact advance_once 8932504179 17865008315 17865008304 (by decide) state_235.1 state_235.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_237 : a 8932504181 = 17865008301 ∧ Prefix 8932504181 := by
  exact advance_once 8932504180 17865008304 17865008301 (by decide) state_236.1 state_236.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_238 : a 8932504182 = 17865008300 ∧ Prefix 8932504182 := by
  apply advance_stretch 8932504181 17865008301 1 (by decide) state_237.1 state_237.2 (by decide)
  · intro q hq hd
    change q ∣ 53595024965 at hd
    have he : 53595024965 = 5^1 * 17137^1 * 625489^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17137 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_625489 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_239 : a 8932504183 = 17865008295 ∧ Prefix 8932504183 := by
  exact advance_once 8932504182 17865008300 17865008295 (by decide) state_238.1 state_238.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_240 : a 8932504184 = 17865008292 ∧ Prefix 8932504184 := by
  exact advance_once 8932504183 17865008295 17865008292 (by decide) state_239.1 state_239.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_241 : a 8932504190 = 17865008286 ∧ Prefix 8932504190 := by
  apply advance_stretch 8932504184 17865008292 6 (by decide) state_240.1 state_240.2 (by decide)
  · intro q hq hd
    change q ∣ 53595024953 at hd
    have he : 53595024953 = 19^2 * 383^1 * 387631^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_383 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_387631 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_242 : a 8932504191 = 17865008267 ∧ Prefix 8932504191 := by
  exact advance_once 8932504190 17865008286 17865008267 (by decide) state_241.1 state_241.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_243 : a 8932504192 = 17865008266 ∧ Prefix 8932504192 := by
  apply advance_stretch 8932504191 17865008267 1 (by decide) state_242.1 state_242.2 (by decide)
  · intro q hq hd
    change q ∣ 53595024917 at hd
    have he : 53595024917 = 7^1 * 359^1 * 21327109^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_359 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_21327109 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_244 : a 8932504193 = 17865008259 ∧ Prefix 8932504193 := by
  exact advance_once 8932504192 17865008266 17865008259 (by decide) state_243.1 state_243.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_245 : a 8932504197 = 17865008255 ∧ Prefix 8932504197 := by
  apply advance_stretch 8932504193 17865008259 4 (by decide) state_244.1 state_244.2 (by decide)
  · intro q hq hd
    change q ∣ 53595024905 at hd
    have he : 53595024905 = 5^1 * 53^1 * 202245377^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_202245377 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_246 : a 8932504198 = 17865008250 ∧ Prefix 8932504198 := by
  exact advance_once 8932504197 17865008255 17865008250 (by decide) state_245.1 state_245.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_247 : a 8932504199 = 17865008247 ∧ Prefix 8932504199 := by
  exact advance_once 8932504198 17865008250 17865008247 (by decide) state_246.1 state_246.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_248 : a 8932505709 = 17865006737 ∧ Prefix 8932505709 := by
  apply advance_stretch 8932504199 17865008247 1510 (by decide) state_247.1 state_247.2 (by decide)
  · intro q hq hd
    change q ∣ 53595024893 at hd
    have he : 53595024893 = 2341^1 * 22894073^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2341 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_22894073 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_249 : a 8932505710 = 17865004396 ∧ Prefix 8932505710 := by
  exact advance_once 8932505709 17865006737 17865004396 (by decide) state_248.1 state_248.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_250 : a 8932505711 = 17865004395 ∧ Prefix 8932505711 := by
  apply advance_stretch 8932505710 17865004396 1 (by decide) state_249.1 state_249.2 (by decide)
  · intro q hq hd
    change q ∣ 53595020213 at hd
    have he : 53595020213 = 7^1 * 47^1 * 162902797^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_162902797 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_251 : a 8932505712 = 17865004388 ∧ Prefix 8932505712 := by
  exact advance_once 8932505711 17865004395 17865004388 (by decide) state_250.1 state_250.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_252 : a 26797510100 = 0 ∧ Prefix 26797510100 := by
  apply advance_stretch 8932505712 17865004388 17865004388 (by decide) state_251.1 state_251.2 (by decide)
  · intro q hq hd
    change q ∣ 53595020201 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_53595020201).mp hd
    subst q
    decide
  · intro _
    exact prime_53595020201

theorem state_253 : a 26797510101 = 53595020201 ∧ Prefix 26797510101 := by
  exact advance_once 26797510100 0 53595020201 (by decide) state_252.1 state_252.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_254 : a 26797510102 = 53595020200 ∧ Prefix 26797510102 := by
  apply advance_stretch 26797510101 53595020201 1 (by decide) state_253.1 state_253.2 (by decide)
  · intro q hq hd
    change q ∣ 160785060605 at hd
    have he : 160785060605 = 5^1 * 13^1 * 2473616317^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2473616317 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_255 : a 26797510103 = 53595020195 ∧ Prefix 26797510103 := by
  exact advance_once 26797510102 53595020200 53595020195 (by decide) state_254.1 state_254.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_256 : a 26797510105 = 53595020193 ∧ Prefix 26797510105 := by
  apply advance_stretch 26797510103 53595020195 2 (by decide) state_255.1 state_255.2 (by decide)
  · intro q hq hd
    change q ∣ 160785060597 at hd
    have he : 160785060597 = 3^2 * 7^1 * 17^1 * 137^1 * 1095811^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_137 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1095811 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_257 : a 26797510106 = 53595020190 ∧ Prefix 26797510106 := by
  exact advance_once 26797510105 53595020193 53595020190 (by decide) state_256.1 state_256.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_258 : a 26797510132 = 53595020164 ∧ Prefix 26797510132 := by
  apply advance_stretch 26797510106 53595020190 26 (by decide) state_257.1 state_257.2 (by decide)
  · intro q hq hd
    change q ∣ 160785060593 at hd
    have he : 160785060593 = 101^1 * 1591931293^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1591931293 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_259 : a 26797510133 = 53595020063 ∧ Prefix 26797510133 := by
  exact advance_once 26797510132 53595020164 53595020063 (by decide) state_258.1 state_258.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_260 : a 26797510134 = 53595020046 ∧ Prefix 26797510134 := by
  exact advance_once 26797510133 53595020063 53595020046 (by decide) state_259.1 state_259.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_261 : a 80392530180 = 0 ∧ Prefix 80392530180 := by
  apply advance_stretch 26797510134 53595020046 53595020046 (by decide) state_260.1 state_260.2 (by decide)
  · intro q hq hd
    change q ∣ 160785060361 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_160785060361).mp hd
    subst q
    decide
  · intro _
    exact prime_160785060361

theorem verified_prefix : ∀ n : ℕ, 1 ≤ n → n ≤ 80392530180 → a n = 0 → (2*n+1).Prime := state_261.2

theorem final_zero : a 80392530180 = 0 := state_261.1
end CertifiedPrefix
