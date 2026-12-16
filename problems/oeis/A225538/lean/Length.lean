import Mathlib

/-!
# OEIS A225538: reverse-and-add-one process, least n with no palindrome

Source: https://oeis.org/A225538
Credit: @max-otc

Claim (Peter J. C. Moses): the least n with a(n) = 0 are 1895, 1985, 2894, 2984, 3893, 3983.
Stated as: for every n ≤ 3983, a(n) = 0 holds iff n is one of these six numbers.
Conventions: offset 0; n_1 = f(n), n_m = f(n_{m-1}) with f(k) = k+1 + rev(k+1); a(n) is the least m ≥ 1
with n_m a palindrome in base 10, or 0 if there is none.
-/

namespace OMA.S_oeis_a225538

/-- Decimal reversal of a natural number. -/
def rev (k : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 k).reverse

/-- One step: k ↦ (k+1) + rev(k+1). -/
def step (k : ℕ) : ℕ := (k + 1) + rev (k + 1)

/-- Base-10 palindrome predicate. -/
def IsPal (k : ℕ) : Prop := (Nat.digits 10 k).reverse = Nat.digits 10 k

/-- A225538: least m ≥ 1 with step^[m] n a palindrome, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] n) then Nat.find h else 0

end OMA.S_oeis_a225538

open OMA.S_oeis_a225538


namespace ModularInvestigation

def separatedWord (d : ℕ) (t : List ℕ) : List ℕ :=
  (d :: t) ++ List.replicate (t.length+1) 0 ++ [1]

def mirrorWord (d : ℕ) (t : List ℕ) : List ℕ :=
  (d+1) :: (t ++ [0] ++ t.reverse ++ [d+1])

theorem separated_digits (d : ℕ) (t : List ℕ) (hd : d < 9)
    (ht : ∀ x ∈ t, x < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (separatedWord d t)) = separatedWord d t := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro x hx
    simp only [separatedWord, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_replicate] at hx
    rcases hx with ((rfl | hx) | ⟨_, rfl⟩) | rfl
    · omega
    · exact ht x hx
    · omega
    · omega
  · intro h
    simp [separatedWord, List.append_assoc]

theorem separated_value (d : ℕ) (t : List ℕ) :
    Nat.ofDigits 10 (separatedWord d t) =
      10^(2*(t.length+1)) + d + 10*Nat.ofDigits 10 t := by
  simp [separatedWord, Nat.ofDigits_append, Nat.ofDigits_cons,
    Nat.ofDigits_replicate_zero, two_mul, pow_add, pow_succ]
  ring

theorem separated_palindrome (d : ℕ) (t : List ℕ) (hd : d < 9)
    (ht : ∀ x ∈ t, x < 10) :
    IsPal (Nat.ofDigits 10 (separatedWord d t) + rev (Nat.ofDigits 10 (separatedWord d t))) := by
  have hv : Nat.ofDigits 10 (separatedWord d t) +
      rev (Nat.ofDigits 10 (separatedWord d t)) = Nat.ofDigits 10 (mirrorWord d t) := by
    unfold rev
    rw [separated_digits d t hd ht]
    simp [separatedWord, mirrorWord, List.reverse_append, List.reverse_cons,
      Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_replicate_zero,
      pow_succ]
    ring
  have hp : Nat.digits 10 (Nat.ofDigits 10 (mirrorWord d t)) = mirrorWord d t := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro x hx
      simp only [mirrorWord, List.mem_cons, List.mem_append,
        List.mem_reverse, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | ((hx | rfl) | hx) | rfl
      · omega
      · exact ht x hx
      · omega
      · exact ht x hx
      · omega
    · intro h
      simp [mirrorWord, List.append_assoc]
  unfold IsPal
  rw [hv, hp]
  simp [mirrorWord, List.reverse_append, List.reverse_cons, List.append_assoc]


theorem separated_numeric (k a : ℕ) (ha : a < 10^(k+1)) (hd : a % 10 < 9) :
    IsPal ((10^(2*(k+1)) + a) + rev (10^(2*(k+1)) + a)) := by
  let t := Nat.digitsAppend 10 k (a/10)
  have hdiv : a/10 < 10^k := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
    simpa only [pow_succ] using ha
  have hlen : t.length = k := Nat.length_digitsAppend (by decide) k hdiv
  have ht : ∀ x ∈ t, x < 10 := fun x hx => Nat.lt_of_mem_digitsAppend (by decide) k x hx
  have hv : Nat.ofDigits 10 t = a/10 := by
    simp [t, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hw : Nat.ofDigits 10 (separatedWord (a%10) t) = 10^(2*(k+1)) + a := by
    rw [separated_value, hlen, hv]
    have hh := Nat.mod_add_div a 10
    omega
  have hp := separated_palindrome (a%10) t hd ht
  rwa [hw] at hp

theorem residue_adjustment (m B : ℕ) (hm : 0 < m) (hB : B % 10 = 0) :
    ∃ a, a < 2*m ∧ a % 10 < 9 ∧ (B+a) % m = 8878 % m := by
  let r := (8878+m-B%m)%m
  have hb := Nat.mod_lt B hm
  have hr : r < m := Nat.mod_lt _ hm
  have hc : (B+r)%m = 8878%m := by
    calc
      (B+r)%m = (B%m+(8878+m-B%m))%m := by
        simp only [r, Nat.add_mod, Nat.mod_mod]
      _ = (8878+m)%m := by congr 1; omega
      _ = 8878%m := by simp
  by_cases hlast : r%10 = 9
  · have hmn : m%10 ≠ 0 := by
      intro he
      have hdvd : 10 ∣ m := Nat.dvd_of_mod_eq_zero he
      have hh : (B+r)%10 = 8878%10 := by
        calc
          (B+r)%10 = ((B+r)%m)%10 := (Nat.mod_mod_of_dvd _ hdvd).symm
          _ = (8878%m)%10 := by rw [hc]
          _ = 8878%10 := Nat.mod_mod_of_dvd _ hdvd
      norm_num [Nat.add_mod, hB, hlast] at hh
    refine ⟨r+m, by omega, ?_, ?_⟩
    · rw [Nat.add_mod, hlast]
      have hmlt := Nat.mod_lt m (by decide : 0 < 10)
      omega
    · simpa [← Nat.add_assoc] using hc
  · exact ⟨r, by omega, by have hh := Nat.mod_lt r (by decide : 0 < 10); omega, hc⟩



theorem first_pal_value (n : ℕ) (hp : IsPal (step n)) : a n = 1 := by
  classical
  have h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] n) := ⟨1, by omega, by simpa using hp⟩
  rw [a, dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by omega, by simpa using hp⟩, ?_⟩
  intro j hj hh
  omega

theorem arbitrarily_large_first_pal_in_residue (m N : ℕ) (hm : 0 < m) :
    ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1 := by
  let k := 2*m+N
  let B := 10^(2*(k+1))
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hBmod : B % 10 = 0 := by
    dsimp [B]
    rw [show 2*(k+1) = (2*k+1)+1 by omega, pow_succ, Nat.mul_mod]
    simp
  obtain ⟨c, hc, hlast, hmod⟩ := residue_adjustment m B hm hBmod
  have hpow : 2*m < 10^(k+1) := by
    have h := Nat.lt_pow_self (n := k+1) (a := 10) (by decide)
    dsimp [k] at *
    omega
  have hp := separated_numeric k c (lt_trans hc hpow) hlast
  change IsPal ((B+c) + rev (B+c)) at hp
  let n := B+c-1
  have hn : n+1 = B+c := by dsimp [n]; omega
  have hstep : step n = (B+c)+rev (B+c) := by unfold step; rw [hn]
  have hnN : N ≤ n := by
    have h := Nat.lt_pow_self (n := 2*(k+1)) (a := 10) (by decide)
    change 2*(k+1) < B at h
    dsimp [k, n] at *
    omega
  refine ⟨n, hnN, ?_, first_pal_value n (hstep ▸ hp)⟩
  have hh : Nat.ModEq m (n+1) (8877+1) := by
    change (n+1)%m = 8878%m
    rw [hn]
    exact hmod
  exact Nat.ModEq.add_right_cancel' 1 hh

theorem every_modulus_has_first_pal (m : ℕ) (hm : 0 < m) :
    ∃ n, n % m = 8877 % m ∧ a n = 1 := by
  obtain ⟨n, _, hmod, ha⟩ := arbitrarily_large_first_pal_in_residue m 0 hm
  exact ⟨n, hmod, ha⟩


end ModularInvestigation

namespace LengthInvestigation
open ModularInvestigation

def paddedWord (d : ℕ) (t : List ℕ) (r : ℕ) : List ℕ :=
  (d :: t) ++ List.replicate (t.length+1+r) 0 ++ [1]

def reflectedWord (d : ℕ) (t : List ℕ) (r : ℕ) : List ℕ :=
  (d+1) :: (t ++ List.replicate (r+1) 0 ++ t.reverse ++ [d+1])

theorem padded_digits (d : ℕ) (t : List ℕ) (r : ℕ) (hd : d < 9)
    (ht : ∀ x ∈ t, x < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (paddedWord d t r)) = paddedWord d t r := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro x hx
    simp only [paddedWord, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_replicate] at hx
    rcases hx with ((rfl | hx) | ⟨_, rfl⟩) | rfl
    · omega
    · exact ht x hx
    · omega
    · omega
  · intro h
    simp [paddedWord, List.append_assoc]

theorem padded_value (d : ℕ) (t : List ℕ) (r : ℕ) :
    Nat.ofDigits 10 (paddedWord d t r) =
      10^(2*(t.length+1)+r) + d + 10*Nat.ofDigits 10 t := by
  simp [paddedWord, Nat.ofDigits_append, Nat.ofDigits_cons,
    Nat.ofDigits_replicate_zero, two_mul, pow_add, pow_succ]
  ring

theorem padded_palindrome (d : ℕ) (t : List ℕ) (r : ℕ) (hd : d < 9)
    (ht : ∀ x ∈ t, x < 10) :
    IsPal (Nat.ofDigits 10 (paddedWord d t r) + rev (Nat.ofDigits 10 (paddedWord d t r))) := by
  have hv : Nat.ofDigits 10 (paddedWord d t r) +
      rev (Nat.ofDigits 10 (paddedWord d t r)) = Nat.ofDigits 10 (reflectedWord d t r) := by
    unfold rev
    rw [padded_digits d t r hd ht]
    simp [paddedWord, reflectedWord, List.reverse_append, List.reverse_cons,
      Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_replicate_zero,
      pow_succ, pow_add]
    ring
  have hp : Nat.digits 10 (Nat.ofDigits 10 (reflectedWord d t r)) = reflectedWord d t r := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro x hx
      simp only [reflectedWord, List.mem_cons, List.mem_append,
        List.mem_reverse, List.not_mem_nil, or_false, List.mem_replicate] at hx
      rcases hx with rfl | ((hx | ⟨_, rfl⟩) | hx) | rfl
      · omega
      · exact ht x hx
      · omega
      · exact ht x hx
      · omega
    · intro h
      simp [reflectedWord, List.append_assoc]
  unfold IsPal
  rw [hv, hp]
  simp [reflectedWord, List.reverse_append, List.reverse_cons, List.append_assoc]

theorem padded_numeric (k a r : ℕ) (ha : a < 10^(k+1)) (hd : a % 10 < 9) :
    IsPal ((10^(2*(k+1)+r) + a) + rev (10^(2*(k+1)+r) + a)) ∧
      (Nat.digits 10 (10^(2*(k+1)+r)+a)).length = 2*(k+1)+r+1 := by
  let t := Nat.digitsAppend 10 k (a/10)
  have hdiv : a/10 < 10^k := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
    simpa only [pow_succ] using ha
  have hlen : t.length = k := Nat.length_digitsAppend (by decide) k hdiv
  have ht : ∀ x ∈ t, x < 10 := fun x hx => Nat.lt_of_mem_digitsAppend (by decide) k x hx
  have hv : Nat.ofDigits 10 t = a/10 := by
    simp [t, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hw : Nat.ofDigits 10 (paddedWord (a%10) t r) = 10^(2*(k+1)+r) + a := by
    rw [padded_value, hlen, hv]
    have hh := Nat.mod_add_div a 10
    omega
  constructor
  · have hp := padded_palindrome (a%10) t r hd ht
    rwa [hw] at hp
  · rw [← hw, padded_digits (a%10) t r hd ht]
    simp [paddedWord, hlen]
    omega


theorem arbitrarily_large_first_pal_in_residue_and_length
    (m N q s : ℕ) (hm : 0 < m) (hq : 0 < q) :
    ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1 ∧
      (Nat.digits 10 (n+1)).length % q = s % q := by
  let k := 2*m+N
  let base := 2*(k+1)+1
  let r := (s+q-base%q)%q
  have hphase : (base+r)%q = s%q := by
    have hbase := Nat.mod_lt base hq
    calc
      (base+r)%q = (base%q+(s+q-base%q))%q := by
        simp only [r, Nat.add_mod, Nat.mod_mod]
      _ = (s+q)%q := by congr 1; omega
      _ = s%q := by simp
  let B := 10^(2*(k+1)+r)
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hBmod : B % 10 = 0 := by
    dsimp [B]
    rw [show 2*(k+1)+r = (2*k+1+r)+1 by omega, pow_succ, Nat.mul_mod]
    simp
  obtain ⟨c, hc, hlast, hmod⟩ := residue_adjustment m B hm hBmod
  have hpow : 2*m < 10^(k+1) := by
    have h := Nat.lt_pow_self (n := k+1) (a := 10) (by decide)
    dsimp [k] at *
    omega
  obtain ⟨hp, hlen⟩ := padded_numeric k c r (lt_trans hc hpow) hlast
  change IsPal ((B+c) + rev (B+c)) at hp
  change (Nat.digits 10 (B+c)).length = 2*(k+1)+r+1 at hlen
  let n := B+c-1
  have hn : n+1 = B+c := by dsimp [n]; omega
  have hstep : step n = (B+c)+rev (B+c) := by unfold step; rw [hn]
  have hnN : N ≤ n := by
    have h := Nat.lt_pow_self (n := 2*(k+1)+r) (a := 10) (by decide)
    change 2*(k+1)+r < B at h
    dsimp [k, n] at *
    omega
  refine ⟨n, hnN, ?_, first_pal_value n (hstep ▸ hp), ?_⟩
  · have hh : Nat.ModEq m (n+1) (8877+1) := by
      change (n+1)%m = 8878%m
      rw [hn]
      exact hmod
    exact Nat.ModEq.add_right_cancel' 1 hh
  · rw [hn, hlen]
    have he : 2*(k+1)+r+1 = base+r := by dsimp [base]; omega
    rw [he]
    exact hphase

#print axioms padded_numeric
#print axioms arbitrarily_large_first_pal_in_residue_and_length

theorem no_eventual_residue_length_certificate (m q N : ℕ) (hm : 0 < m) (hq : 0 < q) :
    ¬ ∃ P : ℕ → ℕ → Prop, P (8877%m) (4%q) ∧
      ∀ n, N ≤ n → P (n%m) ((Nat.digits 10 (n+1)).length%q) → a n = 0 := by
  rintro ⟨P, hP, hs⟩
  obtain ⟨n, hn, hr, ha, hl⟩ :=
    arbitrarily_large_first_pal_in_residue_and_length m N q 4 hm hq
  have hp : P (n%m) ((Nat.digits 10 (n+1)).length%q) := by rwa [hr, hl]
  have hz := hs n hn hp
  omega

#print axioms no_eventual_residue_length_certificate
end LengthInvestigation
