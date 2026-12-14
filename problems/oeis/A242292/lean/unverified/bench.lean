import Mathlib
namespace OMA.S_oeis_a242292

/-- p is a primitive prime divisor of 2^n - n: a prime dividing 2^n - n and no 2^k - k with
0 < k < n. -/
def Prim (n p : ℕ) : Prop := p.Prime ∧ p ∣ 2 ^ n - n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ 2 ^ k - k
end OMA.S_oeis_a242292
namespace PrimeCollision
open OMA.S_oeis_a242292

def term (n : ℕ) := 2^n-n

def blockProd (s : ℕ) : ℕ → ℕ
  | 0 => term s
  | d+1 => blockProd s d * blockProd (s+2^d) d

def sweep (s : ℕ) : ℕ → ℕ → Bool
  | 0, w => s == 1 || s == 5 || s == 16 ||
      (Nat.gcd w (term s))^s % (term s) != 0
  | d+1, w =>
    let left := blockProd s d
    let t := s+2^d
    sweep s d (w % left) && sweep t d (w * left % blockProd t d)

theorem term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s+2^d) :
    term n ∣ blockProd s d := by
  induction d generalizing s with
  | zero =>
    rw [pow_zero] at h'
    rw [show n = s by omega, blockProd]
  | succ d ih =>
    rw [blockProd]
    rw [pow_succ] at h'
    by_cases hn : n < s+2^d
    · exact dvd_mul_of_dvd_left (ih h hn) _
    · exact dvd_mul_of_dvd_right (ih (le_of_not_gt hn) (by omega)) _

theorem leaf_certificate {w n : ℕ} (h : ¬∃ p : ℕ, Prim n p)
    (hw : ∀ p : ℕ, p.Prime → p ∣ term n →
      (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
    (Nat.gcd w (term n))^n % term n = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p v hp hd
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · simp
  have hpn := dvd_trans (dvd_pow_self p hv.ne') hd
  have hprim : ∃ k, 0 < k ∧ k < n ∧ p ∣ term k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  have hw' := Nat.dvd_gcd (hw p hp hpn hprim) hpn
  have hpos : 0 < term n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hvn : v ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.pow_le_pow_left hp.two_le v).trans (Nat.le_of_dvd hpos hd)).trans (Nat.sub_le _ _))
  exact (Nat.pow_dvd_pow _ hvn).trans (pow_dvd_pow_of_dvd hw' _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
example : sweep 1 15 1 = true := by decide +kernel
