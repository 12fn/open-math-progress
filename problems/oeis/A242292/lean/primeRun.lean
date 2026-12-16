import Mathlib
namespace OMA.S_oeis_a242292

/-- p is a primitive prime divisor of 2^n - n: a prime dividing 2^n - n and no 2^k - k with
0 < k < n. -/
def Prim (n p : ℕ) : Prop := p.Prime ∧ p ∣ 2 ^ n - n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ 2 ^ k - k
end OMA.S_oeis_a242292

namespace PrimeCollision

open OMA.S_oeis_a242292 Finset

theorem pow_congr {x p : ℕ} (h : p ∣ 2^x - x) : x ≡ 2^x [MOD p] :=
  (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mpr h

def noHit (p n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, i, w => decide (n ≤ i) || w != i % p
  | d+1, i, w => noHit p n d i w &&
      noHit p n d (i+2^d) ((w * (2^(2^d)%p)) % p)

theorem noHit_ok {d i w p n k : ℕ} (hw : w = 2^i%p)
    (hcheck : noHit p n d i w = true) (hi : i ≤ k) (hk : k < i+2^d) (hkn : k < n) :
    ¬ p ∣ 2^k-k := by
  induction d generalizing i w with
  | zero =>
    rw [pow_zero] at hk
    have he : i = k := by omega
    subst i
    intro hd
    have he' : 2^k%p = k%p := (pow_congr hd).symm
    simp [noHit,hw,he',hkn.not_ge] at hcheck
  | succ d ih =>
    rw [noHit] at hcheck
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hcheck
    rw [pow_succ] at hk
    rcases lt_or_ge k (i+2^d) with h|h
    · exact ih hw hl hi h
    · exact ih (by rw [hw,pow_add,Nat.mul_mod (2^i) (2^(2^d))]) hr h (by omega)

theorem prim_by_scan {n p d : ℕ} (hp : p.Prime) (hd : p ∣ 2^n-n)
    (hn : n ≤ 1+2^d) (hs : noHit p n d 1 (2%p) = true) : Prim n p :=
  ⟨hp,hd,fun _ hk hk' => noHit_ok (by simp : 2%p = 2^1%p) hs hk (hk'.trans_le hn) hk'⟩

set_option maxHeartbeats 0 in
theorem witness_131072 : Prim 131072 681487 := by
  apply prim_by_scan (d := 17)
  · norm_num
  · decide +kernel
  · decide
  · decide +kernel
#print axioms witness_131072

set_option maxHeartbeats 0 in
theorem witness_131073 : Prim 131073 407969 := by
  apply prim_by_scan (d := 17)
  · norm_num
  · decide +kernel
  · decide
  · decide +kernel
#print axioms witness_131073

set_option maxHeartbeats 0 in
theorem witness_262144 : Prim 262144 262127 := by
  apply prim_by_scan (d := 18)
  · norm_num
  · decide +kernel
  · decide
  · decide +kernel
#print axioms witness_262144
