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

def smallPrimes (m B : ℕ) : Finset ℕ := m.primeFactors.filter (· ≤ B)

def smallCount (m B : ℕ) : ℕ := ∑ p ∈ smallPrimes m B, m.factorization p

end PrimeCollision
namespace PrimeCollision
open OMA.S_oeis_a242292

theorem primitive_by_period {n p d : ℕ} (hp : p.Prime) (hnp : n ≤ p)
    (hpn : p ∣ 2^n - n) (hd : 0 < d) (hper : (2:ℕ)^d ≡ 1 [MOD p])
    (hcheck : ∀ r : Fin d, let k := 2^r.val % p
      0 < k → k < n → k % d ≠ r.val) : Prim n p := by
  refine ⟨hp,hpn,?_⟩
  intro k hk hkn hdv
  have hmod : (2:ℕ)^k ≡ 2^(k%d) [MOD p] := by
    conv_lhs => rw [← Nat.mod_add_div k d, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (hper.pow (k/d)).mul_left (2^(k%d))
  have heq : 2^(k%d) % p = k := by
    have heq' := (pow_congr hdv).trans hmod
    exact Eq.trans heq'.symm (Nat.mod_eq_of_lt (hkn.trans_le hnp))
  have hbad := hcheck ⟨k%d, Nat.mod_lt k hd⟩
  dsimp only at hbad
  rw [heq] at hbad
  exact hbad hk hkn rfl

theorem primitive_65536 : Prim 65536 92737 := by
  apply primitive_by_period (d := 63)
  · norm_num
  · decide
  · decide +kernel
  · decide
  · decide
  · decide +kernel

theorem count_obstruction {T D L : ℕ} (hN : 65536 ≤ T*D) (hL : 65536 ≤ 2^L) :
    65536 ≤ 65536/2 + (D+L*T)*smallCount (2^65536-65536) (2^D*65536^T) + 1 := by
  have hl : 16 ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hL
  have hd : 0 < D := Nat.pos_of_mul_pos_left (by omega : 0 < T*D)
  have hB : 2 ≤ 2^D * 65536^T :=
    (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  let m : ℕ := 2^65536-65536
  have hm : 0 < m := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have h16 : 2^16 ∣ m := Nat.dvd_sub
    (Nat.pow_dvd_pow _ (by decide : 16 ≤ 65536)) (by decide)
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp h16
  have h2m : 2 ∣ m := (dvd_pow_self 2 (by decide : 16 ≠ 0)).trans h16
  have hmem : 2 ∈ smallPrimes m (2^D*65536^T) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2m,hm.ne'⟩, hB⟩
  have hc : 16 ≤ smallCount m (2^D*65536^T) :=
    hv.trans (Finset.single_le_sum (f := fun p => m.factorization p)
      (fun _ _ => Nat.zero_le _) hmem)
  have hsum : 2048 ≤ D + L*T := by
    have := Nat.mul_le_mul_right T hl
    nlinarith [sq_nonneg ((D:ℤ)-16*T)]
  exact le_trans (by decide : 65536 ≤ 65536/2 + 2048*16 + 1)
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hsum hc) _) _)

end PrimeCollision
