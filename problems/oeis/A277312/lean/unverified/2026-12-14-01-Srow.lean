import Rbound
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def rowSlope (p m : ℕ) :=
  m - carmichael m / Nat.gcd (carmichael m) (p-m)

lemma prime_row {p m q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hk : m*q < p^2) (he : m*q - carmichael (m*q) = p) :
    2 < m ∧ m < p ∧ m - rowSlope p m ∈ (carmichael m).divisors ∧
      m < 2 * rowSlope p m ∧ m.Coprime (rowSlope p m) ∧
      m + rowSlope p m * (q-1) = p := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2.ne' hk he
  have ht := two_lam_lt (by omega) ho hs hn
  have h2 := hq.two_le
  have hmp : m < p := by have := Nat.mul_le_mul_left m h2; omega
  have hm : 2 < m := by
    by_contra! h
    interval_cases m
    · simp at hpk
    · simp [hq] at hn
    · rw [Nat.odd_iff] at ho; omega
  have hq2 : q ≠ 2 := by rintro rfl; rw [Nat.odd_iff] at ho; omega
  have hd : m ∣ m*q := dvd_mul_right ..
  have hc := (coprime_witness hp hp2 hk he).of_dvd hd (carmichael_dvd hd)
  obtain ⟨u,hu⟩ := carmichael_dvd hd
  have ht' : p-m + carmichael m*u = (q-1)*m := by
    rw [Nat.sub_mul,one_mul,mul_comm q]
    omega
  have hg : Nat.gcd (carmichael m) (p-m) = Nat.gcd (carmichael m) (q-1) := by
    rw [← Nat.gcd_add_mul_left_right _ _ u,ht']
    exact Nat.Coprime.gcd_mul_right_cancel_right _ hc
  obtain ⟨h,h0,h1,hh⟩ := cofactor hm hq hq2 (Nat.coprime_of_squarefree_mul hs)
  have hlt := lam_lt (by omega : 1 < m)
  have h3 : Nat.gcd (carmichael m) (q-1)*h = carmichael m := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q-1 by omega)
    rw [mul_assoc,← hh,carmichael_mul (Nat.coprime_of_squarefree_mul hs),
      lam_prime hq hq2,Nat.gcd_mul_lcm]
  have hdv : h ∣ carmichael m := dvd_of_mul_left_eq _ h3
  have h4 : rowSlope p m = m-h := by
    have hg0 := Nat.gcd_pos_of_pos_left (q-1) (lam_pos (by omega : 0 < m))
    rw [rowSlope,hg,← (Nat.eq_div_of_mul_eq_right hg0.ne' h3)]
  rw [h4,Nat.sub_sub_self (show h ≤ m by omega)]
  refine ⟨hm,hmp,Nat.mem_divisors.mpr ⟨hdv,by omega⟩,by omega,
    (Nat.coprime_self_sub_right (by omega)).mpr (hc.of_dvd_right hdv),?_⟩
  rw [Nat.sub_mul,Nat.mul_sub m,mul_one]
  omega
#print axioms prime_row
end OMA.A277312
