import NegZero
open Finset OMA.S_oeis_a268298
namespace A268298


lemma twoDelta_sum {p u c : ℕ} (hu : 2 ≤ u) (hc : p+1=2^u*c) :
    ∑ i ∈ range (u+1), (2:ℤ)^(i+1)*twoDelta p (i+1) (u-i+1) ≡
      (2:ℤ)^u*(6*c+2*(if c%4=2 then 1 else 0)) [ZMOD (2:ℤ)^(u+2)] := by
  have h0 := twoBase_zero u
  rw [sum_range_succ,show range u=range ((u-1)+1) by rw [Nat.sub_add_cancel (by omega : 1≤u)],
    sum_range_succ,Nat.sub_self,show u-(u-1)=1 by omega,Nat.sub_add_cancel (by omega : 1≤u)] at h0 ⊢
  have h1 := (two_last hu hc).mul_left' (c:=(2:ℤ)^(u+1))
  rw [← pow_succ] at h1
  have h2 := (two_next hu hc).mul_left' (c:=(2:ℤ)^u)
  rw [show (4:ℤ)=2^2 by decide,← pow_add] at h2
  have h3 : (∑ i ∈ range (u-1), (2:ℤ)^(i+1)*twoDelta p (i+1) (u-i+1)) ≡
      ∑ i ∈ range (u-1), (2:ℤ)^(i+1)*twoBase (i+1) (u-i+1) [ZMOD (2:ℤ)^(u+2)] := by
    apply Int.ModEq.sum
    intro i hi
    rw [mem_range] at hi
    have hh := (two_early (show 2^u ∣ p+1 from ⟨c,hc⟩) (by omega : 0 < i+1)
      (by omega : 3 ≤ u-i+1) (by omega)).mul_left' (c:=(2:ℤ)^(i+1))
    rw [← pow_add,show i+1+(u-i+1)=u+2 by omega] at hh
    exact hh
  convert! (h3.add h2).add h1 using 1
  rw [pow_succ (2:ℤ) u] at h0 ⊢
  linear_combination -h0

lemma twoDelta_force {p u c : ℕ} (hu : 2 ≤ u) (hc : p+1=2^u*c)
    (hd : (2:ℤ)^(u+2) ∣ ∑ i ∈ range (u+1), (2:ℤ)^(i+1)*twoDelta p (i+1) (u-i+1)) :
    2^(u+2) ∣ p+1 := by
  have h := (twoDelta_sum hu hc).dvd_iff.mp hd
  rw [pow_add,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^u ≠ 0)] at h
  have h4 : 4 ∣ c := by split at h <;> norm_num at h <;> omega
  rw [hc,pow_add]
  exact mul_dvd_mul_left _ h4

