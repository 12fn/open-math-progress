import DeleteMany
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {m k : ℕ}

theorem large_carry (hp : p.Prime) (hm : m ≤ n) (hl : n-m ≤ m)
    (hx : m < p^k) (hy : p^k ≤ n) : p ∣ n.choose m := by
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at hx hy
    omega
  have hh : 0 < (n.choose m).factorization p := by
    rw [Nat.factorization_choose hp hm (Nat.lt_succ_self (Nat.log p n))]
    apply card_pos.mpr
    refine ⟨k,mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le hp.one_lt hy)⟩,?_⟩⟩
    rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (hl.trans_lt hx)]
    omega
  by_contra h
  rw [Nat.factorization_eq_zero_of_not_dvd h] at hh
  omega

theorem middle_small (hm : m ≤ n) (he : n+1=2*m) :
    2*(n.choose m) ≤ 2^n := by
  let E : Finset ℕ := {m,n-m}
  have hs : E ⊆ range (n+1) := by
    intro i hi
    simp only [E,mem_insert,mem_singleton] at hi
    rw [mem_range];omega
  have h1 : m ∉ ({n-m} : Finset ℕ) := by rw [mem_singleton];omega
  have h2 := sum_le_sum_of_subset (f:=fun k => n.choose k) hs
  unfold E at h2
  rw [Nat.sum_range_choose,sum_insert h1,sum_singleton,Nat.choose_symm hm] at h2
  omega

theorem choose_half (hn : 2 ≤ n) (hm : m = (n+1)/2) :
    4^m*n.choose m ≤ 4^n := by
  rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul]
  by_cases hl : 2*m=n
  · rw [hl,two_mul n,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
  have hh := middle_small (m:=m) (n:=n) (by omega) (by omega)
  rw [show 2*m=n+1 by omega,pow_succ,mul_assoc,two_mul n,pow_add]
  exact Nat.mul_le_mul_left _ hh

end ZeroSpacing

