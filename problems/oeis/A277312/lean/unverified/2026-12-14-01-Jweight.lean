import Isparse
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma binary_bound {n : ℕ} (hn : 0 < n) : 2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne',← prod_const]
  refine prod_le_prod' ?_
  intro q hq
  have h := Nat.mem_primeFactors.mp hq
  have hf : 0 < n.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
  omega

noncomputable def binaryMass (n : ℕ) := (2:ℝ)^n.primeFactors.card / n

lemma binary_nn (n : ℕ) : 0 ≤ binaryMass n := by unfold binaryMass; positivity

lemma binary_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    binaryMass (a*b) ≤ binaryMass a * binaryMass b := by
  unfold binaryMass
  rw [Nat.primeFactors_mul ha.ne' hb.ne',Nat.cast_mul,div_mul_div_comm,← pow_add]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_union_le ..))
    (by positivity)

lemma div_weight {Y d : ℕ} (hd : 0 < d) :
    ∑ n ∈ Icc 1 Y with d ∣ n, (n:ℝ)⁻¹ ≤ (d:ℝ)⁻¹ * (1 + Real.log Y) := by
  let A := (Icc 1 Y).filter (fun n => d ∣ n)
  have hm (n : ℕ) (hn : n ∈ A) : d * (n/d) = n := Nat.mul_div_cancel' (mem_filter.mp hn).2
  have hs : A.image (· / d) ⊆ Icc 1 Y := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hn).1
    refine mem_Icc.mpr ⟨?_,(Nat.div_le_self ..).trans h2⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by rw [one_mul]; exact Nat.le_of_dvd h1 (mem_filter.mp hn).2)
  have hi : Set.InjOn (· / d) (A : Set ℕ) := by
    intro x hx y hy he
    exact (hm x hx).symm.trans ((congrArg (d * ·) he).trans (hm y hy))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by positivity)).trans (inv_interval _)) (by positivity))
  rw [sum_image hi,mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro n hn
  rw [← mul_inv,← Nat.cast_mul,hm n hn]

lemma binary_sum (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, binaryMass n ≤ (1+Real.log Y)^2 := by
  have h1 (n : ℕ) (hn : n ∈ Icc 1 Y) :
      binaryMass n ≤ ∑ d ∈ Icc 1 Y, if d ∣ n then (n:ℝ)⁻¹ else 0 := by
    obtain ⟨h0,hu⟩ := mem_Icc.mp hn
    rw [← sum_filter,sum_const,nsmul_eq_mul,binaryMass,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hs : n.divisors ⊆ (Icc 1 Y).filter (fun d => d ∣ n) := by
      intro d hd
      have hh := Nat.dvd_of_mem_divisors hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hh h0,(Nat.le_of_dvd h0 hh).trans hu⟩,hh⟩
    exact_mod_cast (binary_bound h0).trans (card_le_card hs)
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  simp_rw [← sum_filter]
  refine (sum_le_sum fun d hd => div_weight (Y:=Y) (mem_Icc.mp hd).1).trans ?_
  rw [← sum_mul,sq]
  exact mul_le_mul_of_nonneg_right (inv_interval _) (add_nonneg zero_le_one (log_nat_nonneg _))
#print axioms binary_sum
#check Finset.prod_toList
#check Finset.prod_map_toList

end OMA.A277312
