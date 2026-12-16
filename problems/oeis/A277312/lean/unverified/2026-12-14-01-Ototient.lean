import Onumeric
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma omega_product {S : Finset ℕ} (f : ℕ → ℕ) (h : ∀ q ∈ S, 0 < f q) :
    cardFactors (∏ q ∈ S, f q) = ∑ q ∈ S, cardFactors (f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have hh : ∀ l ∈ S, 0 < f l := fun l hl => h _ (mem_insert_of_mem hl)
    rw [prod_insert hq,sum_insert hq,cardFactors_mul (h _ (mem_insert_self ..)).ne'
      (prod_pos hh).ne',ih hh]

lemma omega_from_rank {R k : ℕ} {t : ℝ} (ht : 0 < t) (hs : Squarefree k)
    (hc : ∀ q ∈ k.primeFactors, cardFactors (q-1) ≤ 300*R) :
    (cardFactors k.totient:ℝ) ≤ (1+2*t)*((∑ q ∈ k.primeFactors, primeRank q)
      + 18*k.primeFactors.card) + 300*R*(∑ q ∈ k.primeFactors, rareShift t q) := by
  classical
  have he : (18:ℝ)*k.primeFactors.card = ∑ _q ∈ k.primeFactors, (18:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [totient_sf hs,omega_product _ (by
    intro q hq
    exact Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt),Nat.cast_sum,he,
    ← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [rareShift]
  split
  · rename_i h
    rw [mul_zero,add_zero]
    exact h
  · rw [mul_one]
    have h0 := rank_nonneg q
    exact (show (cardFactors (q-1):ℝ) ≤ 300*R by exact_mod_cast hc q hq).trans
      (le_add_of_nonneg_left (by positivity))

theorem totient_many_upper {ε : ℝ} (he : 0 < ε) :
    Regular fun _ p => ∀ k < p^2, k - carmichael k = p →
      (cardFactors k.totient:ℝ) ≤ (1/2+ε)*(Real.log (Real.log p))^2 := by
  let t := min (1/10) (ε/12)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t ≤ 1/10 := min_le_left ..
  obtain ⟨C,hC⟩ := rare_shift_normal ht ht'
  apply ((omega_cap.and hC).and
    ((rank_moment_upper ht (by linarith)).and (omega_normal one_pos))).imp
  filter_upwards [eventually_ge_atTop 1,log_error (c:=t/300) (by positivity) C,
    log_error (c:=t^2) (by positivity) 1,log_error ht 36] with R hr hB hE hL p hp hs h k hk hkp
  obtain ⟨⟨hc,hb⟩,hx,hω⟩ := h
  have h1 := hb k hk hkp
  rw [hs] at h1
  obtain ⟨hl,_,hu⟩ := mass_compare hr hs
  have hl0 := (Nat.cast_nonneg _).trans hl
  have htL : 36 ≤ t * Real.log (Real.log p) := by
    linarith only [hL,mul_le_mul_of_nonneg_left hl ht.le,log_nat_nonneg R]
  have h2 := rank_calc_upper ht ht' hl0 (rank_nonneg _) hu htL
    (hE.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg t))) (hx k hk hkp)
  have hp2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨_,_,hsq,_⟩ := witness_shape hp hp2.ne' hk hkp
  have hv : (k.primeFactors.card:ℝ) ≤ 2*Real.log (Real.log p) := by
    linarith only [(abs_le.mp (hω k hk hkp)).2]
  refine (omega_calc_upper ht ht' (Nat.cast_nonneg _) hl htL h2 hv
    (h1.trans (by linarith only [hB])) (omega_from_rank ht hsq (hc k hk hkp))).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [show t ≤ ε/12 from min_le_right ..])
    (sq_nonneg _)
#print axioms totient_many_upper
end OMA.A277312
