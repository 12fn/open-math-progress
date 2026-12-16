import Otransfer
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma rank_triangle_upper (X : ℕ) :
    2*(∑ q ∈ Nat.primesLE X, primeRank q / q) ≤ (primeRank X)^2 + primeRank X := by
  let S := Nat.primesLE X
  let f := fun q r : ℕ => if r ≤ q then (1/(r:ℝ)) / q else 0
  have hh (q : ℕ) (hq : q ∈ S) : primeRank q / q = ∑ r ∈ S, f q r := by
    have he : S.filter (· ≤ q) = Nat.primesLE q := by
      ext r
      rw [mem_filter,Nat.mem_primesLE,Nat.mem_primesLE]
      have h1 := (Nat.mem_primesLE.mp hq).1
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans h1,h.2⟩,h.1⟩⟩
    unfold f
    rw [← sum_filter,he,primeRank,mass,sum_div]
  rw [sum_congr rfl hh,two_mul]
  conv_lhs => lhs; rw [sum_comm (f:=f)]
  rw [primeRank,sq,mass,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hz : (1:ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.pos
  rw [← sum_add_distrib,mul_sum]
  have hd : ∑ r ∈ S, (if q = r then 1 / (q:ℝ) else 0) = 1/(q:ℝ) := by simp [hq]
  conv_rhs => rhs; rw [← hd]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r _
  unfold f
  rcases lt_trichotomy q r with h|h|h
  · rw [if_neg h.not_ge,if_pos h.le,if_neg h.ne]; exact le_of_eq (by ring)
  · subst r
    simp only [le_refl,if_true]
    rw [div_eq_mul_one_div]
    have h0 : 1/(q:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num) hz |>.trans_eq (by norm_num)
    nlinarith [show 0 ≤ 1/(q:ℝ) by positivity]
  · rw [if_pos h.le,if_neg h.not_ge,if_neg h.ne']; exact le_of_eq (by ring)

lemma rank_moment_upper {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      let M := primeRank (sizeR R)
      t * ∑ q ∈ k.primeFactors, primeRank q ≤
        (t+t^2)*((M^2+M)/2) + (10*Real.log R+1)*M := by
  let f R q := min (primeRank q / primeRank (sizeR R)) 1
  have h0 R q : 0 ≤ f R q := le_min
    (div_nonneg (rank_nonneg _) (rank_nonneg _)) zero_le_one
  apply (normalized_transfer f h0 (fun _ _ => min_le_right ..) ht ht').imp
  filter_upwards [eventually_ge_atTop 3] with R hr p hp hs hh k hk he
  let M := primeRank (sizeR R)
  have h1 : 1 ≤ R := by omega
  have hR : (3:ℝ) ≤ R := by exact_mod_cast hr
  obtain ⟨hl,hm,_⟩ := mass_compare h1 hs
  have hm0 : 0 < M := by change _ ≤ M at hm; linarith
  have hp2 := (level_ge R).trans_lt (scale_prime hs h1)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp hp2.ne' hk he
  have hlt := two_lam_lt (by omega) ho hsq hn
  have hsp := scale_le p
  rw [hs] at hsp
  have hf (q : ℕ) (hq : q ≤ sizeR R) : f R q * M = primeRank q := by
    change min (primeRank q/M) 1 * M = _
    rw [min_eq_left ((div_le_one hm0).mpr (rank_mono hq)),div_mul_cancel₀ _ hm0.ne']
  have ha : (∑ q ∈ k.primeFactors, f R q)*M = ∑ q ∈ k.primeFactors, primeRank q := by
    rw [sum_mul]
    exact sum_congr rfl fun q hq => hf q ((Nat.le_of_mem_primeFactors hq).trans (by omega))
  have hb : (∑ q ∈ Nat.primesLE (sizeR R), f R q/q)*M ≤ (M^2+M)/2 := by
    rw [sum_mul]
    refine le_trans (b:=∑ q ∈ Nat.primesLE (sizeR R), primeRank q/q) (le_of_eq ?_) ?_
    · exact sum_congr rfl fun q hq => by rw [div_mul_eq_mul_div,hf q (Nat.mem_primesLE.mp hq).1]
    · linarith only [show 2*(∑ q ∈ Nat.primesLE (sizeR R), primeRank q/q) ≤ M^2+M
        from rank_triangle_upper _]
  change _ ≤ (t+t^2)*((M^2+M)/2) + (10*Real.log R+1)*M
  rw [← ha]
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ t+t^2 by positivity),
    mul_le_mul_of_nonneg_right (hh k hk he) hm0.le]
#print axioms rank_moment_upper
end OMA.A277312
