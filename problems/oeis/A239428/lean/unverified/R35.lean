import R34
namespace A239428.Translates
open A239428.Sift
open Triple (unitFactor base unit_pos base_pos)
open Finset
open Real (log)

theorem keep {K Y s : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : 1 ≤ s) (hd : 2*s ≤ K) (hP : P ⊆ primes K Y) :
    (∏ p ∈ P, (1+v s p)) ≤ 2 * total (v s) P (Y^s) := by
  let F := ∏ p ∈ P, (1+v s p)
  have hp (p) (h : p ∈ P) : 2*s < p := hd.trans_lt (prime_info.mp (hP h)).2.1
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (v_bounds hs (hp p h)).1.le
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 10 * s * log Y * F ≤
      (∑ D ∈ P.powerset, mass (v s) D * log (modulus D)) +
        10 * s * log Y * total (v s) P (Y^s) := by
    have hh : F = ∑ D ∈ P.powerset, mass (v s) D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hD
    have hn : 0 ≤ mass (v s) D := prod_nonneg fun p h =>
      (v_bounds hs (hp p (mem_powerset.mp hD h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑((Y^s)^10 : ℕ):ℝ) by positivity)
        (show (↑((Y^s)^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum (v s) P (fun p h => ⟨(v_bounds hs (hp p h)).1,
    by have := (prime_info.mp (hP h)).2.1;omega⟩)] at hv
  have hc : (∑ p ∈ P, (v s p / (1+v s p)) * log p) ≤ 5*s*log Y := by
    calc
      _ = ∑ p ∈ P, s*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : 2*(s:ℝ) < p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-s := by linarith
        have hp' : (0:ℝ)<p := by linarith
        unfold v
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hP.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) s),
          show 0 ≤ (s:ℝ)*log Y by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)*log Y by positivity)
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem general_bound {K Y s X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : 1 ≤ s) (hd : 2*s ≤ K) (hP : P ⊆ primes K Y)
    (hc : 1/2 ≤ ∏ p ∈ primes K Y \ P, unitFactor p)
    (hx : (Y^s)^40 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + s ≤ p) :
    A.card * (base 8 * log Y)^s ≤ 4*X * (8*(1+10*log K))^s := by
  have hp (p) (h : p ∈ P) : 2*s < p := hd.trans_lt (prime_info.mp (hP h)).2.1
  have ht : Tests (v s) P (test (v s) A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hP h)).1) (fun _ h => v_bounds hs (hp _ h))
    intro p h
    apply cost_aux (v_bounds hs (hp p h)).1 (by have := ha p h;omega)
    have hl : 2*(s:ℝ)<p := by exact_mod_cast hp p h
    have hu : ((support A p).card:ℝ)+s ≤ p := by exact_mod_cast ha p h
    rw [v,div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-s)]
    nlinarith
  have he := sieve_bound ht (Nat.one_le_pow s Y (by omega))
    hx hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  have hw := euler hk hy hs hd hP hc
  have hm := keep hk hy hs hd hP
  have h₀ := Real.log_natCast_nonneg K
  have h₁ := Real.log_natCast_nonneg Y
  have h₂ := base_pos 8
  calc
    _ ≤ A.card * (4*(1+10*log K) * (base K * log Y))^s := by
      rw [← mul_assoc (4 * _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (Triple.base_lower hk) h₁) _) (by positivity)
    _ = (4*(1+10*log K))^s * (A.card * (base K * log Y)^s) := by rw [mul_pow (4*_)]; ring
    _ ≤ (4*(1+10*log K))^s * (2^s * (4*X)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := hw.trans (mul_le_mul_of_nonneg_left hm (by positivity))
      linarith only [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2^s by positivity),
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) A.card)]
    _ = _ := by
      rw [← mul_assoc,← mul_pow,show 4*(1+10*log K)*2=8*(1+10*log K) by ring,mul_comm]
end A239428.Translates
