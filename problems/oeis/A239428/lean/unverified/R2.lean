import R1
namespace A239428.Triple
open A239428.Sift
open Nat hiding log
open Finset
open Real (log)

theorem base_log (Y : ℕ) (hy : 1 ≤ Y) :
    base Y * log Y ≤ 1 := by
  have he := product_bound Y hy
  rw [show (∏ p ∈ Y.primesLE, euler p) = base Y^2 from (base_sq Y).symm] at he
  have hd : (base Y * log Y)^2 ≤ 1 := by rw [mul_pow,mul_comm]; exact he
  nlinarith only [hd]

theorem euler_retained {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hc : 8*(primes K Y \ P).card ≤ K) :
    (base K * log Y)^3 ≤ 8 * ∏ p ∈ P, (1+v3 p) := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v3 p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v3_bounds (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v3 p)) * (∏ p ∈ P, unitFactor p)^3 := by
    rw [← prod_pow,← prod_mul_distrib]
    exact one_le_prod fun p h => euler3 (hp p h)
  have h₂ := removed hk hc
  have h₃ := base_log Y (by omega)
  have ht : base Y = (∏ p ∈ primes K Y \ P, unitFactor p) *
      (∏ p ∈ P, unitFactor p) * base K := by
    rw [prod_sdiff hs]
    exact (prod_sdiff (primesLE_mono hy) (f := unitFactor)).symm
  have hu := base_pos K
  have hv : 0 ≤ ∏ p ∈ P, unitFactor p :=
    prod_nonneg fun _ h => (unit_pos (prime_info.mp (hs h)).1).le
  have hl := Real.log_natCast_nonneg Y
  have he : (base K * log Y) * (∏ p ∈ P, unitFactor p) ≤ 2 := by
    rw [ht] at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (∏ p ∈ P, unitFactor p) * base K * log Y by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) he 3
  rw [mul_pow (base K * _)] at hh
  linarith only [mul_le_mul_of_nonneg_left hh h₀,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (base K * log Y)^3 by positivity)]

theorem retained3 {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K) :
    (base K * log Y)^3 ≤ 16 * total v3 P (Y^2) := by
  let F := ∏ p ∈ P, (1+v3 p)
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (v3_bounds (hp p h)).1.le
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 20 * log Y * F ≤
      (∑ D ∈ P.powerset, mass v3 D * log (modulus D)) +
        20 * log Y * total v3 P (Y^2) := by
    have hh : F = ∑ D ∈ P.powerset, mass v3 D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass v3 D := prod_nonneg fun p h =>
      (v3_bounds (hp p (mem_powerset.mp hd h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑((Y^2)^10 : ℕ):ℝ) by positivity)
        (show (↑((Y^2)^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum v3 P (fun p h => ⟨(v3_bounds (hp p h)).1,by have := hp p h;omega⟩)] at hv
  have hc : (∑ p ∈ P, (v3 p / (1+v3 p)) * log p) ≤ 10*log Y := by
    calc
      _ = ∑ p ∈ P, 3*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : (9:ℝ) ≤ p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-3 := by linarith
        unfold v3
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hs.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith
  refine (euler_retained hk hy hs hb).trans ?_
  apply le_of_mul_le_mul_left _ hl
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem sieve3 {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K)
    (hx : Y^80 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 3 ≤ p) :
    A.card * ((base K * log Y)^3) ≤ 32*X := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have ht : Tests v3 P (test v3 A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hs h)).1) (fun _ h => v3_bounds (hp _ h))
    intro p h
    apply cost_aux (v3_bounds (hp p h)).1 (by have := ha p h;omega)
    have hl : (9:ℝ) ≤ p := by exact_mod_cast hp p h
    have hu : ((support A p).card:ℝ)+3 ≤ p := by exact_mod_cast ha p h
    rw [v3, div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-3)]
    nlinarith
  have hd := sieve_bound ht (Y := Y^2) (Nat.one_le_pow 2 Y (by omega))
    (by rwa [← pow_mul]) hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  linarith only [hd,mul_le_mul_of_nonneg_left (retained3 hk hy hs hb)
    (Nat.cast_nonneg (α := ℝ) A.card)]

theorem sieve_three {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K)
    (hx : Y^80 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 3 ≤ p) :
    A.card * (base 8 * log Y)^3 ≤ 2048 * X * (1+10*log K)^3 := by
  have ht := sieve3 hk hy hs hb hx hA ha
  have hl := Real.log_natCast_nonneg K
  have h := pow_le_pow_left₀ (mul_nonneg (base_pos 8).le (Real.log_natCast_nonneg Y))
    (mul_le_mul_of_nonneg_right (base_lower hk) (Real.log_natCast_nonneg Y)) 3
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) A.card),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (1+10*log K)^3 by positivity)]
end A239428.Triple
