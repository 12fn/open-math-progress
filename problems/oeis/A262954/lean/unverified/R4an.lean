import R4am
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}

open RedLog (pool mem_pool pool_sub)
open Straight (ps w)
def factor (r : ℕ → ℝ) (p : ℕ) := -r p / p

theorem coeff_prod (hr : Suitable Z M r) (hn : 0 < n) (hm : n ≤ M) :
    coeff r (ps 0 M) n =
      ∏ p ∈ pool Z M, (1 + if p ∣ n then -r p else 0) := by
  have ha (p : ℕ) (hp : p ∈ n.primeFactors) : p ∈ ps 0 M := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Straight.mem_ps.mpr ⟨hp.pos,(Nat.le_of_dvd hn hd).trans hm,hp⟩
  have he : coeff r (ps 0 M) n =
      ∏ p ∈ n.primeFactors, (if p ∈ pool Z M then 1-r p else 1) := by
    refine prod_congr rfl fun p hp => ?_
    rw [val,if_pos (ha _ hp)]
    split
    · rfl
    next h =>
      obtain h₁|⟨h₁,h₂,_⟩ := hr p (ha _ hp)
      · rw [h₁,sub_zero]
      obtain ⟨_,hl,ht⟩ := Straight.mem_ps.mp (ha _ hp)
      exact (h (mem_pool.mpr ⟨ht,h₂,hl,h₁⟩)).elim
  rw [he,prod_ite_mem,inter_comm,← prod_ite_mem]
  refine prod_congr rfl fun p hp => ?_
  have ht := (mem_pool.mp hp).1
  by_cases h : p ∣ n
  · rw [if_pos (Nat.mem_primeFactors.mpr ⟨ht,h,hn.ne'⟩),if_pos h,sub_eq_add_neg]
  rw [if_neg (fun hv => h (Nat.mem_primeFactors.mp hv).2.1),if_neg h,add_zero]

theorem coeff_sum (hr : Suitable Z M r) (hn : 0 < n) (hm : n ≤ M) :
    coeff r (ps 0 M) n = ∑ d ∈ (pool Z M).powerset,
      if modulus d ∣ n then ∏ p ∈ d, -r p else 0 := by
  rw [coeff_prod hr hn hm,prod_one_add]
  refine sum_congr rfl fun d hd => ?_
  have he := PairCut.prod_dvd_iff (b:=n) (mem_powerset.mp hd)
  split
  next hv => exact prod_congr rfl fun p hp => if_pos (he.mp hv _ hp)
  next hv =>
    have hh := mt he.mpr hv
    push Not at hh
    obtain ⟨p,hp,ht⟩ := hh
    exact prod_eq_zero hp (if_neg ht)


theorem factor_w (r : ℕ → ℝ) (d : Finset ℕ) :
    w (factor r) d = (∏ p ∈ d, -r p)/(modulus d:ℝ) := by
  rw [w,modulus,Nat.cast_prod,← prod_div_distrib]
  rfl

theorem avg_multiples (hb : 0 < b) (t : ℝ) (X : ℕ) :
    (∑ n ∈ Icc 1 X, (if b ∣ n then t else 0) / n) = t/b * harm (X/b) := by
  simp only [ite_div,zero_div,← sum_filter]
  rw [avg_reindex hb (fun _ => t),avg,harm_eq,sum_div,mul_sum]
  exact sum_congr rfl fun n _ => by ring

theorem avg_expand (hr : Suitable Z M r) (hx : X ≤ M) :
    avg (coeff r (ps 0 M)) X = ∑ d ∈ (pool Z M).powerset,
      w (factor r) d * harm (X/modulus d) := by
  have he (n : ℕ) (hn : n ∈ Icc 1 X) :
      coeff r (ps 0 M) n / n = ∑ d ∈ (pool Z M).powerset,
        (if modulus d ∣ n then ∏ p ∈ d, -r p else 0) / n := by
    rw [coeff_sum hr (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hx),sum_div]
  rw [avg,sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [avg_multiples (Straight.mod_val ((mem_powerset.mp hd).trans (pool_sub ..))),factor_w]

def mixedSum (r : ℕ → ℝ) (Z M X : ℕ) :=
  ∑ d ∈ (pool Z M).powerset, w (factor r) d * tilted X (modulus d)

theorem mixed_eq (hr : Suitable Z M r) (hx : X ≤ M) :
    mixedSum r Z M X =
      (1-mix)*avg (coeff r (ps 0 M)) X + mix*avg (coeff r (ps 0 M)) (X/8) := by
  rw [avg_expand hr hx,avg_expand hr ((Nat.div_le_self ..).trans hx),mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [tilted,Nat.div_div_eq_div_mul]
  ring

theorem mixed_lower (hz : 100 ≤ Z) (hr : Suitable Z M r) (hx : X ≤ M) (hp : 0 < X) :
    1/8 ≤ mixedSum r Z M X := by
  have he : 0 ≤ avg (coeff r (ps 0 M)) (X/8) := by
    rcases Nat.eq_zero_or_pos (X/8) with h|h
    · simp [h]
    exact le_trans (by norm_num) (avg_lower hz hr h)
  rw [mixed_eq hr hx]
  exact le_add_of_le_of_nonneg (le_trans (by norm_num : (1:ℝ)/8 ≤ (1/2)*(1/4))
    (mul_le_mul (by linarith [mix_range.2] : (1:ℝ)/2 ≤ 1-mix) (avg_lower hz hr hp)
      (by norm_num) (by linarith [mix_range.2]))) (mul_nonneg mix_range.1 he)

end
end Uniform


end A262954
