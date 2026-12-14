import R4aj
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}

def avg (f : ℕ → ℝ) (X : ℕ) := ∑ n ∈ Icc 1 X, f n / n

@[simp] theorem avg_zero (f : ℕ → ℝ) : avg f 0 = 0 := by simp [avg]

theorem avg_sub (f g : ℕ → ℝ) (X : ℕ) :
    avg (fun n => f n - g n) X = avg f X - avg g X := by
  simp [avg,sub_div,sum_sub_distrib]

theorem avg_diff (r : ℕ → ℝ) (S : Finset ℕ) (p X : ℕ) :
    avg (coeff r (insert p S)) X = avg (coeff r S) X + avg (diff r S p) X := by
  unfold diff
  rw [avg_sub]
  ring

theorem avg_reindex (hp : 0 < p) (f : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ Icc 1 X with p ∣ n, f n / n) =
      avg (fun n => f (p*n)) (X/p) / p := by
  rw [avg,sum_div]
  symm
  refine sum_bij' (fun n _ => p*n) (fun n _ => n/p) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hl,by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hu⟩,dvd_mul_right ..⟩
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) hp,Nat.div_le_div_right hu⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hp
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro n _
    rw [Nat.cast_mul]
    ring

theorem avg_shift (hp : 0 < p) (f : ℕ → ℝ) (X : ℕ) :
    avg (fun n => if p ∣ n then f (n/p) else 0) X = avg f (X/p) / p := by
  rw [avg]
  simp only [ite_div,zero_div,← sum_filter]
  rw [avg_reindex hp (fun n => f (n/p))]
  simp only [Nat.mul_div_cancel_left _ hp]

theorem diff_reindex (hp : p.Prime) (r : ℕ → ℝ) (S : Finset ℕ) (X : ℕ) :
    avg (diff r S p) X = avg (fun n => diff r S p (p*n)) (X/p)/p := by
  rw [← avg_reindex hp.pos,avg]
  symm
  exact sum_subset (filter_subset ..) fun n hn h => by
    rw [diff_off hp (mem_Icc.mp hn).1 (fun hd => h (mem_filter.mpr ⟨hn,hd⟩)),zero_div]


theorem avg_congr (h : ∀ n, 0 < n → f n = g n) (X : ℕ) : avg f X = avg g X :=
  sum_congr rfl fun n hn => by rw [h n (mem_Icc.mp hn).1]

theorem avg_mul (t : ℝ) (f : ℕ → ℝ) (X : ℕ) : avg (fun n => t*f n) X = t*avg f X := by
  simp [avg,mul_sum,mul_div_assoc]

theorem bad_diff (hp : p.Prime) (hs : p ∉ S) (hr : p%4=3) (hv : r p = 2) (X : ℕ) :
    avg (diff r S p) X = avg (diff r S p) (X/p)/p -
      2*avg (coeff r S) (X/p/p)/(p:ℝ)^2 := by
  rw [diff_reindex hp,avg_congr (f:=fun n => diff r S p (p*n))
    (g:=fun n => diff r S p n - 2*(if p ∣ n then coeff r S (n/p) else 0))
    (fun n hn => bad_step hp hn hs hr hv),avg_sub,avg_mul,avg_shift hp.pos]
  ring

theorem zero_diff (hp : p.Prime) (hs : p ∉ S) (hv : r p = 0) (X : ℕ) :
    avg (diff r S p) X =
      (avg (diff r S p) (X/p)+(1-sign4 p)*avg (coeff r S) (X/p))/p := by
  rw [diff_reindex hp,avg_congr (f:=fun n => diff r S p (p*n))
    (g:=fun n => diff r S p n + (1-sign4 p)*coeff r S n)
    (fun n hn => zero_step hp hn hs hv)]
  simp only [avg,add_div,mul_div_assoc,sum_add_distrib,← mul_sum]

theorem good_diff (hp : p.Prime) (hs : p ∉ S) (hv : r p = 0 ∨ p%4=3 ∧ r p = 1)
    (ha : ∀ Y, 0 ≤ avg (coeff r S) Y) (X : ℕ) : 0 ≤ avg (diff r S p) X := by
  rcases hv with hz|⟨hr,ho⟩
  · induction X using Nat.strong_induction_on with
    | h X ih =>
      by_cases h : X=0
      · simp [h]
      rw [zero_diff hp hs hz]
      have hu := ih (X/p) (Nat.div_lt_self (by omega) hp.one_lt)
      exact div_nonneg (add_nonneg hu (mul_nonneg (sub_nonneg.mpr
        ((le_abs_self _).trans (sign4_abs p))) (ha _))) (by positivity)
  rw [diff_reindex hp,avg_congr (f:=fun n => diff r S p (p*n))
    (g:=coeff r S) (fun n hn => one_step hp hn hs hr ho)]
  exact div_nonneg (ha _) (by positivity)


theorem bad_cost (hp : p.Prime) (hs : p ∉ S) (hr : p%4=3) (hv : r p = 2)
    (ha : ∀ Y, |avg (coeff r S) Y| ≤ 3) (X : ℕ) :
    |avg (diff r S p) X| ≤ 12/(p:ℝ)^2 := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases h : X=0
    · rw [h,avg_zero,abs_zero]; positivity
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h₁ := ih (X/p) (Nat.div_lt_self (by omega) hp.one_lt)
    rw [bad_diff hp hs hr hv]
    apply le_trans (abs_sub ..)
    rw [abs_div,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p),abs_of_nonneg (sq_nonneg (p:ℝ))]
    have hb := (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) p)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < 2) h₂)
    apply le_trans (add_le_add hb (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ha _) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)))
    exact le_of_eq (by ring)

end
end Uniform


end A262954
