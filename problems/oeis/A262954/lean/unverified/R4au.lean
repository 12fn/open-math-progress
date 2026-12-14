import R4at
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
open ArithmeticFunction

theorem coeff_abs (hr : Suitable Z M r) (hn : 0 < n) (hm : n ≤ M) :
    |coeff r (ps 0 M) n| ≤ 1 := by
  rw [coeff_prod hr hn hm,abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  have hw := size_rate hr hp
  rw [abs_le]
  split <;> constructor <;> linarith

theorem mult_sum (hb : 0 < b) (f : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ Icc 1 X with b ∣ n, f n) = ∑ k ∈ Icc 1 (X/b), f (b*k) := by
  symm
  refine sum_bij' (fun k _ => b*k) (fun n _ => n/b) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hb hl,by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hb).mp hu⟩,dvd_mul_right ..⟩
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) hb,Nat.div_le_div_right hu⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hb
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2

theorem twisted_num (hd : d ⊆ pool 3 M) (r : ℕ → ℝ) :
    sign12 (modulus d) * (∏ p ∈ d, -r p) = w r d := by
  rw [sign12_prod,← prod_mul_distrib]
  exact prod_congr rfl fun p hp => by rw [sign12_prime (hd hp)]; ring

theorem twist_id (hr : Suitable 3 M r) (hx : X ≤ M) :
    ∑ n ∈ Icc 1 X, sign12 n * coeff r (ps 0 M) n =
      ∑ d ∈ (pool 3 M).powerset, w r d * walk12 (X/modulus d) := by
  have he (n : ℕ) (hn : n ∈ Icc 1 X) :
      sign12 n * coeff r (ps 0 M) n = ∑ d ∈ (pool 3 M).powerset,
        if modulus d ∣ n then sign12 n * (∏ p ∈ d, -r p) else 0 := by
    rw [coeff_sum hr (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hx),mul_sum]
    simp only [mul_ite,mul_zero]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hs := mem_powerset.mp hd
  rw [← sum_filter,mult_sum (Straight.mod_val (hs.trans (pool_sub ..))),← walk12_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sign12_mul,mul_right_comm,twisted_num hs]


def massUp (r : ℕ → ℝ) (M X : ℕ) :=
  ∑ d ∈ (pool 3 M).powerset, if modulus d ≤ X then w r d else 0

theorem walk_le (hr : Suitable 3 M r) (hx : X ≤ M) :
    ∑ d ∈ (pool 3 M).powerset, w r d * walk12 (X/modulus d) ≤ ((X:ℝ)+2)/3 := by
  rw [← twist_id hr hx]
  apply le_trans _ (count6_le X)
  rw [← sign12_count]
  refine sum_le_sum fun n hn => ?_
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (coeff_abs hr (mem_Icc.mp hn).1
    ((mem_Icc.mp hn).2.trans hx))

theorem mass_recur (hr : Suitable 3 M r) (hx : X ≤ M) :
    massUp r M X ≤ ((X:ℝ)+2)/3 + massUp r M (X/11) := by
  apply le_trans _ (add_le_add_left (walk_le hr hx) _)
  rw [massUp,massUp,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hn := num_nn hr (mem_powerset.mp hd)
  have hp := Straight.mod_val ((mem_powerset.mp hd).trans (pool_sub ..))
  have hh := mul_nonneg hn (walk12_nn (X/modulus d))
  by_cases h : modulus d ≤ X/11
  · rw [if_pos h,if_pos (h.trans (Nat.div_le_self ..))]
    exact le_add_of_nonneg_left hh
  rw [if_neg h,add_zero]
  split
  next hu =>
    have ht := Nat.div_pos hu hp
    have hl : X / modulus d < 11 := by
      rw [Nat.div_lt_iff_lt_mul hp,mul_comm]
      exact lt_of_not_ge (fun he => h ((Nat.le_div_iff_mul_le (by decide : 0 < 11)).mpr he))
    exact le_mul_of_one_le_right hn (walk12_ge ht hl)
  exact hh

theorem mass_zero (r : ℕ → ℝ) (M : ℕ) : massUp r M 0 = 0 := by
  refine sum_eq_zero fun d hd => ?_
  exact if_neg (not_le.mpr (Straight.mod_val ((mem_powerset.mp hd).trans (pool_sub ..))))


theorem mass_all (hr : Suitable 3 M r) (hx : X ≤ M) : massUp r M X ≤ X := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    rcases Nat.eq_zero_or_pos X with h|h
    · rw [h,mass_zero,Nat.cast_zero]
    have hl := (mass_recur hr hx).trans
      (add_le_add_right (ih (X/11) (Nat.div_lt_self h (by decide)) ((Nat.div_le_self ..).trans hx)) _)
    apply hl.trans
    by_cases ht : X < 11
    · rw [Nat.div_eq_of_lt ht,Nat.cast_zero]
      linarith only [show (1:ℝ) ≤ X by exact_mod_cast h]
    have hv : (11:ℝ) ≤ X := by exact_mod_cast (show 11 ≤ X by omega)
    have hu : ((X/11:ℕ):ℝ)*11 ≤ X := by exact_mod_cast Nat.div_mul_le_self X 11
    linarith only [hu,hv]

theorem mass_half (hr : Suitable 3 M r) (hm : 8 ≤ M) : total r 3 M ≤ (M:ℝ)/2 := by
  have he : total r 3 M = massUp r M M := by rw [total,short,sum_filter,massUp]
  rw [he]
  apply le_trans ((mass_recur hr le_rfl).trans
    (add_le_add_right (mass_all hr (Nat.div_le_self M 11)) _))
  by_cases ht : M < 11
  · rw [Nat.div_eq_of_lt ht,Nat.cast_zero]
    linarith only [show (8:ℝ) ≤ M by exact_mod_cast hm]
  have hv : (11:ℝ) ≤ M := by exact_mod_cast (show 11 ≤ M by omega)
  have hu : ((M/11:ℕ):ℝ)*11 ≤ M := by exact_mod_cast Nat.div_mul_le_self M 11
  linarith only [hu,hv]

end
end Uniform


end A262954
