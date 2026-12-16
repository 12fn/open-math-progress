import ThreeDone
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


lemma ladder_last_step (s : Multiset ℕ) (a : ℕ) :
    ((a:ℤ)+1) * ladder ((a+1) ::ₘ s) ((a+1) ::ₘ s).sum =
    (((a ::ₘ s).sum : ℤ)+1) * ladder (a ::ₘ s) (a ::ₘ s).sum := by
  have hd : ((a+1) ::ₘ s).sum = (a ::ₘ s).sum+1 := by simp;omega
  rw [hd,ladder_step,ladder_end (a ::ₘ s) (by omega),mul_zero,zero_add,Nat.cast_add_one]

lemma binom_induct {a k d : ℕ} (ha : a ≤ d) (hk : k ≤ d) :
    ((a:ℤ)+1+((k+1:ℕ):ℤ)) * d.choose (k+1) + ((k+1:ℕ):ℤ)*d.choose k ≤
    ((d:ℤ)+1) * (d+1).choose (k+1) := by
  rw [Nat.choose_succ_succ,Nat.cast_add]
  have hx := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq d k)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk] at hx ⊢
  have he : (a:ℤ) ≤ d := by exact_mod_cast ha
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℤ) (d.choose (k+1)))]

lemma ladder_binom (s : Multiset ℕ) (k : ℕ) :
    ladder s k ≤ (s.sum.choose k : ℤ) * ladder s s.sum := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [ladder_zero]
    | succ k => rw [ladder_end _ (by simp)];simp
  | cons a s ih =>
    induction a generalizing k with
    | zero =>
      have hh : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
      simpa [ladder,hh] using ih k
    | succ a hi =>
      have hd : ((a+1) ::ₘ s).sum = (a ::ₘ s).sum+1 := by simp;omega
      have ha : a ≤ (a ::ₘ s).sum := by simp
      cases k with
      | zero =>
        rw [ladder_zero,Nat.choose_zero_right,Nat.cast_one,one_mul]
        exact_mod_cast ladder_big ((a+1) ::ₘ s)
      | succ k =>
        by_cases hk : k ≤ (a ::ₘ s).sum
        · apply le_of_mul_le_mul_left _ (show 0 < (a : ℤ)+1 by positivity)
          rw [mul_left_comm _ (_ : ℤ) (ladder _ _),ladder_last_step,ladder_step,hd]
          refine (add_le_add
            (mul_le_mul_of_nonneg_left (hi (k+1)) (by positivity))
            (mul_le_mul_of_nonneg_left (hi k) (by positivity))).trans ?_
          apply le_trans (b := ((((a:ℤ)+1+((k+1:ℕ):ℤ)) * (a ::ₘ s).sum.choose (k+1)
            + ((k+1:ℕ):ℤ)*(a ::ₘ s).sum.choose k) * ladder (a ::ₘ s) (a ::ₘ s).sum))
          · exact le_of_eq (by ring)
          apply (mul_le_mul_of_nonneg_right (binom_induct ha hk) (ladder_nn _ _)).trans
          exact le_of_eq (by ring)
        · rw [ladder_end _ (by omega),Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]


lemma denom_pos (s : Multiset ℕ) : 0 < (denominator s : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp [denominator]
  | cons a s ih =>
    rw [show denominator (a ::ₘ s) = a.factorial * denominator s by simp [denominator],
      Nat.cast_mul]
    exact mul_pos (by positivity) ih

lemma ladder_cons_top (s : Multiset ℕ) (a : ℕ) :
    ladder (a ::ₘ s) (a ::ₘ s).sum = ((a+s.sum).choose s.sum : ℤ) * ladder s s.sum := by
  have h := top_count (a ::ₘ s)
  have h0 := top_count s
  rw [gen_at_one] at h h0
  apply mul_right_cancel₀ (denom_pos (a ::ₘ s)).ne'
  refine h.trans ?_
  have he := Nat.choose_mul_factorial_mul_factorial (by omega : s.sum ≤ a+s.sum)
  rw [Nat.add_sub_cancel] at he
  rw [Multiset.sum_cons,← he,Nat.cast_mul,Nat.cast_mul,
    show denominator (a ::ₘ s) = a.factorial * denominator s by simp [denominator],Nat.cast_mul,
    ← h0]
  unfold ladder
  ring

lemma ladder_card (s : Multiset ℕ) :
    (ladder s s.sum : ℝ) ≤ (s.card : ℝ)^s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [ladder_zero]
  | cons a s ih =>
    rw [ladder_cons_top,Int.cast_mul,Int.cast_natCast,Multiset.card_cons,Nat.cast_add_one,
      Multiset.sum_cons,add_pow]
    apply le_trans (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))
    have h := Finset.single_le_sum (s := Finset.range (a+s.sum+1))
      (f := fun i => (s.card : ℝ)^i * 1^(a+s.sum-i) * (a+s.sum).choose i)
      (by intros;positivity) (show s.sum ∈ Finset.range (a+s.sum+1) by
        rw [Finset.mem_range];omega)
    simpa only [one_pow,mul_one,mul_comm ((a+s.sum).choose s.sum : ℝ)] using h

lemma head_tower_card (s : Multiset ℕ) (a : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖tower (ladder s) a s.sum z‖ ≤ 3^s.sum * (ladder (a ::ₘ s) (a ::ₘ s).sum : ℝ) := by
  rw [show (3:ℝ)=1+2 by norm_num,add_pow,Finset.sum_mul,ladder_cons_top,Int.cast_mul,
    Int.cast_natCast,tower]
  apply le_trans (norm_sum_le _ _)
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hi := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hh : (a+k).choose k ≤ (a+s.sum).choose s.sum := by
    rw [← Nat.choose_symm_add (a := a) (b := k), ← Nat.choose_symm_add (a := a) (b := s.sum)]
    exact Nat.choose_le_choose _ (by omega)
  have hl : (ladder s k : ℝ) ≤ (s.sum.choose k : ℝ) * ladder s s.sum := by
    rw [← Int.cast_natCast (R := ℝ),← Int.cast_mul,Int.cast_le]
    exact ladder_binom s k
  have htop := ladder_big s
  rw [norm_mul,norm_mul,ladder_norm,Complex.norm_natCast,norm_pow,one_pow]
  have ht : 0 ≤ (ladder s s.sum : ℝ) := by linarith
  have hm := mul_le_mul hl (Nat.cast_le (α := ℝ) |>.mpr hh) (by positivity) (by positivity)
  have hp := mul_le_mul hm (pow_le_pow_left₀ (norm_nonneg _) hz (s.sum-k)) (by positivity) (by positivity)
  exact hp.trans (le_of_eq (by ring))

end
end Granvik
