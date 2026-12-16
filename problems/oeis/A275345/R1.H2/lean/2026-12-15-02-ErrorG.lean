import ScaleG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {n j m r : ℕ} {v u : ℝ}

lemma scaled_bound (s : Multiset ℕ) (hv : 0 ≤ v) (h2 : v ≤ 2) (j : ℕ) :
    scaled s (s.sum+2) v j ≤ 2^(8*(s.sum+2)+1) * (1/2)^j := by
  have hn := rate_nn j
  rw [scaled]
  apply le_trans (mul_le_mul (mul_le_mul (count_exp s j)
    (pow_le_pow_left₀ hv h2 _) (by positivity) (by positivity))
    (pow_le_pow_left₀ hn (rate_decay j) _) (by positivity) (by positivity))
  rw [mul_pow,← pow_mul (1/2 : ℝ),
    show j*(s.sum+2)=s.sum*j+(j+j) by ring,pow_add (1/2 : ℝ),pow_add (1/2 : ℝ)]
  rw [pow_succ (2 : ℝ) j,pow_succ (2 : ℝ) (8*(s.sum+2))]
  rw [← pow_mul (2 : ℝ) 8]
  have hc (k : ℕ) : (2 : ℝ)^k * (1/2)^k = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((2 : ℝ)^(s.sum*j) * (1/2)^(s.sum*j)) * (2^j*(1/2)^j) *
        (2^(8*(s.sum+2))*2*(1/2)^j) := by ring
    _ ≤ _ := by rw [hc,hc,one_mul,one_mul]

lemma scaled_nonneg (s : Multiset ℕ) (n : ℕ) (hv : 0 ≤ v) (j : ℕ) :
    0 ≤ scaled s n v j := by
  have := rate_nn j; unfold scaled; positivity

lemma error_term (hd : s.sum = t.sum) (hv : 0 ≤ v) (h2 : v ≤ 2) (hn : s.sum+2 ≤ n)
    (hj : rate j ≤ 19/20 * rate m) :
    |scaled s n v j - scaled t n v j| ≤
      (2^(8*(s.sum+2)+2) * (19/20*rate m)^(n-(s.sum+2))) * (1/2)^j := by
  have h (a : Multiset ℕ) (ha : a.sum = s.sum) : scaled a n v j ≤
      2^(8*(s.sum+2)+1) * (1/2)^j * (19/20*rate m)^(n-(s.sum+2)) := by
    rw [scaled, show (rate j)^n = (rate j)^(s.sum+2) * (rate j)^(n-(s.sum+2))
      by rw [← pow_add,Nat.add_sub_of_le hn], ← mul_assoc]
    have hh := scaled_bound a hv h2 j
    rw [ha] at hh
    exact mul_le_mul hh (pow_le_pow_left₀ (rate_nn _) hj _) (by have := rate_nn j; positivity)
      (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (scaled_nonneg _ _ hv _),abs_of_nonneg (scaled_nonneg _ _ hv _)]
  apply (add_le_add (h s rfl) (h t hd.symm)).trans
  exact le_of_eq (by ring)


lemma MatchAt.error_sum (h : MatchAt (enlarged s n) (enlarged t n) u)
    (hd : s.sum = t.sum) (hn : s.sum+2 ≤ n)
    (hm : ∀ j, 2 ≤ j → j ≠ m → sigPolyVal s j ≠ sigPolyVal t j →
      rate j ≤ 19/20 * rate m) :
    |scaled s n (u*4^n) m - scaled t n (u*4^n) m| ≤
      2^(8*(s.sum+2)+3) * (19/20*rate m)^(n-(s.sum+2)) := by
  let v := u * 4^n
  let f := fun j => scaled s n v j - scaled t n v j
  have hv : 0 ≤ v := by have := h.hu; unfold v; positivity
  have h1 : HasSum f 0 := by
    simpa only [sub_self] using (scaled_sum h.hs h.sn h.hu h.hv h.es).sub
      (scaled_sum h.ht h.tn h.hu h.hv h.et)
  let K := 2^(8*(s.sum+2)+2) * (19/20*rate m)^(n-(s.sum+2))
  have h2 := h1.sub (hasSum_ite_eq m (f m))
  have hm0 := rate_nn m
  have h3 : ‖0-f m‖ ≤ K * 2 := by
    apply h2.norm_le_of_bounded (half_sum.mul_left K)
    intro j
    change ‖f j - (if j=m then f m else 0)‖ ≤ K * (1/2)^j
    have hk : 0 ≤ K * (1/2)^j := by unfold K; positivity
    split_ifs with hne
    · subst j; rw [sub_self,norm_zero]; exact hk
    rw [sub_zero,Real.norm_eq_abs]
    by_cases he : sigPolyVal s j = sigPolyVal t j
    · simpa [f,scaled,he] using hk
    apply error_term hd hv h.scaled_upper hn
    by_cases hj : 2 ≤ j
    · exact hm _ hj hne he
    interval_cases j
    · norm_num [rate] at *
      positivity
    · exact (he ((sigPolyVal_one s).trans (sigPolyVal_one t).symm)).elim
  rw [zero_sub,norm_neg,Real.norm_eq_abs] at h3
  apply h3.trans
  unfold K
  exact le_of_eq (by ring)

lemma gap_nat {a b : ℕ} (hne : a ≠ b) : 1 ≤ |(a : ℝ)-b| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : (a : ℝ)+1 ≤ b := by exact_mod_cast h
    exact le_trans (by linarith : 1 ≤ -((a : ℝ)-b)) (neg_le_abs _)
  · have hh : (b : ℝ)+1 ≤ a := by exact_mod_cast h
    exact le_trans (by linarith : 1 ≤ (a : ℝ)-b) (le_abs_self _)

lemma main_term (hne : sigPolyVal s m ≠ sigPolyVal t m)
    (hm : m ≤ s.sum+6) (hv : (1/2 : ℝ)^(s.sum+1) ≤ v) (n : ℕ) :
    (1/2 : ℝ)^((s.sum+1)*(s.sum+7)) * (rate m)^n ≤ |scaled s n v m - scaled t n v m| := by
  have hv' : 0 ≤ v := le_trans (by positivity) hv
  have hm0 := rate_nn m
  rw [scaled,scaled, ← sub_mul, ← sub_mul, abs_mul,abs_mul,
    abs_of_nonneg (pow_nonneg hv' _), abs_of_nonneg (pow_nonneg hm0 _),pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (gap_nat hne))
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hv _)
  exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by omega)

end
end Granvik
