import Near
namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation

def M (K : ℕ) : ℝ := (5/2:ℝ)^K
def U (K : ℕ) : ℝ := (101/100:ℝ)^K
def v : ℝ := 16*‖d‖

theorem M_pos (K : ℕ) : 0 < M K := by unfold M; positivity
theorem U_ge (K : ℕ) : 1 ≤ U K := one_le_pow₀ (by norm_num)
theorem v_pos : 0 < v := mul_pos (by norm_num) (norm_pos_iff.mpr d_ne)
theorem v_up : v * 102 ≤ 1/2 := by unfold v; linarith [return_est.2]
theorem v_low : 1 ≤ (4:ℝ)^6 * v := by unfold v; linarith [return_est.1]

theorem bin_major (e t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖bin e t‖ * r^t ≤ (r+1)^e := by
  by_cases ht : t ≤ e
  · rw [add_pow]
    have h := Finset.single_le_sum
      (f:=fun j => r^j * (1:ℝ)^(e-j) * (e.choose j:ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
    rw [bin,Complex.norm_natCast,mul_comm]
    simpa only [one_pow,mul_one] using h
  · rw [bin,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,norm_zero,zero_mul]
    positivity

variable {K e h : ℕ}

theorem bin_bound (he : e ≤ 15*K) (t : ℕ) : ‖bin e t‖ ≤ M K * 16^t := by
  have b := bin_major e t (show 0 ≤ (1/16:ℝ) by norm_num)
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((16:ℝ)⁻¹+1)^(15*K) := pow_le_pow_right₀ (by norm_num) he
    _ ≤ M K := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem high_bound (hh : h ≤ K) (u : ℕ) : ‖bin (h+u) h‖ ≤ U K * 102^u := by
  have H := bin_major (h+u) h (show (0:ℝ) ≤ 101 by norm_num)
  rw [show (101:ℝ)+1 = 102 by norm_num,pow_add] at H
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<101^h)
  refine H.trans ?_
  rw [mul_right_comm (U K)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← div_le_iff₀ (by positivity),← div_pow]
  exact (pow_le_pow_left₀ (by positivity) (by norm_num : (102/101:ℝ)≤101/100) h).trans
    (pow_le_pow_right₀ (by norm_num) hh)

theorem half_geom (m : ℕ) : ∑ i ∈ Finset.range m, (1/2:ℝ)^i ≤ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ',pow_zero]
    simp only [pow_succ',← Finset.mul_sum]
    linarith

def term (K e h t : ℕ) := shift K t h * d^t * bin e t

theorem term_high (he : e ≤ 15*K) (hh : h ≤ K) (u : ℕ) :
    ‖term K e h (K+h+u)‖ ≤ M K * U K * v^(K+h) * (1/2:ℝ)^u := by
  rw [term,shift_high (by omega : K ≤ K+h+u),show K+h+u-K=h+u by omega,
    norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ U K * 102^u * ‖d‖^(K+h+u) * (M K * 16^(K+h+u)) := by
      have := M_pos K
      have := U_ge K
      gcongr
      · exact high_bound hh _
      · exact bin_bound he _
    _ = M K * U K * v^(K+h) * (v * 102)^u := by
      rw [v,pow_add _ (K+h),pow_add _ (K+h)]
      simp only [mul_pow]
      ring
    _ ≤ _ := by
      have := M_pos K
      have := U_ge K
      have := v_pos
      gcongr
      exact v_up


def totalTerm (K e h : ℕ) := ∑ t ∈ Finset.range (e+1), term K e h t
def firstTerm (K e h : ℕ) := ∑ t ∈ Finset.range K, term K e h t

theorem tail_identity (K e h : ℕ) :
    totalTerm K e h - firstTerm K e h =
      ∑ i ∈ Finset.range (e+1), term K e h (K+h+i) := by
  have a : totalTerm K e h = ∑ t ∈ Finset.range (K+h+(e+1)), term K e h t := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t _ ht
    simp only [Finset.mem_range] at ht
    simp [term,bin,Nat.choose_eq_zero_of_lt (by omega : e<t)]
  have b : firstTerm K e h = ∑ t ∈ Finset.range (K+h), term K e h t := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t ht ht'
    simp only [Finset.mem_range] at ht ht'
    rw [term,shift_high (by omega),bin,Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [a,b,Finset.sum_range_add _ (K+h),add_sub_cancel_left]

theorem tail_bound (he : e ≤ 15*K) (hh : h ≤ K) :
    ‖totalTerm K e h - firstTerm K e h‖ ≤ 2 * M K * U K * v^(K+h) := by
  rw [tail_identity]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range (e+1)) (fun u _ => term_high he hh u)).trans ?_
  rw [← Finset.mul_sum]
  have := M_pos K
  have := U_ge K
  have := v_pos
  exact (mul_le_mul_of_nonneg_left (half_geom (e+1)) (by positivity)).trans_eq (by ring)

theorem expand_bin (e a : ℕ) :
    (d/A₀)^a * (A₀^e * bin e a) =
    ∑ t ∈ Finset.range (e+1), bin t a * d^t * bin e t := by
  by_cases h : a ≤ e
  · have eq : (d/A₀)^a * (A₀^e * bin e a) = d^a * bin e a * A₀^(e-a) := by
      rw [div_pow,show A₀^e = A₀^a * A₀^(e-a) by rw [← pow_add,Nat.add_sub_of_le h]]
      have := a_ne
      field_simp
    have first : ∑ t ∈ Finset.range a, bin t a * d^t * bin e t = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp [bin,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp ht)]
    rw [eq,show e+1=a+(e-a+1) by omega,Finset.sum_range_add,first,zero_add]
    rw [show A₀^(e-a) = (d+1)^(e-a) by rw [d,sub_add_cancel],add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have b : bin e (a+j)*bin (a+j) a = bin e a * bin (e-a) j := by
      unfold bin
      exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul (n:=e) (s:=a) (k:=a+j) (by omega)) :
        e.choose (a+j)*(a+j).choose a = e.choose a*(e-a).choose j)
    rw [one_pow,mul_one,pow_add]
    unfold bin at *
    linear_combination -(d^a * d^j) * b
  · have a' : e < a := by omega
    rw [bin,Nat.choose_eq_zero_of_lt a',Nat.cast_zero,mul_zero,mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    have := Finset.mem_range.mp ht
    simp [bin,Nat.choose_eq_zero_of_lt (by omega : t<a)]

def factor (K h a : ℕ) := shift K 0 (h-a) * (d/A₀)^a

theorem total_identity (K e h : ℕ) :
    ∑ a ∈ Finset.range (h+1), factor K h a * (A₀^e * bin e a) = totalTerm K e h := by
  simp only [factor,mul_assoc (shift K 0 _),expand_bin,Finset.mul_sum]
  rw [Finset.sum_comm,totalTerm]
  apply Finset.sum_congr rfl
  intro t _
  rw [term,← shift_vand,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring


theorem factor_bound (he : e ≤ 15*K) (hk : 0 < K) (hh : h ≤ K)
    (a : ℕ) :
    ‖factor K h a * (A₀^e * bin e a)‖ ≤ 4^K * M K * (1/2:ℝ)^a := by
  rw [factor,norm_mul,norm_mul,norm_pow,norm_div,norm_mul,norm_pow,unit_a,one_pow,
    div_one,one_mul]
  have := M_pos K
  calc
    _ ≤ (4:ℝ)^K * ‖d‖^a * (M K * 16^a) := by
      gcongr
      · exact shift_bound hk (by omega)
      · exact bin_bound he _
    _ = 4^K * M K * v^a := by rw [v,mul_pow]; ring
    _ ≤ _ := by
      have := v_pos
      gcongr
      linarith [v_up]

theorem total_bound (he : e ≤ 15*K) (hk : 0 < K) (hh : h ≤ K) :
    ‖totalTerm K e h‖ ≤ 2 * 4^K * M K := by
  rw [← total_identity]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range (h+1)) (fun u _ =>
    factor_bound he hk hh u)).trans ?_
  rw [← Finset.mul_sum]
  have := M_pos K
  exact (mul_le_mul_of_nonneg_left (half_geom (h+1)) (by positivity)).trans_eq (by ring)

theorem error_scale {t : ℝ} (ht : t * 4^(13*K) ≤ 1) (hh : h ≤ K) :
    t * 4^K ≤ v^(K+h) := by
  have hv := v_pos
  have hv' : v ≤ 1 := by linarith [v_up]
  calc
    _ ≤ v^(2*K) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4^(12*K) by positivity)
      rw [mul_assoc,← pow_add,show K+12*K=13*K by omega,
        show 12*K=6*(2*K) by omega,pow_mul _ 6,← mul_pow,mul_comm v]
      exact ht.trans (one_le_pow₀ v_low)
    _ ≤ _ := pow_le_pow_of_le_one hv.le hv' (by omega)

def tailSize (K h : ℕ) : ℝ := 4 * M K * U K * v^(K+h)

theorem combined_bound {n j : ℕ} {c : GaussianInt} (sc : Short n c)
    (he : e ≤ 15*K) (hk : 7 ≤ K) (hn : 14*K ≤ n) (hh : h ≤ K) (hj : j < 1900) :
    ‖twist n c ^ j * totalTerm K e h - firstTerm K e h‖ ≤ tailSize K h := by
  rw [show twist n c ^ j * totalTerm K e h - firstTerm K e h =
    (twist n c ^ j - 1) * totalTerm K e h + (totalTerm K e h - firstTerm K e h) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have e1 := error_scale (tiny sc hk hn hj) hh
  have hM := M_pos K
  have hU := U_ge K
  have hv := v_pos
  have e2 : ‖twist n c ^ j - 1‖ * ‖totalTerm K e h‖ ≤ 2 * M K * U K * v^(K+h) := by
    calc
      _ ≤ ‖twist n c ^ j - 1‖ * (2 * 4^K * M K) :=
        mul_le_mul_of_nonneg_left (total_bound he (by omega) hh) (norm_nonneg _)
      _ = 2 * M K * (‖twist n c ^ j - 1‖ * 4^K) := by ring
      _ ≤ 2 * M K * v^(K+h) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hU) (by positivity)
  unfold tailSize
  exact (add_le_add e2 (tail_bound he hh)).trans_eq (by ring)

end
end OMA.A274721.Near

