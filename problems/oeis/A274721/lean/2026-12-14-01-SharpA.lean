import Check3
namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Near Polynomial

def A₀ := -(α^109)
def d := A₀ - 1
theorem unit_a : ‖A₀‖ = 1 := by rw [A₀,norm_neg,norm_pow,norm_alpha,one_pow]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem return_calc :
    let z := -(J^109) - star J^109
    (17:ℤ)^109 ≤ 580^2*z.norm ∧ 579^2*z.norm ≤ 17^109 := by
  decide +kernel

set_option exponentiation.threshold 2000 in
theorem return_est : (1:ℝ) ≤ 580*‖d‖ ∧ 579*‖d‖ ≤ 1 := by
  have h := return_calc
  let z := -(J^109) - star J^109
  have h' : (17:ℝ)^109 ≤ 580^2*(z.norm:ℝ) ∧
      (579:ℝ)^2*(z.norm:ℝ) ≤ 17^109 := by exact_mod_cast h
  have e : z.norm = ‖d‖^2 * (17:ℝ)^109 := by
    have e' : ι z = d * ι (star J)^109 := by
      rw [show z = _ from rfl,map_sub,map_neg,map_pow,map_pow,d,A₀,α,div_pow]
      have := pibar_ne
      field_simp
    rw [← mag_sq]
    change ‖ι z‖^2 = _
    rw [e',norm_mul,mul_pow,norm_pow,length_star,← pow_mul,Nat.mul_comm 109,
      pow_mul,norm_pi]
  rw [e,← mul_assoc,← mul_assoc] at h'
  have p : (0:ℝ)<17^109 := by positivity
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (le_mul_iff_one_le_left p).mp h'.1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (mul_le_iff_le_one_left p).mp h'.2


theorem d_ne : d ≠ 0 := by
  intro h
  have e := return_est.1
  norm_num [h] at e

theorem a_ne : A₀ ≠ 0 := norm_pos_iff.mp (by rw [unit_a]; norm_num)

theorem a_one : A₀ ≠ 1 := sub_ne_zero.mp d_ne

theorem diff_w {n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1) :
    ‖twist n c - 1‖ * (103/25)^n ≤ 2 := by
  have e := congrArg (fun z : ℂ => ‖z‖) (delta_identity n h)
  simp only [delta,norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,
    norm_pow] at e
  refine le_trans ?_ (le_of_eq e)
  have h1 : 1 ≤ ‖ι c‖ := mag_lb (norm_short h)
  have h2 : 103/25 ≤ ‖ι J‖ := by nlinarith [norm_pi,norm_nonneg (ι J)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) h2 n).trans
    (le_mul_of_one_le_right (by positivity) h1)) (norm_nonneg _)

theorem tiny {K n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1)
    (hn : 9*K+9 ≤ n) {j : ℕ} (hj : j < 64) :
    ‖twist n c ^ j - 1‖ * (580^2)^K ≤ 1 := by
  have e : (j:ℝ) * 2 ≤ (103/25:ℝ)^9 := by
    have : (j:ℝ) < 64 := by exact_mod_cast hj
    linarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (103/25:ℝ)^9 by positivity)
  rw [one_mul,mul_assoc]
  have f : ((580:ℝ)^2)^K * (103/25:ℝ)^9 ≤ (103/25:ℝ)^n := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num) hn)
    rw [pow_add,pow_mul]
    gcongr
    norm_num
  calc
    _ ≤ ((j:ℝ)*‖twist n c - 1‖)*(103/25:ℝ)^n :=
      mul_le_mul (diff_pow _ (norm_w h) _) f (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (diff_w h)
      (by positivity : (0:ℝ) ≤ j)).trans e

def M (e : ℕ) : ℝ := (3/2:ℝ)^e
def v : ℝ := 2*‖d‖
theorem M_pos (e : ℕ) : 0 < M e := by unfold M; positivity
theorem v_pos : 0 < v := mul_pos (by norm_num) (norm_pos_iff.mpr d_ne)
theorem v_up : v * 102 ≤ 1/2 := by unfold v; linarith [return_est.2]
theorem v_low : 2 ≤ (580:ℝ) * v := by unfold v; linarith [return_est.1]

variable {K e h : ℕ}

theorem bin_bound (e t : ℕ) : ‖bin e t‖ ≤ M e * 2^t := by
  have b := bin_major e t (show 0 ≤ (1/2:ℝ) by norm_num)
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at b
  simpa only [M,show (2:ℝ)⁻¹+1=3/2 by norm_num] using b

def term (K e h t : ℕ) := shift K t h * d^t * bin e t

theorem term_high (hh : h ≤ K) (u : ℕ) :
    ‖term K e h (K+h+u)‖ ≤ M e * U K * v^(K+h) * (1/2:ℝ)^u := by
  rw [term,shift_high (by omega : K ≤ K+h+u),show K+h+u-K=h+u by omega,
    norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ U K * 102^u * ‖d‖^(K+h+u) * (M e * 2^(K+h+u)) := by
      have := M_pos e
      have := U_ge K
      gcongr
      · exact high_bound hh _
      · exact bin_bound e _
    _ = M e * U K * v^(K+h) * (v * 102)^u := by
      rw [v,pow_add _ (K+h),pow_add _ (K+h)]
      simp only [mul_pow]
      ring
    _ ≤ _ := by
      have := M_pos e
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

theorem tail_bound (hh : h ≤ K) :
    ‖totalTerm K e h - firstTerm K e h‖ ≤ 2 * M e * U K * v^(K+h) := by
  rw [tail_identity]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range (e+1)) (fun u _ => term_high (e:=e) hh u)).trans ?_
  rw [← Finset.mul_sum]
  have := M_pos e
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


theorem factor_bound (hk : 0 < K) (hh : h ≤ K)
    (a : ℕ) :
    ‖factor K h a * (A₀^e * bin e a)‖ ≤ 4^K * M e * (1/2:ℝ)^a := by
  rw [factor,norm_mul,norm_mul,norm_pow,norm_div,norm_mul,norm_pow,unit_a,one_pow,
    div_one,one_mul]
  have := M_pos e
  calc
    _ ≤ (4:ℝ)^K * ‖d‖^a * (M e * 2^a) := by
      gcongr
      · exact shift_bound hk (by omega)
      · exact bin_bound e _
    _ = 4^K * M e * v^a := by rw [v,mul_pow]; ring
    _ ≤ _ := by
      have := v_pos
      gcongr
      linarith [v_up]

theorem total_bound (hk : 0 < K) (hh : h ≤ K) :
    ‖totalTerm K e h‖ ≤ 2 * 4^K * M e := by
  rw [← total_identity]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range (h+1)) (fun u _ =>
    factor_bound (e:=e) hk hh u)).trans ?_
  rw [← Finset.mul_sum]
  have := M_pos e
  exact (mul_le_mul_of_nonneg_left (half_geom (h+1)) (by positivity)).trans_eq (by ring)

theorem error_scale {t : ℝ} (ht : t * ((580:ℝ)^2)^K ≤ 1) (hh : h ≤ K) :
    t * 4^K ≤ v^(K+h) := by
  have hv := v_pos
  have hv' : v ≤ 1 := by linarith [v_up]
  calc
    _ ≤ v^(2*K) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((580:ℝ)^2)^K by positivity)
      rw [mul_right_comm,pow_mul,← mul_pow]
      apply le_trans (mul_le_of_le_one_left (by positivity) ht)
      apply pow_le_pow_left₀ (by norm_num)
      rw [← mul_pow,mul_comm v]
      nlinarith [v_low]
    _ ≤ _ := pow_le_pow_of_le_one hv.le hv' (by omega)

def tailSize (K e h : ℕ) : ℝ := 4 * M e * U K * v^(K+h)

theorem combined_bound {n j : ℕ} {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 7 ≤ K) (hn : 9*K+9 ≤ n) (hh : h ≤ K) (hj : j < 64) :
    ‖twist n c ^ j * totalTerm K e h - firstTerm K e h‖ ≤ tailSize K e h := by
  rw [show twist n c ^ j * totalTerm K e h - firstTerm K e h =
    (twist n c ^ j - 1) * totalTerm K e h + (totalTerm K e h - firstTerm K e h) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have e1 := error_scale (tiny sc hn hj) hh
  have hM := M_pos e
  have hU := U_ge K
  have hv := v_pos
  have e2 : ‖twist n c ^ j - 1‖ * ‖totalTerm K e h‖ ≤ 2 * M e * U K * v^(K+h) := by
    calc
      _ ≤ ‖twist n c ^ j - 1‖ * (2 * 4^K * M e) :=
        mul_le_mul_of_nonneg_left (total_bound (e:=e) (by omega) hh) (norm_nonneg _)
      _ = 2 * M e * (‖twist n c ^ j - 1‖ * 4^K) := by ring
      _ ≤ 2 * M e * v^(K+h) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hU) (by positivity)
  unfold tailSize
  exact (add_le_add e2 (tail_bound (e:=e) hh)).trans_eq (by ring)

end
end OMA.A274721.Sharp
