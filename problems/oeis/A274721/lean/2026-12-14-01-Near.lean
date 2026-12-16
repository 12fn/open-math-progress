import Check2
namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation Polynomial ComplexConjugate
def A₀ := α^1821
def d := A₀ - 1
theorem norm_pi : ‖ι J‖ ^ 2 = 17 := by
  rw [length_eq, Real.sq_sqrt (by norm_num)]
theorem norm_alpha : ‖α‖ = 1 := by
  rw [α,norm_div,length_star,div_self (norm_ne_zero_iff.mpr pi_ne)]
theorem unit_a : ‖A₀‖ = 1 := by rw [A₀,norm_pow,norm_alpha,one_pow]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem return_calc :
    let z := J^1821 - star J^1821
    (17:ℤ)^1821 ≤ 65536^2*z.norm ∧ 44000^2*z.norm ≤ 17^1821 := by
  decide +kernel

set_option exponentiation.threshold 2000 in
theorem return_est : (1:ℝ) ≤ 65536*‖d‖ ∧ 44000*‖d‖ ≤ 1 := by
  have h := return_calc
  let z := J^1821 - star J^1821
  have h' : (17:ℝ)^1821 ≤ 65536^2*(z.norm:ℝ) ∧
      (44000:ℝ)^2*(z.norm:ℝ) ≤ 17^1821 := by exact_mod_cast h
  have e : z.norm = ‖d‖^2 * (17:ℝ)^1821 := by
    have e' : ι z = d * ι (star J)^1821 := by
      rw [show z = _ from rfl,map_sub,map_pow,map_pow,d,A₀,α,div_pow]
      have := pibar_ne
      field_simp
    rw [← mag_sq]
    change ‖ι z‖^2 = _
    rw [e',norm_mul,mul_pow,norm_pow,length_star,← pow_mul,Nat.mul_comm 1821,
      pow_mul,norm_pi]
  rw [e,← mul_assoc,← mul_assoc] at h'
  have p : (0:ℝ)<17^1821 := by positivity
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

theorem norm_short {n : ℕ} {c : GaussianInt} (h : Short n c) : c ≠ 0 := by
  intro e
  have := h.1
  simp [e] at this

theorem norm_w {n : ℕ} {c : GaussianInt} (h : Short n c) : ‖twist n c‖ = 1 := by
  have e : ι (star c) = conj (ι c) := GaussianInt.toComplex_star c
  rw [twist,e,norm_div,Complex.norm_conj,norm_mul,norm_pow,norm_alpha,one_pow,mul_one,
    div_self (norm_ne_zero_iff.mpr ((map_ne_zero_iff ι
      GaussianInt.toComplex_injective).mpr (norm_short h)))]

theorem diff_w {n : ℕ} {c : GaussianInt} (h : Short n c) :
    ‖twist n c - 1‖ * 4^n ≤ 2 := by
  have e := congrArg (fun z : ℂ => ‖z‖) (delta_identity n h)
  simp only [delta,norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,
    norm_pow] at e
  refine le_trans ?_ (le_of_eq e)
  have h1 : 1 ≤ ‖ι c‖ := mag_lb (norm_short h)
  have h2 : 4 ≤ ‖ι J‖ := by nlinarith [norm_pi,norm_nonneg (ι J)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) h2 n).trans
    (le_mul_of_one_le_right (by positivity) h1)) (norm_nonneg _)

theorem diff_pow (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z^j - 1‖ ≤ j * ‖z-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,show z^j*z-1 = (z^j-1)*z + (z-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hz,mul_one,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left ih _

theorem tiny {K n : ℕ} {c : GaussianInt} (h : Short n c)
    (hk : 7 ≤ K) (hn : 14*K ≤ n) {j : ℕ} (hj : j < 1900) :
    ‖twist n c ^ j - 1‖ * 4^(13*K) ≤ 1 := by
  have e : (j:ℝ) * 2 ≤ 4^K := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk)
    have : (j:ℝ) < 1900 := by exact_mod_cast hj
    linarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4^K by positivity)
  rw [one_mul,mul_assoc,← pow_add,show 13*K+K=14*K by omega]
  calc
    _ ≤ ((j:ℝ)*‖twist n c - 1‖)*4^n := by
      exact mul_le_mul (diff_pow _ (norm_w h) _) (pow_le_pow_right₀ (by norm_num) hn)
        (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (diff_w h)
      (by positivity : (0:ℝ) ≤ j)).trans e


def bin (t h : ℕ) : ℂ := t.choose h
def shift (K t h : ℕ) : ℂ := Ring.choose ((t:ℂ)-K) h

theorem shift_zero (K t : ℕ) : shift K t 0 = 1 := Ring.choose_zero_right _

theorem shift_high {K t : ℕ} (ht : K ≤ t) (h : ℕ) :
    shift K t h = bin (t-K) h := by
  unfold shift bin
  rw [← Nat.cast_sub ht,Ring.choose_natCast]

theorem shift_vand (K t h : ℕ) :
    ∑ a ∈ Finset.range (h+1), shift K 0 (h-a) * bin t a = shift K t h := by
  have e := Ring.add_choose_eq h (Commute.all (t:ℂ) (-(K:ℂ)))
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (t:ℂ) a * Ring.choose (-(K:ℂ)) b) h] at e
  simp only [Ring.choose_natCast] at e
  unfold shift bin
  simp only [Nat.cast_zero,zero_add,sub_eq_add_neg]
  rw [e]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem shift_bound {K a : ℕ} (hk : 0 < K) (ha : a ≤ K) :
    ‖shift K 0 a‖ ≤ (4:ℝ)^K := by
  rw [shift,Nat.cast_zero,zero_sub,Ring.choose_neg]
  have e : (K:ℂ)+a-1 = ↑(K+a-1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ K+a),Nat.cast_add,Nat.cast_one]
  rw [e,Ring.choose_natCast]
  have h : (K+a-1).choose a ≤ 4^K := by
    apply (Nat.choose_le_two_pow _ _).trans
    rw [show 4=(2:ℕ)^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rcases Int.units_eq_one_or (a:ℤ).negOnePow with r|r <;>
    rw [r] <;> simp <;> exact_mod_cast h


end
end OMA.A274721.Near

