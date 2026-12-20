import Limits
noncomputable section
namespace Gasket
open Real Filter Topology

/-- Twice the logarithm of the ratio of consecutive involution counts. -/
def lr (m : ℕ) := 2 * (log (invCount m) - log (invCount (m-1)))

def RatioEstimate (C : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m →
    |lr m - (log m + t m - (t m)^2/2)| ≤ C * (t m)^3

lemma small_t {n : ℕ} (hn : 0 < n) : t n ≤ 1 := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := nt hn
  nlinarith [t_pos hn, mul_le_mul_of_nonneg_right h (sq_nonneg (t n))]

lemma t_sq {n : ℕ} (hn : 0 < n) : (t n)^2 = 1/(n:ℝ) := by
  rw [eq_div_iff (by positivity), mul_comm, nt hn]

lemma log_delta {n k m : ℝ} (hm : 1 ≤ m) (hk : 0 ≤ k) (hn : n = m+k) :
    |log n - log m - k/n| ≤ k^2/(n*m) := by
  have hn' : 0 < n := by linarith
  have hm' : 0 < m := by linarith
  have ux : 0 ≤ k/n := by positivity
  have hx : |k/n| < 1 := by rw [abs_of_nonneg ux, div_lt_one hn']; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 1
  have h' : 1-k/n = m/n := by field_simp; linarith
  rw [abs_of_nonneg ux, h', log_div hm'.ne' hn'.ne'] at h
  norm_num at h
  rw [← abs_neg, show -(log n-log m-k/n) = k/n + (log m-log n) by ring]
  refine h.trans (le_of_eq ?_)
  field_simp

lemma changes {n k m : ℕ} (hm : 0 < m) (hn : n = m+k) :
    t m ≤ ((k:ℝ)+1) * t n ∧
    |t m-t n| ≤ (k:ℝ) * (k+1) * (t n)^3 ∧
    |(t m)^2-(t n)^2| ≤ (k:ℝ)*(k+1)*(t n)^3 ∧
    |log n-log m-k/(n:ℝ)| ≤ (k:ℝ)^2*(k+1)*(t n)^3 := by
  have hn' : 0 < n := by omega
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have he : (n:ℝ) = m+k := by exact_mod_cast hn
  have ht := t_pos hn'
  have ht' := t_pos hm
  have hu := small_t hn'
  have hb : (n:ℝ) ≤ (k+1:ℝ)*m := by nlinarith
  have hm2 : (t m)^2 ≤ (k+1:ℝ)*(t n)^2 := by
    rw [t_sq hm, t_sq hn']
    field_simp
    linarith
  have hmn : t n ≤ t m := by
    have h : (t n)^2 ≤ (t m)^2 := by
      rw [t_sq hn', t_sq hm]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    nlinarith
  have hd : (t m)^2 - (t n)^2 = k * (t m)^2 * (t n)^2 := by
    rw [t_sq hm, t_sq hn']
    field_simp
    linarith
  have hg : (t m)^2 - (t n)^2 ≤ (k:ℝ)*(k+1)*(t n)^3 * t n := by
    rw [hd]
    linarith [mul_le_mul_of_nonneg_left hm2 (show 0 ≤ (k:ℝ)*(t n)^2 by positivity)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh : ((k:ℝ)+1) ≤ ((k:ℝ)+1)^2 := by nlinarith
    nlinarith [hm2.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg (t n)))]
  · rw [abs_of_nonneg (sub_nonneg.mpr hmn)]
    apply le_of_mul_le_mul_right _ ht
    nlinarith [mul_nonneg ht'.le (sub_nonneg.mpr hmn)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.le hmn 2))]
    exact hg.trans (mul_le_of_le_one_right (by positivity) hu)
  · refine (log_delta hm' (by positivity) he).trans ?_
    have h : (k:ℝ)^2 / ((n:ℝ)*m) = k^2 * (t n)^2 * (t m)^2 := by
      rw [t_sq hm, t_sq hn']
      field_simp
    rw [h]
    refine (mul_le_mul_of_nonneg_left hm2 (by positivity)).trans ?_
    linarith [mul_le_of_le_one_right (show 0 ≤ (k:ℝ)^2*(k+1)*(t n)^3 by positivity) hu]

def X (n k : ℕ) := 2 * log (weight n (r n) k)
def rem (n k : ℕ) := X n k - (k:ℝ)^2*(t n)^2/2

lemma inc {n k : ℕ} (hk : k < n) :
    rem n (k+1) - rem n k =
      log n + t n - lr (n-k) - (k+1/2:ℝ)*(t n)^2 := by
  have hn : 0 < n := by omega
  have hr := r_pos hn
  have ht := t_pos hn
  have e : log (r n) = -(log n)/2 - t n/2 := by
    rw [r, log_mul ht.ne' (exp_pos _).ne', Real.log_exp, t, log_inv, log_sqrt (by positivity)]
    ring
  unfold rem X weight lr
  simp only [log_div (inv_pos _).ne' (mul_pos (inv_pos _) (pow_pos hr _)).ne',
    log_mul (inv_pos _).ne' (pow_pos hr _).ne', log_pow, e,
    Nat.cast_add, Nat.cast_one, Nat.sub_sub]
  ring

lemma inc_bound {C : ℝ} (hc : 0 ≤ C) (hr : RatioEstimate C)
    {n k : ℕ} (hk : k < n) :
    |rem n (k+1) - rem n k| ≤ (C+3) * 8^k * (t n)^3 := by
  have hn : 0 < n := by omega
  have hm : 0 < n-k := by omega
  have ht := t_pos hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := changes hm (by omega : n = n-k+k)
  have h₅ := (hr _ hm).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (t_pos hm).le h₁ 3) hc)
  have hx : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  have hy : ((k:ℝ)+1)^3 ≤ 8^k := by
    refine (pow_le_pow_left₀ (by positivity) hx 3).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm k, pow_mul]
    norm_num
  have hp : (k:ℝ) * (k+1) * (t n)^3 ≤ 8^k * (t n)^3 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine le_trans ?_ hy
    nlinarith [show 0 ≤ (k:ℝ)^3 by positivity]
  have hq : (k:ℝ)^2 * (k+1) * (t n)^3 ≤ 8^k * (t n)^3 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine le_trans ?_ hy
    nlinarith
  have hv : C * (((k:ℝ)+1)*t n)^3 ≤ C * 8^k * (t n)^3 := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hc) (by positivity)
  rw [inc hk]
  rw [show (k:ℝ)/(n:ℝ) = k * (t n)^2 by rw [t_sq hn]; ring] at h₄
  have hA := abs_le.mp (h₂.trans hp)
  have hB := abs_le.mp (h₃.trans hp)
  have hD := abs_le.mp (h₄.trans hq)
  have hE := abs_le.mp (h₅.trans hv)
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ (8:ℝ)^k * (t n)^3 by positivity]

lemma rem_bound {C : ℝ} (hc : 0 ≤ C) (hr : RatioEstimate C)
    {n k : ℕ} (hk : k ≤ n) :
    |rem n k| ≤ (C+3) * 8^k * (t n)^3 := by
  have ht : 0 ≤ t n := by unfold t; positivity
  induction k with
  | zero =>
    simp [rem, X, weight, div_self (inv_pos _).ne']
    positivity
  | succ k ih =>
    have h := abs_add_le (rem n (k+1)-rem n k) (rem n k)
    rw [sub_add_cancel] at h
    refine (h.trans (add_le_add (inc_bound hc hr hk) (ih (by omega)))).trans ?_
    rw [pow_succ (8:ℝ) k]
    linarith [show 0 ≤ (C+3)*8^k*(t n)^3 by positivity]

def δ (C : ℝ) (n : ℕ) := (C+4)^2 * (t n)^3

lemma estimates {C : ℝ} (hc : 0 ≤ C) (hr : RatioEstimate C)
    {n : ℕ} (hn : 0 < n) :
    quad n (r n) 0 ((t n)^2/2) - δ C n*cost ≤ lo n (r n) ∧
    hi n (r n) ≤ quad n (r n) 0 ((t n)^2/2) + 3*δ C n*cost := by
  have ht := t_pos hn
  have hu := small_t hn
  have hv : (t n)^3 ≤ (t n)^2 := by nlinarith [mul_le_of_le_one_right (sq_nonneg (t n)) hu]
  apply expectation_bounds (r_pos hn) (nrsq_le hn) (by unfold δ; positivity)
  · intro k hk
    simp only [zero_mul, zero_add]
    rw [show (t n)^2/2*(k:ℝ)^2 = (k:ℝ)^2*(t n)^2/2 by ring]
    refine (rem_bound hc hr hk).trans ?_
    unfold δ
    rw [mul_right_comm ((C+4)^2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith)
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (8:ℝ) ≤ 64) k) (by positivity)
      (sq_nonneg _)) (by positivity)
  · intro k hk
    have hx : (k:ℝ)^2 ≤ 8^k := by
      have hy : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
      refine (pow_le_pow_left₀ (by positivity) hy 2).trans ?_
      rw [← pow_mul, mul_comm k, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hb := (rem_bound hc hr hk).trans
      (mul_le_mul_of_nonneg_left hv (by positivity))
    have hz : |X n k| ≤ (C+4)*8^k*(t n)^2 := by
      unfold rem at hb
      rw [abs_le] at hb ⊢
      constructor <;> linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (t n)),
        show 0 ≤ (k:ℝ)^2 * (t n)^2 by positivity]
    have hw := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs, mul_pow, mul_pow, ← pow_mul 8, mul_comm k, pow_mul,
      show (8:ℝ)^2 = 64 by norm_num] at hw
    refine hw.trans ?_
    unfold δ
    rw [mul_right_comm ((C+4)^2) ((t n)^3)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_le_of_le_one_right (show 0 ≤ (t n)^3 by positivity) hu]

end Gasket
#print axioms Gasket.estimates
