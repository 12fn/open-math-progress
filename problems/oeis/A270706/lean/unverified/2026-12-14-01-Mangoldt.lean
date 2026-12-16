import Rounding
namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section


def mang (x : ℕ) := ∑ d ∈ Icc 1 x, Λ d / d
def twist (x : ℕ) := ∑ d ∈ Icc 1 x, (chi d:ℝ) * Λ d / d
def V (x : ℕ) := ∑ d ∈ Icc 1 x, (1-(chi d:ℝ)) * Λ d / d

lemma convolution (x : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ Icc 1 x, ∑ d ∈ j.divisors, f d (j/d) =
    ∑ d ∈ Icc 1 x, ∑ k ∈ Icc 1 (x/d), f d k := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2,z.1/z.2⟩) (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,d⟩ h
    obtain ⟨hj,hd⟩ := mem_sigma.mp h
    obtain ⟨hj0,hx⟩ := mem_Icc.mp hj
    have h1 := Nat.pos_of_mem_divisors hd
    have h2 := Nat.le_of_dvd hj0 (Nat.dvd_of_mem_divisors hd)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans hx⟩,mem_Icc.mpr
      ⟨Nat.div_pos h2 h1,Nat.div_le_div_right hx⟩⟩
  · rintro ⟨d,k⟩ h
    obtain ⟨hd,hk⟩ := mem_sigma.mp h
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    have hx : d*k ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd0).mp (mem_Icc.mp hk).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd0 hk0,hx⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right ..,(Nat.mul_pos hd0 hk0).ne'⟩⟩
  · rintro ⟨j,d⟩ h
    have hd : d ∣ j := Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
    simp [Nat.mul_div_cancel' hd]
  · rintro ⟨d,k⟩ h
    have hd0 : 0 < d := (mem_Icc.mp (mem_sigma.mp h).1).1
    simp [Nat.mul_div_cancel_left _ hd0]
  · intro z h; rfl


lemma psi (x : ℕ) : ∑ d ∈ Icc 1 x, Λ d ≤ 7*(x:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (show (0:ℝ) ≤ x by positivity)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h
  refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide : 0 ≤ 1) le_rfl)
    (fun _ _ _ => by simp)).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) (by positivity)

lemma log_sum (x : ℕ) :
    (∑ j ∈ Icc 1 x, log j) = ∑ d ∈ Icc 1 x, Λ d * (↑(x/d:ℕ):ℝ) := by
  have h := convolution x (fun d _ => Λ d)
  simpa [vonMangoldt_sum,mul_comm] using h

lemma log_inc {d : ℕ} (hd : 0 < d) :
    (d:ℝ)*(log (↑(d+1:ℕ))-log d) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (↑(d+1:ℕ):ℝ)/d by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ d)).trans
  push_cast
  field_simp
  linarith

lemma factorial_interval (x : ℕ) :
    (x:ℝ)*log x-x ≤ ∑ j ∈ Icc 1 x, log j ∧ ∑ j ∈ Icc 1 x, log j ≤ (x:ℝ)*log x := by
  constructor
  · induction x with
    | zero => simp
    | succ x ih =>
      rw [sum_Icc_succ_top (by omega)]
      by_cases hx : x = 0
      · subst x; norm_num
      have h := log_inc (show 0 < x by omega)
      push_cast at h ⊢
      linarith
  · calc
      _ ≤ ∑ _j ∈ Icc 1 x, log x := sum_le_sum fun j hj =>
        Real.log_le_log (by exact_mod_cast (mem_Icc.mp hj).1) (by exact_mod_cast (mem_Icc.mp hj).2)
      _ = _ := by simp


lemma floor_bounds {d x : ℕ} (hd : 0 < d) :
    (↑(x/d:ℕ):ℝ)*d ≤ x ∧ (x:ℝ) ≤ (↑(x/d:ℕ)+1:ℝ)*d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self x d
  · have : x ≤ (x/d+1)*d := by
      rw [add_mul,one_mul,mul_comm (x/d)]
      have := Nat.mod_add_div x d
      have := Nat.mod_lt x hd
      omega
    exact_mod_cast this

lemma mang_diff {x : ℕ} (hx : 0 < x) : |mang x - log x| ≤ 7 := by
  obtain ⟨h1,h2⟩ := factorial_interval x
  rw [log_sum] at h1 h2
  have h : (∑ d ∈ Icc 1 x, Λ d * (↑(x/d:ℕ):ℝ)) ≤ mang x*x ∧
      mang x*x ≤ (∑ d ∈ Icc 1 x, Λ d * (↑(x/d:ℕ):ℝ)) + ∑ d ∈ Icc 1 x, Λ d := by
    rw [mang,sum_mul,←sum_add_distrib]
    constructor <;> apply sum_le_sum <;> intro d hd
    · have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left (floor_bounds hd0).1 (by simp)
    · have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),←mul_add_one,mul_assoc]
      exact mul_le_mul_of_nonneg_left (floor_bounds hd0).2 (by simp)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ (by positivity : 0 < (x:ℝ)) <;> nlinarith [psi x]


def w (n : ℕ) := log n / (n:ℝ)
def U (x : ℕ) := ∑ j ∈ Icc 1 x, (chi j:ℝ)*w j
def partialSum (x : ℕ) := U x - charSum x * w x

lemma w_bds (n : ℕ) : 0 ≤ w n ∧ w n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn,w]
  have h : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact ⟨div_nonneg (Real.log_nonneg h) (by positivity),
    (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))])⟩

lemma w_drop {n : ℕ} (hn : 3 ≤ n) : w (n+1) ≤ w n := by
  have hn0 : 0 < n := by omega
  have h : 1 ≤ log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have hl := log_inc hn0
  rw [w,w,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at hl ⊢
  linarith

lemma partial_step (n : ℕ) : partialSum (n+1) =
    partialSum n + charSum n * (w n - w (n+1)) := by
  rw [partialSum,partialSum,U,U,sum_Icc_succ_top (by omega),charSum_step,Int.cast_add]
  ring

lemma partial_bds (n : ℕ) : |partialSum n| + 2*w n ≤ 8 := by
  induction n with
  | zero => simp [partialSum,U,w]
  | succ n ih =>
    rw [partial_step]
    have h1 := (abs_add_le (partialSum n) ((charSum n:ℝ)*(w n - w (n+1))))
    rw [abs_mul,abs_of_nonneg (charSum_bds n).1] at h1
    by_cases h : 3 ≤ n
    · rw [abs_of_nonneg (sub_nonneg.mpr (w_drop h))] at h1
      linarith [mul_le_mul_of_nonneg_right (charSum_bds n).2 (sub_nonneg.mpr (w_drop h))]
    have h0 : |partialSum n| ≤ n + (2:ℝ) := by
      unfold partialSum
      apply (abs_sub ..).trans
      apply add_le_add
      · have hb : ∑ j ∈ Icc 1 n, |(chi j:ℝ)*w j| ≤ ∑ _j ∈ Icc 1 n, (1:ℝ) := by
          apply sum_le_sum
          intro j _
          rw [abs_mul,abs_of_nonneg (w_bds j).1]
          exact mul_le_one₀ (chi_abs _) (w_bds _).1 (w_bds _).2
        simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at hb
        exact (abs_sum_le_sum_abs ..).trans hb
      · rw [abs_mul,abs_of_nonneg (charSum_bds n).1,abs_of_nonneg (w_bds n).1]
        exact (mul_le_of_le_one_right (charSum_bds n).1 (w_bds n).2).trans (charSum_bds n).2
    have h2 : |w n-w (n+1)| ≤ 1 := abs_le.mpr (by constructor <;> linarith [w_bds n,w_bds (n+1)])
    have h3 : (n:ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    linarith [w_bds (n+1),mul_le_mul (charSum_bds n).2 h2 (abs_nonneg _) (by norm_num)]

end
end A270706.Sift
