import LocalStep
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def spanL (l : ℝ) (b : ℕ) := 29/10 * level l b

lemma first_error {W N : ℝ} (hw : 2 ≤ W) (hn : 1 ≤ N) : 1 ≤ N*(9*W/(1+log N))^15 := by
  have hn0 : 0 < N := by linarith
  have hl := log_nonneg hn
  have hl' : 0 < 1 + log N := by linarith
  let t := N^((↑(15:ℕ):ℝ)⁻¹)
  have ht := Real.rpow_inv_natCast_pow hn0.le (by decide : (15:ℕ) ≠ 0)
  have ht' : 0 < t := Real.rpow_pos_of_pos hn0 _
  have hle := Real.log_le_sub_one_of_pos ht'
  have htlog : log t = (1/15)*log N := by unfold t; rw [Real.log_rpow hn0]; norm_num
  rw [htlog] at hle
  have h : 1 ≤ t * (9*W/(1+log N)) := by
    rw [←mul_div_assoc,le_div_iff₀ hl']
    nlinarith
  have h1 := one_le_pow₀ h (n := 15)
  rw [mul_pow,show t^15=N from ht] at h1
  exact h1

lemma drop {w D d : ℝ} (hw : 0 < w) (hd : 0 ≤ d) (hL : 9*d < D) :
    (9*w/(D-d))^15 ≤ 47/8*(9*w/D)^15 := by
  have hL0 : 0 < D := by linarith
  have hld : 0 < D-d := by linarith
  have h1 := pow_le_pow_left₀ hL0.le (show D ≤ 9/8*(D-d) by linarith) 15
  rw [mul_pow] at h1
  have hh : D^15 ≤ 47/8*(D-d)^15 := h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [div_pow,div_pow,←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (9*w)^15) using 1 <;> ring

lemma growth {l : ℝ} (hl : 0 < l) {q : ℕ}
    (hq : 0 < q) (hi : Inert q) (hx : log q ≤ 2*l/25) :
    1+46/(25*(q:ℝ)) ≤ (1+w l q)/(1-w l q) := by
  have h : 0 < 1-w l q := by simpa [Interval.V] using V_pos hl (s := {q}) (by simpa using hi)
  have h1 : 23/25 ≤ taper l q := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [neg_div]
    linarith [(div_le_iff₀ hl).mpr (show log q ≤ (2/25)*l by linarith)]
  have h2 : 46/(25*(q:ℝ)) ≤ 2*w l q := by
    rw [w]
    field_simp
    linarith
  rw [le_div_iff₀ h]
  nlinarith [w_nn l q,mul_nonneg (by positivity : 0 ≤ 46/(25*(q:ℝ))) (w_nn l q)]

lemma span_long {l : ℝ} (hl : 0 < l) {b : ℕ} (hb : 0 < b) (h : log b ≤ 2*l/25) :
    log b ≤ spanL l b := by
  have h1 : 23/25 ≤ taper l b := by
    rw [taper]
    apply le_trans _ (Real.add_one_le_exp _)
    rw [neg_div]
    have hh := (div_le_iff₀ hl).mpr (show log b ≤ (2/25)*l by linarith)
    linarith
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
  have hv := (head_lower hl hb).trans (level_mono hl (Nat.sub_le ..))
  unfold spanL
  linarith [mul_le_mul_of_nonneg_right h1 h2]
lemma deep {a b T p f F : ℝ} (s : Finset ℕ) (g : ℕ → ℝ)
    (hT : 0 ≤ T) (hb : |b-T| ≤ T*f)
    (hg : ∀ i ∈ s, |g i - T/p| ≤ T/p*(47/8*f))
    (ha : a + ∑ j ∈ s, g j = b)
    (he : (1+47/8*((s.card:ℝ)/p))*f ≤ (1-(s.card:ℝ)/p)*F) :
    |a - T*(1-(s.card:ℝ)/p)| ≤ T*(1-(s.card:ℝ)/p)*F := by
  have h : |∑ i ∈ s, (g i-T/p)| ≤ (s.card:ℝ)*(T/p*(47/8*f)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa [nsmul_eq_mul] using sum_le_sum hg
  have h1 : a - T*(1-(s.card:ℝ)/p) = b-T-∑ i ∈ s, (g i-T/p) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←ha]
    ring
  rw [h1]
  refine (abs_sub ..).trans ((add_le_add hb h).trans ?_)
  convert mul_le_mul_of_nonneg_left he hT using 1 <;> ring

end
end A270706.Refine
