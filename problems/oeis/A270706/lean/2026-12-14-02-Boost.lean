import LocalDecay
namespace A270706
namespace Moment
open Finset Real
noncomputable section

lemma prob_one (n p k : ℕ) : prob n p k ≤ 1 := by
  by_cases he : p = 0
  · subst p
    cases k
    · exact (prob_zero n 0).le
    · simp [prob]
  exact (prob_mono (Nat.pos_of_ne_zero he) n (Nat.zero_le k)).trans_eq (prob_zero n p)

lemma prob_shift {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (n k : ℕ) :
    (prob n p k/p) * (p:ℝ)^(3/5:ℝ) * ((p:ℝ)^(k+1))^(1/25:ℝ) ≤ 16 := by
  have hp0 := hp.pos
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp0
  apply interpolate (by positivity) (by positivity) (div_nonneg (prob_nonneg ..) (by positivity))
  · apply div_le_div_of_nonneg_right (by linarith [prob_one n p k]) (by positivity)
  rw [pow_succ,Real.mul_rpow (by positivity) (by positivity),←div_div]
  apply le_trans (div_le_div_of_nonneg_right (prob_raw hp ho n k) (by positivity : 0 ≤ (p:ℝ)))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact Real.rpow_le_self_of_one_le hp' (by norm_num)

lemma coeff_inter {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    |coeffMean n (p^(k+1))| * (p:ℝ)^(3/5:ℝ) * ((p:ℝ)^(k+1))^(1/25:ℝ) ≤ 16 := by
  rw [mean_step hp,abs_mul,abs_pow]
  by_cases he : p = 2
  · subst p; norm_num [chi]
  have hp0 := hp.pos
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (chi_abs p)) (abs_nonneg _))
    (by positivity)) (by positivity))
  rw [one_mul]
  have h1 := prob_nonneg n p (k+1)
  have h2 : 0 ≤ prob n p k/p := div_nonneg (prob_nonneg ..) (by positivity)
  rcases le_total (prob n p (k+1)) (prob n p k/p) with h|h
  · rw [abs_of_nonpos (by linarith)]
    apply le_trans _ (prob_shift hp he n k)
    gcongr
    linarith
  · rw [abs_of_nonneg (by linarith)]
    apply le_trans _ (prob_inter hp he n k)
    gcongr
    linarith

def boost (q : ℕ) := (q:ℝ)^(1/40:ℝ)
def gain (q : ℕ) := 16/(q:ℝ)^(3/200:ℝ)
def raised (n q : ℕ) := boost q * coeffMean n q

lemma gain_nonneg (q : ℕ) : 0 ≤ gain q := by unfold gain; positivity
lemma boost_nonneg (q : ℕ) : 0 ≤ boost q := by unfold boost; positivity

lemma raised_pp {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    |raised n (p^(k+1))| ≤ gain (p^(k+1)) / (p:ℝ)^(3/5:ℝ) := by
  have hp0 := hp.pos
  have hx : 0 < (p:ℝ)^(k+1) := by positivity
  rw [raised,abs_mul,abs_of_nonneg (boost_nonneg _),boost,gain,Nat.cast_pow,
    le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  apply le_trans _ (coeff_inter hp n k)
  apply le_of_eq
  have he : ((p:ℝ)^(k+1))^(1/25:ℝ) =
      ((p:ℝ)^(k+1))^(1/40:ℝ)*((p:ℝ)^(k+1))^(3/200:ℝ) := by
    rw [←Real.rpow_add hx]; norm_num
  rw [he]
  ring

lemma raised_one (n : ℕ) : raised n 1 = 1 := by
  simp [raised,boost,(coeffMean_mult n).1]

lemma raised_multi (n : ℕ) : multi (raised n) := by
  refine ⟨raised_one n,?_⟩
  intro a b hc
  unfold raised boost
  rw [(coeffMean_mult n).2 a b hc,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  ring

lemma raised_cycle (q : ℕ) : cycles q (fun n => raised n q) := by
  intro a b h
  exact congrArg (boost q * ·) (coeff_cycle q h)

lemma raised_zero {p : ℕ} (hp : p.Prime) (k : ℕ) :
    avg (p^(k+1)) (fun n => raised n (p^(k+1))) = 0 := by
  simp only [raised,avg_mul,zero_pp hp,mul_zero]

end
end Moment
end A270706
