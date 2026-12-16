import LadderG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma reverse_quarter (d : ℕ) :
    ∑ k ∈ Finset.range d, (1/4 : ℝ)^(d-k) ≤ 1/3 := by
  have he : ∑ k ∈ Finset.range d, (1/4 : ℝ)^(d-k) =
      (∑ k ∈ Finset.range d, (1/4 : ℝ)^k) * (1/4) := by
    rw [← Finset.sum_range_reflect (fun k => (1/4 : ℝ)^k) d,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    rw [← pow_succ]
    congr 1
    omega
  rw [he]
  linarith [geom_sum_mul_neg (1/4 : ℝ) d, show 0 ≤ (1/4 : ℝ)^d by positivity]

lemma ladder_norm (s : Multiset ℕ) (k : ℕ) : ‖(ladder s k : ℂ)‖ = (ladder s k : ℝ) := by
  rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast ladder_nn s k : 0 ≤ (ladder s k : ℝ))]

lemma ladder_rem {s : Multiset ℕ} {z : ℂ} (hz : (s.sum : ℝ) * ‖z‖ ≤ 1/4) :
    ‖∑ k ∈ Finset.range s.sum, (ladder s k : ℂ) * z^(s.sum-k)‖ ≤
      (ladder s s.sum : ℝ) * (1/3) := by
  have hpos := ladder_big s
  refine le_trans (norm_sum_le _ _) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (reverse_quarter s.sum) (by linarith))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul, norm_pow,ladder_norm]
  apply le_trans (mul_le_mul_of_nonneg_right (ladder_estimate s (Nat.le_of_lt
    (Finset.mem_range.mp hk))) (by positivity))
  rw [mul_comm _ (ladder s s.sum : ℝ),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz _) (by linarith)

lemma disk_bound {s : Multiset ℕ} {w : ℂ} (hd : 2 ≤ s.sum)
    (he : aeval w (radix s) = 0) : ‖w‖ ≤ 4*s.sum*‖1-w‖ := by
  by_contra! h
  have hw : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) h
  let z := (1-w)/w
  have hz : (s.sum : ℝ) * ‖z‖ ≤ 1/4 := by
    rw [show z = (1-w)/w from rfl, norm_div, ← mul_div_assoc, div_le_iff₀ hw]
    linarith
  have hz1 : ‖z‖ ≤ 1/4 := le_trans
    (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast (show 1 ≤ s.sum by omega))) hz
  have hz2 : ‖1+z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hv : ‖z^s.sum*(1+z)^2‖ ≤ 1/4 := by
    rw [norm_mul,norm_pow,norm_pow]
    refine (mul_le_mul ((pow_le_pow_of_le_one (norm_nonneg _) (by linarith) hd).trans
      (pow_le_pow_left₀ (norm_nonneg _) hz1 _)) (pow_le_pow_left₀ (norm_nonneg _) hz2 _)
        (by positivity) (by positivity)).trans (by norm_num)
  have hseries := root_series (norm_pos_iff.mp hw) he
  dsimp only at hseries
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,← sub_eq_iff_eq_add'] at hseries
  have hh := norm_sub_le (z^s.sum*(1+z)^2)
    (∑ k ∈ Finset.range s.sum, (ladder s k : ℂ) * z^(s.sum-k))
  rw [hseries,ladder_norm] at hh
  linarith [ladder_rem hz,ladder_big s]

end
end Granvik
