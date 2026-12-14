import Radical
import Finite900

namespace ArchimedesCount
open OMA.S_oeis_a244644 OMA.R_oeis_a244644_R1

noncomputable def cutoff (k : ℕ) := (4:ℝ)^k - A/(upp k - Real.pi)

theorem cutoff_bounds (k : ℕ) : b < cutoff k ∧ cutoff k < b+D/(4:ℝ)^k := by
  obtain ⟨hlo,hhi,hpos⟩ := error_products k
  change A < (upp k-Real.pi)*((4:ℝ)^k-b) at hlo
  rw [←div_div] at hhi
  change (upp k-Real.pi)*((4:ℝ)^k-b-D/4^k) < A at hhi
  have h₁ := (div_lt_iff₀ hpos).mpr (by linarith only [hlo] : A < ((4:ℝ)^k-b)*(upp k-Real.pi))
  have h₂ := (lt_div_iff₀ hpos).mpr (by linarith only [hhi] :
    ((4:ℝ)^k-b-D/4^k)*(upp k-Real.pi) < A)
  unfold cutoff
  constructor <;> linarith

theorem cutoff_tendsto :
    Filter.Tendsto cutoff Filter.atTop (nhds b) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (f := cutoff) (g := fun _ => b)
    (h := fun k => b+D/(4:ℝ)^k) tendsto_const_nhds
  · simpa using (tendsto_const_nhds (x := b)).add
      ((tendsto_const_nhds (x := D)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)))
  · exact fun k => (cutoff_bounds k).1.le
  · exact fun k => (cutoff_bounds k).2.le

theorem good_iff_cutoff (n k : ℕ) : Good n k ↔ cutoff k < (4:ℝ)^k-A*10^n := by
  have hpos := (error_products k).2.2
  have hp : 0 < (10:ℝ)^n := by positivity
  have hA : 0 < A := by positivity
  unfold Good cutoff
  rw [lt_div_iff₀ hp,sub_lt_sub_iff_left,lt_div_iff₀ hpos]
  constructor <;> intro h
  · nlinarith only [mul_lt_mul_of_pos_left h hA]
  · apply (mul_lt_mul_iff_right₀ hA).mp
    linarith

theorem all_good_iff_cutoffs : (∀ n, Good n (K n)) ↔
    ∀ n k, A*10^n < (4:ℝ)^k → cutoff k < (4:ℝ)^k-A*10^n := by
  constructor
  · intro h n k hp
    rcases lt_trichotomy k (K n) with hk | rfl | hk
    · have hh := pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (show k+1 ≤ K n by omega)
      rw [pow_succ] at hh
      linarith [(bracket n).1]
    · exact (good_iff_cutoff n _).mp (h n)
    · have hh := pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (show K n+1 ≤ k by omega)
      rw [pow_succ] at hh
      linarith [(bracket n).2, one_le_pow₀ (by norm_num : 1 ≤ (4:ℝ)) (n:=K n),
        (cutoff_bounds k).2.trans (margin_lt k)]
  · exact fun h n => (good_iff_cutoff n (K n)).mpr (h n (K n) (bracket n).2)

theorem main_iff_tail_cutoffs : (type_of% @OMA.S_oeis_a244644.main) ↔
    ∀ n k : ℕ, 10^900 < n → A*10^n < (4:ℝ)^k → cutoff k < (4:ℝ)^k-A*10^n := by
  rw [main_iff_all_good]
  constructor
  · exact fun h n k _ => all_good_iff_cutoffs.mp h n k
  · intro ht n
    rcases le_or_gt n (10^900) with hn | hn
    · exact (count_eq_iff_good n).mp (floor_through_ten_pow_900 n hn)
    · exact (good_iff_cutoff n _).mpr (ht _ _ hn (bracket n).2)

end ArchimedesCount
