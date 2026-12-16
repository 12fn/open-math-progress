import J120
namespace A239428.Local
open OMA.S_oeis_a239428 Finset Frequency Filter
open Triple (order)
open A239428.Basis (defect)
open Sift hiding cost
open Cyclic (Pack)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def Valid (C : ℕ) := 10 ≤ C ∧ (2:ℝ)^51 ≤ C * factor 8

theorem exists_valid : ∃ C : ℕ, Valid C := by
  have hp := factor_pos 8
  obtain ⟨C,hC⟩ := exists_nat_gt ((2:ℝ)^51/factor 8)
  exact ⟨C+10,by omega,(div_le_iff₀ hp).mp (hC.le.trans (by push_cast;linarith))⟩

theorem lower (hH : 0 < H) :
    factor 8 ≤ 2^18 * (H:ℝ)^2 * factor (2*H+8) := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hg : 0 < (↑(2*H+8:ℕ) : ℝ) := by positivity
  have ht := Real.log_le_self hg.le
  have hl : 1 + 10*log (↑(2*H+8:ℕ)) ≤ 128 * (H:ℝ) := by
    push_cast at ht ⊢
    linarith
  have hp := Real.log_natCast_nonneg (2*H+8)
  refine (factor_lower (K:=2*H+8) (by omega)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (factor_pos _).le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
    (by norm_num : (0:ℝ) ≤ 16)).trans (by ring_nf; exact le_rfl)

def limit (C H : ℕ) := C*H^3

theorem limit_large (h : Valid C) (hH : 0 < H) : 2*H+8 ≤ limit C H := by
  have := h.1
  exact (by omega : 2*H+8 ≤ 10*H).trans (Nat.mul_le_mul this (Nat.le_self_pow (by decide) _))

theorem sufficient (h : Valid C) (hH : 0 < H) :
    2048 ≤ (limit C H:ℝ)*(coeff H*factor (2*H+8)) := by
  rw [limit,Nat.cast_mul,Nat.cast_pow,coeff,div_mul_eq_mul_div,← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  have hl := h.2.trans (mul_le_mul_of_nonneg_left (lower hH) (Nat.cast_nonneg C))
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg H)]

end
end A239428.Local
