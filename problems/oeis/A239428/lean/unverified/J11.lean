import J10
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

theorem Lower.max_single (h : Lower n ε) (hb : 0 ≤ b) (hu : β n b ≤ 2) (i : ℕ) :
    max (diff (base b) n i) 0 * log n^4 ≤ 2*ε*n := by
  rw [max_mul_of_nonneg _ _ (by positivity),zero_mul]
  have he : 0 ≤ ε*n := by simpa using h 0 0 le_rfl (Nat.zero_le _)
  exact max_le (h.single hb hu i) (by linarith)

theorem Lower.sum_tail (h : Lower n ε) (hb : 0 ≤ b) (hu : β n b ≤ 2) (i j : ℕ) :
    rise (base b) n (i+j)*log n^4 ≤ rise (base b) n i*log n^4 + j*(2*ε*n) := by
  have ht := sum_le_sum (s:=Finset.range j) fun k _ => h.max_single hb hu (i+k)
  rw [← sum_mul,sum_const,card_range,nsmul_eq_mul] at ht
  rw [rise,sum_range_add,add_mul,rise]
  exact add_le_add le_rfl ht

theorem scaled_short (hb : 0 ≤ b) (hu : β n b ≤ 2) (hi : 2^i ≤ n+1) :
    rise (base b) n i*log n^4 ≤ 2*(2:ℝ)^i := by
  have ht : 0 ≤ β n b := mul_nonneg hb (sq_nonneg _)
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu 2) (by positivity : 0 ≤ (2:ℝ)^i)
  unfold β at hs
  linarith only [hs,mul_le_mul_of_nonneg_right (base_short hb hi) (by positivity : 0 ≤ log n^4),
    mul_nonneg (sq_nonneg b) (by positivity : 0 ≤ log n^4)]

theorem Lower.two_parts (h : Lower n ε) (hb : 0 ≤ b) (hu : β n b ≤ 2)
    (hl : 1 ≤ j) (hj : j ≤ order n+1) (hn : n ≠ 0) :
    rise (base b) n (order n+1)*log n^4 ≤ (4/(2:ℝ)^j+2*j*ε)*n := by
  let i := order n+1-j
  have h₁ : i+j=order n+1 := Nat.sub_add_cancel hj
  have hh : 2^order n ≤ n := Nat.pow_log_le_self 2 hn
  have h₂ : 2^i ≤ n+1 :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show i ≤ order n by omega)).trans (by omega)
  have h₃ : 2*(2:ℝ)^i ≤ 4/2^j*n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,← pow_add,h₁,pow_succ]
    linarith only [show (2:ℝ)^order n ≤ n by exact_mod_cast hh]
  have h₄ := h.sum_tail hb hu i j
  rw [h₁] at h₄
  linarith only [h₄,h₃,scaled_short hb hu h₂]

end
end A239428.Center
