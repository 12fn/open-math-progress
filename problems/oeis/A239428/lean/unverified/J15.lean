import J14
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

variable {δ : ℝ} {k : ℕ}

theorem Lower.average (hl : Lower n ε) (hd : δ ≤ 1)
    (hh : (2:ℝ)^i ≤ δ*n) (hp : ε*n ≤ δ*2^i) :
    (1-2*δ)*n ≤ avg C n i * log n^4 := by
  have h₁ : 2^i ≤ n := by
    exact_mod_cast hh.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hd)
  have h₂ : ε*n ≤ ((2^i:ℕ):ℝ) := by
    push_cast
    exact hp.trans (mul_le_of_le_one_left (by positivity) hd)
  have he := hl.mass h₁ h₂
  rw [window_F] at he
  push_cast at he
  rw [avg_C,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^i),
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n),sq_nonneg (ε*n)]

theorem dyadic (hn : n ≠ 0) (hk : k ≤ order n) :
    (2:ℝ)^(order n-k)*2^k ≤ n ∧ (n:ℝ) < (2:ℝ)^(order n-k)*2^(k+1) := by
  rw [← pow_add,← pow_add,← add_assoc,Nat.sub_add_cancel hk]
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 hn
  · exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) n

theorem macroscopic (hd : 0 < δ) (hu : δ ≤ 1) (hk : 1 ≤ δ*2^k) :
    ∀ᶠ n in atTop, (2:ℝ)^(order n-k) ≤ δ*n ∧
      (1-2*δ)*n ≤ avg C n (order n-k)*log n^4 := by
  filter_upwards [lower (by positivity : 0 < δ/2^(k+1)),
    order_tends.eventually (eventually_ge_atTop k),eventually_gt_atTop 0] with n hl hj hn
  obtain ⟨h₁,h₂⟩ := dyadic hn.ne' hj
  have hh : (2:ℝ)^(order n-k) ≤ δ*n := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hd.le,
      mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (2:ℝ)^(order n-k))]
  refine ⟨hh,hl.average hu hh ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂.le hd.le]

end
end A239428.Center
