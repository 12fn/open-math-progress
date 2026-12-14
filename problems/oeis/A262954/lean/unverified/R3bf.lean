import R3be
open OMA.S_oeis_a262954
namespace A262954

namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

theorem prefix_lower (hn : (2*H)^4 ≤ n)
    (hh : (cutoff j)^1010 ≤ H) (hr : Straight.Ready j K) (hk : 8*n+1 ≤ (cutoff j)^K)
    (hx : 0 < X) (hx' : X ≤ (cutoff j)^10) :
    Straight.scale n H (cutoff j) * (1/2^120) ≤ prefixTotal n H (cutoff j) X := by
  have hl : X*(cutoff j)^(256+744) ≤ H :=
    (Nat.mul_le_mul_right _ hx').trans (by rw [← pow_add]; exact hh)
  have ht : Real.log X ≤ 10 * Real.log (cutoff j) := by
    have he := Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < X) (by exact_mod_cast hx' :
      (X:ℝ) ≤ ↑((cutoff j)^10))
    rw [Nat.cast_pow,Real.log_pow] at he
    exact_mod_cast he
  exact (mul_le_mul_of_nonneg_left (Straight.margin hr) (Straight.scale_nn ..)).trans
    (Straight.near_lower (k:=20) hn hx hl (by decide) hr.1 (by norm_num) ht
      (by norm_num) (by rw [show (4:ℝ)*10=40 by norm_num]; exact hr.2.1) hk)

theorem fixed_failure (hn : (2*H)^4 ≤ n) (hf : ¬GoalAt n)
    (hk : 8*n+1 ≤ (cutoff j)^K) (hs : 120*2^257+124 ≤ s)
    (hh : (cutoff j)^(4*s+498) ≤ H) (hl : K+124 ≤ 256*s)
    (hr : Straight.Ready j K) (hx : 0 < X) (hx' : X ≤ (cutoff j)^10)
    (hR : 2*X ≤ R) (hD : R^2 ≤ 8*n+1) (hD' : 8*n+1 < (R+1)^2)
    (hg : ∀ i < H, 2*2^(K+130)*(8*n+1-Sift.residual n i) ≤ 8*n+1) :
    ∃ Y, X ≤ Y ∧ Y ≤ 4*R ∧ ∃ m ≤ (cutoff j)^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
      H/(m:ℚ) * small j < |∑ i ∈ line H m r, window n (cutoff j) X Y i| := by
  by_contra! he
  have hu (Y : ℕ) (h : X ≤ Y) (h' : Y ≤ 4*R) := (abs_le.mp (window_flat hn hk hs hh hl h
    (fun m hm hs' r hr' => he Y h h' m hm hs' r hr'))).1
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  have hb := (Nat.pow_le_pow_right hz (by omega : 498 ≤ 4*s+498)).trans hh
  obtain ⟨k,hk',hk₀⟩ := some_disc hn (by omega : 0 < R) hb hk rfl hg
  obtain ⟨ha,ha',hc,hc'⟩ := endpoints (by omega) hD hD' hR hk'
  have hp := prefix_lower hn
    ((Nat.pow_le_pow_right hz (by omega : 1010 ≤ 4*s+498)).trans hh) hr hk hx hx'
  have hq : 2^(120*j+124) ≤ H := by
    apply le_trans _ hb
    rw [cutoff,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j); omega)
  unfold discrepancy at hk₀
  linarith only [hu _ ha ha',hu _ hc hc',hp,hk₀,scale_lower j n hq,Straight.pool_sigma hn hf (cutoff j)]

end
end Bands

end A262954
