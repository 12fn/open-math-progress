import R3bf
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

def span' (s j : ℕ) := (cutoff j)^(30*s-1)

theorem expand_span (hs : 1 ≤ s) (j : ℕ) :
    span s j = cutoff j * span' s j := by
  unfold span span'
  rw [← pow_succ',Nat.sub_add_cancel (by omega)]

theorem gap_size (hn : (4*(Z*H))^4 ≤ n)
    (hl : L ≤ Z) (hi : i < H) :
    2*L*(8*n+1-Sift.residual n i) ≤ 8*n+1 := by
  have hi' : phase n + 2*i ≤ 2*H := by unfold phase; split <;> omega
  have he : 8*n+1-Sift.residual n i ≤ 8*(2*H)^4 := by
    have hu := Nat.pow_le_pow_left hi' 4
    unfold Sift.residual
    omega
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl) he)
  have hh := Nat.mul_le_mul_right (H^4) (Nat.le_self_pow (by decide : 4 ≠ 0) Z)
  rw [mul_pow,mul_pow] at hn
  rw [mul_pow]
  nlinarith only [hh,hn,Nat.zero_le n]

theorem sqrt_size (hn : (2*H)^4 ≤ n) (hx : X ≤ H) :
    2*X ≤ (8*n+1).sqrt := by
  by_cases h : H=0
  · have : X=0 := by omega
    simp [this]
  apply Nat.le_sqrt.mpr
  have hl := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hx) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
  nlinarith only [hl,hn,Nat.zero_le n]

theorem ready_bound (hr : Straight.Ready j K) : 2^(K+130) ≤ cutoff j := by
  have he : (2:ℝ)^(K+130) ≤ cutoff j := by
    rw [pow_add,mul_comm]
    apply le_trans _ hr.2.2
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by simp)
  exact_mod_cast he


def fixedDeviation (s j n X : ℕ) :=
  ∃ Y, X ≤ Y ∧ Y ≤ 4*(8*n+1).sqrt ∧ ∃ m ≤ (cutoff j)^(4*s),
    smooth (cutoff j) m ∧ ∃ r < m,
      (span' s j:ℚ)/(m:ℚ) * small j <
        |∑ i ∈ line (span' s j) m r, window n (cutoff j) X Y i|

theorem scale_fixed (hs : 120*2^257+124 ≤ s) (hr : Straight.Ready j (241*s))
    (hn : threshold s j ≤ n) (hn' : n < threshold s (j+1)) (hf : ¬GoalAt n) :
    ∀ X, 0 < X → X ≤ (cutoff j)^10 → fixedDeviation s j n X := by
  intro X hx hx'
  have hz := cutoff_le j
  have he := span_cap (by omega) hn'
  rw [threshold,expand_span (by omega)] at hn
  have hh : (2*span' s j)^4 ≤ n := by
    have hu := Nat.le_mul_of_pos_left (span' s j) (lt_trans Nat.zero_lt_one hz)
    exact (Nat.pow_le_pow_left (by omega) 4).trans hn
  have hX : X ≤ span' s j := hx'.trans
    (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ 30*s-1))
  exact fixed_failure hh hf he hs
    (Nat.pow_le_pow_right (by omega) (by omega : 4*s+498 ≤ 30*s-1))
    (by omega) hr hx hx' (sqrt_size hh hX) (by rw [sq]; exact Nat.sqrt_le _)
    (Nat.lt_succ_sqrt' _) (fun _ hi => gap_size hn (ready_bound hr) hi)

theorem large_fixed (hs : 120*2^257+124 ≤ s) :
    ∃ J, ∀ n ≥ threshold s J, ¬GoalAt n →
      ∃ j ≥ J, threshold s j ≤ n ∧ n < threshold s (j+1) ∧
        ∀ X, 0 < X → X ≤ (cutoff j)^10 → fixedDeviation s j n X := by
  obtain ⟨J,hJ⟩ := ready_eventually (241*s)
  refine ⟨J,?_⟩
  intro n hn hf
  obtain ⟨j,hj,hl,hu⟩ := greedy_step (threshold s) (threshold_large (by omega)) hn
  exact ⟨j,hj,hl,hu,scale_fixed hs (hJ j hj) hl hu hf⟩

end
end Bands

end A262954
