import R45
namespace A239428.Collision
open A239428.Translates A239428.Sift A239428.Frequency
open Triple (order)
open Finset

theorem parameters {k : ℕ} (hk : 160*rank k^2 ≤ k) :
    1 ≤ cutoff (rank k) ∧ cutoff (rank k) ≤ scale k ∧
    2^(16*rank k) ≤ 2^k ∧ 2048*k^4 * (13 * rank k) ≤ 2^(16*rank k) := by
  let s := rank k
  have hs : 0 < s := rank_pos k
  have hk' : 160*s^2 ≤ k := hk
  have h₀ := Nat.le_self_pow (by decide : 2 ≠ 0) s
  have h : 8 ≤ s := by
    by_contra! h
    have ha : k ≤ 2^s := pow_rank k
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 7 by omega)
    omega
  have h₁ : 1 ≤ cutoff s := by unfold cutoff; exact Nat.succ_le_of_lt (by positivity)
  have h₂ : 8+3*s ≤ k/(40*s) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    nlinarith
  refine ⟨h₁,?_,Nat.pow_le_pow_right (by decide) (show 16*s ≤ k by omega),?_⟩
  · calc
      _ ≤ 256*(2^s)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(8+3*s) := by rw [pow_add,mul_comm 3 s,pow_mul]; norm_num
      _ ≤ scale k := Nat.pow_le_pow_right (by decide) h₂
  · calc
      _ ≤ 2048*(2^s)^4 * (16*2^s) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_rank k) _))
        (Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le)
      _ = 2^(11+s*4+(4+s)) := by rw [pow_add,pow_add,pow_add,pow_mul]; norm_num
      _ ≤ 2^(16*s) := Nat.pow_le_pow_right (by decide) (by omega)

theorem affordable {N : ℕ} (hn : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    let k := order N
    let s := rank k
    2048*k^4 * cost s (bad (cutoff s) (scale k) (2*N) s) ≤ N := by
  intro k s
  let B := bad (cutoff s) (scale k) (2*N) s
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parameters hk
  have hh : B.card * 2^(16*s) ≤ 2*N*3 := bad_count h₁ h₂ _ _
  have h₅ : 2^(16*s) ≤ N := h₃.trans (Nat.pow_log_le_self 2 (by omega))
  have h₆ : (1+2*B.card)*2^(16*s) ≤ 13*N := by linarith only [hh,h₅]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(16*s))
  change 2048*k^4 * (s * (1+2*B.card)) * 2^(16*s) ≤ N * 2^(16*s)
  change 2048*k^4 * (13*s) ≤ 2^(16*s) at h₄
  linarith only [Nat.mul_le_mul_left (2048*k^4*s) h₆,Nat.mul_le_mul_left N h₄]
end A239428.Collision
