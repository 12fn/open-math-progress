import R46
namespace A239428.Collision
open A239428.Translates A239428.Sift A239428.Frequency
open Triple (order base)
open Finset Filter
open Real (log)

theorem cutoff_log {s : ℕ} (hs : 1 ≤ s) :
    1+10*log (cutoff s) ≤ 41*↑(3*rank s : ℕ) := by
  have hr : (1:ℝ) ≤ rank s := by exact_mod_cast rank_pos s
  have hv : (0:ℝ) < s := by positivity
  have ht := Real.log_le_log hv (show (s:ℝ) ≤ 2^rank s by exact_mod_cast pow_rank s)
  rw [Real.log_pow] at ht
  rw [cutoff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),
      show (256:ℝ) = 2^8 by norm_num,Real.log_pow,Real.log_pow,Nat.cast_mul]
  norm_num
  linarith only [Real.log_two_lt_d9,ht,hr,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) (rank s))]

theorem cost_ok {N : ℕ} (hn : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N)
    (he : N ≤ 8*(order N)^2*(enters N).card) :
    let k := order N
    let s := rank k
    8*(targets N).card * cost s (bad (cutoff s) (scale k) (2*N) s) ≤ (enters N).card^2 := by
  intro k s
  let c := cost s (bad (cutoff s) (scale k) (2*N) s)
  have ht : (targets N).card ≤ 4*N := by
    have h : targets N ⊆ Ioc (2*N) (6*N) := filter_subset ..
    exact (card_le_card h).trans (by rw [Nat.card_Ioc];omega)
  have h₀ : N^2 ≤ (8*k^2*(enters N).card)^2 := Nat.pow_le_pow_left he 2
  have h₁ : 2048*k^4*c ≤ N := affordable hn hk
  have hp : 0 < k := by
    have : 160*s^2 ≤ k := hk
    have : 0 < s := rank_pos k
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*k^4 by positivity)
  change 64*k^4 * (8*(targets N).card*c) ≤ _
  linarith only [h₀,Nat.mul_le_mul_right N h₁,Nat.mul_le_mul_right (k^4*c) ht]

def const : ℕ := 4096*1280*8*328*3

theorem frequency :
    ∀ᶠ N : ℕ in atTop, N * base 8 ≤
      (const:ℝ)*order N*rank (order N)*rank (rank (order N))*(targets N).card := by
  filter_upwards [enough,Triple.order_tends.eventually rank_small,
    eventually_gt_atTop 0] with N he hk hn
  let k := order N
  let s := rank k
  let B := bad (cutoff s) (scale k) (2*N) s
  have hb : 0 ∉ B := by simp [B,bad]
  obtain ⟨U,hu,hc,hb',V,hv,h,h₀⟩ := clean_entrances hn hb he (cost_ok hn hk he)
  obtain ⟨_,ht,_,_⟩ := parameters hk
  obtain ⟨_,hy,hx⟩ := scale_window hn hk
  have h₁ := clean_sieve hn ht hy (rank_pos _) hx hu hc hb' hv h
  have h₂ := compression hn hk he h₀ (cutoff_log (rank_pos _)) h₁
  apply h₂.trans
  apply le_of_eq
  unfold const
  push_cast
  ring
end A239428.Collision
#print axioms A239428.Collision.frequency
