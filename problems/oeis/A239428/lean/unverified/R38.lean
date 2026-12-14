import R37
namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (order base)
open Finset Filter
open Real (log)

theorem allowed_size {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    8 ≤ (order N)^4 ∧ 2*rank (order N) ≤ (order N)^4 ∧
    8*(rank (order N)^2 * Nat.log 2 (2*N)) ≤ (order N)^4 := by
  rw [mul_comm 2 N,Nat.log_mul_base (by decide) (by omega)]
  let k := order N
  have hs := rank_pos k
  have hh : 160*rank k^2 ≤ k := hk
  have hl := Nat.le_self_pow (by decide : 2 ≠ 0) (rank k)
  have ht := Nat.le_self_pow (by decide : 4 ≠ 0) k
  have hu := Nat.pow_le_pow_right (by omega : 0<k) (by decide : 2 ≤ 4)
  change 8 ≤ k^4 ∧ 2*rank k ≤ k^4 ∧ 8*(rank k^2*(k+1)) ≤ k^4
  refine ⟨by omega,by omega,?_⟩
  linarith only [hu,hh,Nat.mul_le_mul_right k hh,Nat.le_self_pow (by decide : 2 ≠ 0) k]

theorem ample {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N)
    (he : N ≤ 8*(order N)^2*(enters N).card) :
    8*(targets N).card * rank (order N) ≤ (enters N).card^2 := by
  have ht : (targets N).card ≤ 4*N := by
    have h : targets N ⊆ Ioc (2*N) (6*N) := filter_subset ..
    exact (card_le_card h).trans (by rw [Nat.card_Ioc];omega)
  have h₀ := Nat.pow_le_pow_left he 2
  have h₁ := size_lower hN hk
  have hp : 0 < order N := by have := rank_pos (order N);nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*(order N)^4 by positivity)
  linarith only [h₀,Nat.mul_le_mul_right N h₁,
    Nat.mul_le_mul_right ((order N)^4*rank (order N)) ht]

theorem prepare {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N)
    (he : N ≤ 8*(order N)^2*(enters N).card) :
    ∃ M : ℕ, (enters N).card^(rank (order N)+1) ≤
      4*(8*(targets N).card)^rank (order N)*M ∧
      M * (base 8 * log (scale (order N)))^rank (order N) ≤
        32*N*(8*(1+10*log (↑((order N)^4 : ℕ))))^rank (order N) := by
  obtain ⟨U,hu,heq,V,hv,h₀,h₁⟩ := entrances hN he (ample hN hk he)
  obtain ⟨hy,hy',hx⟩ := scale_window hN hk
  obtain ⟨h₃,h₄,h₅⟩ := allowed_size hN hk
  have h₂ := intersections h₃ hy hy' (by rw [heq]; exact rank_pos _)
    (by rwa [heq]) (by rwa [heq]) (by rwa [heq]) hu hv h₀
  rw [heq] at h₂
  exact ⟨V.card,h₁,h₂⟩
end A239428.Translates
