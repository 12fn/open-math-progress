import V14
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}
variable {A K R : ℕ} {v w u z : ℝ}
open RootMoment (Grid drift bias coef coef_pos variance entry major var_nn)

def shellCost (A : ℕ) := 64*16*coef 8*(2*(A:ℝ))^48*(5*Real.log A)^8

theorem Scale.grid (h : Scale A t) : Grid ((A*t)^3) (16*(2*A*t)^48) (2*8) := by
  have := h.pos
  have := h.tp
  refine ⟨by positivity,?_⟩
  rw [← pow_mul]
  exact (Nat.pow_le_pow_left (by nlinarith : A*t ≤ 2*A*t) 48).trans
    (Nat.le_mul_of_pos_left _ (by decide))

theorem Scale.shell (h : Scale A t) (hs : ∀ n ∈ S,
    ∃ r, A*t ≤ r ∧ r < 2*A*t ∧ first n r ∧ ¬plentiful A n r) :
    (S.card:ℝ) ≤ shellCost A * (t:ℝ)^24 * (Real.log t)^8 := by
  have ht : S ⊆ Finset.range (16*(2*A*t)^48) := by
    intro n hn
    obtain ⟨r,_,hr,hi,_⟩ := hs n hn
    exact mem_range.mpr (hi.2.trans_le (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hr 48)))
  have hh : sector A t ⊆ primes ((A*t)^3) := by rw [sector,Uniform.pool_sdiff];exact sdiff_subset
  have hb : (S.card:ℝ) ≤ (∑ n ∈ Finset.range (16*(2*A*t)^48), drift (sector A t) n ^ (2*8)) *
      Real.log t ^ (2*8) := by
    rw [sum_mul]
    have hev := even_two_mul 8
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun n =>
      drift (sector A t) n ^ (2*8)*Real.log t^(2*8)) ht (fun n _ _ =>
        mul_nonneg (hev.pow_nonneg _) (hev.pow_nonneg _)))
    rw [show (S.card:ℝ) = ∑ _n ∈ S, (1:ℝ) by simp]
    apply sum_le_sum
    intro n hn
    obtain ⟨r,hl,hu,hi,hf⟩ := hs n hn
    have ha := one_le_pow₀ (h.bias_large hl hu hi hf) (n:=2*8)
    rw [mul_pow,hev.pow_abs] at ha
    exact ha
  have he := hb.trans (mul_le_mul_of_nonneg_right (major h.grid hh) ((even_two_mul 8).pow_nonneg _))
  have h₀ := h.tp
  have h₁ := h.log
  have h₂ := coef_pos 8
  have hv := pow_le_pow_left₀ (mul_nonneg (var_nn _) (by positivity)) h.var 8
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (t:ℝ)^24)
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (t:ℝ)^24)).trans
  unfold shellCost
  push_cast
  have hv' := mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 64*16*coef 8*(2*(A:ℝ))^48*(t:ℝ)^48*(Real.log t)^8)
  exact le_trans (le_of_eq (by ring)) (hv'.trans_eq (by ring))


end
end A262954.Shorten
