import Batch
namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
open Divide (Spec lower_power)
variable {b₀ : ℕ}
theorem batch_shell (e : deep b₀) (hd : tol (2^d) ≤ gain (2^d*(241*b₀)) (241*b₀)/2)
    (hn : threshold b₀ (j+d) ≤ n) (hn' : n < threshold b₀ (j+d+1))
    (hz : Large (cutoff j) (2^d*(241*b₀)) (241*b₀) (2^d*b₀))
    (hy : Large (cutoff (j+d)) (241*b₀) (241*b₀) b₀) (hlog : 500000 ≤ Real.log (cutoff j))
    (hstab : stable (cutoff (j+d)) (241*b₀))
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) (241*b₀)) (hf : ¬GoalAt n)
    (hj : Flex.atLeast (241*b₀) b₀ ≤ j)
    (hj' : Flex.atLeast (2^d*(241*b₀)) (2^d*b₀) ≤ j) :
    batch atPrime n := by
  have hb := e.hi
  have h₁ := base_step hb hn hn' hz.wide
  have h₂ := base_second hb hn hn' hy.wide
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  have hg : Stage n (cutoff j) (cutoff (j+d)) (2^d*(241*b₀)) (241*b₀) :=
    ⟨by have h := h₁.len; have := MainWeight.size_of_gap hz.ready.fine.1 h₁.space
        exact le_trans (by omega) ((Nat.le_self_pow (by decide : 4≠0) _).trans this),
      hz.log,fit hb hn,order ..,hz.ready.fine,hy.ready,by positivity,by positivity,
      h₁.roof,h₂.roof,hz.cells,hz.small⟩
  have hrel := relative hb hn
  have g : Setup (n) (cutoff j) (cutoff (j+d)) (2^d*(241*b₀)) (241*b₀) :=
    ⟨hg,hrel,hlog.trans hrel,hstab,by omega⟩
  obtain ⟨H,hH,hn₁,hn₂⟩ := Flex.maximum (Nat.zero_lt_of_lt (cutoff_le _)) h₂.space
  have hn₃ := Flex.near (h₂.len.trans_le hH) hn₂
  have hs := lower_power hn
  have he := e.min
  have h₀ := large_H (cutoff_le _) ((Nat.pow_le_pow_right
    (Nat.zero_lt_of_lt (cutoff_le _)) (by omega : 10000 ≤ 120*b₀)).trans hs) hn₃
  have gs : Spec n H (j+d) (241*b₀) b₀ :=
    ⟨Flex.enlarge h₂ le_rfl hH hn₁,h₀,hs,hy.ready.fine,e,rfl,hj.trans (Nat.le_add_right _ d)⟩
  have ht : cutoff j^(120*(2^d*b₀)) ≤ 8*n+1 := scale_shift hs
  have ge : Spec n H j (2^d*(241*b₀)) (2^d*b₀) :=
    ⟨Flex.enlarge h₁ (order j d) hH hn₁,h₀,ht,hz.ready.fine,
      le_trans e (Nat.le_mul_of_pos_left _ (by positivity)),by ring,hj'⟩
  have hh : tol (2^d*b₀) ≤ tol (2^d) := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hl))
  exact many_peak g ge gs hv (hh.trans hd) hf

open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem batch_asymptotic {b₀ : ℕ} (e : deep b₀) :
    ∃ N, ∀ n ≥ N, ¬GoalAt n → batch atPrime n := by
  have hb := e.hi
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  obtain ⟨d,hd⟩ := gain_scale (241*b₀)
  obtain ⟨j₁,h₁⟩ := late (by positivity : 0 < 2^d*(241*b₀)) (241*b₀) (2^d*b₀)
  obtain ⟨j₂,h₂⟩ := late (by positivity : 0 < 241*b₀) (241*b₀) b₀
  obtain ⟨j₃,h₃⟩ := big_log
  obtain ⟨j₄,h₄⟩ := late_stable (241*b₀)
  obtain ⟨j₅,h₅⟩ := big_width (by positivity : 0 < 241*b₀)
  let J := j₅+ j₁+j₂+j₃+j₄+Flex.atLeast (241*b₀) b₀+Flex.atLeast (2^d*(241*b₀)) (2^d*b₀)
  refine ⟨threshold b₀ (J+d),?_⟩
  intro n hn hf
  obtain ⟨i,hi,ha,hb'⟩ := greedy_step (threshold b₀) (Bands.threshold_large hl) hn
  unfold J at hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+d := ⟨i-d,by omega⟩
  exact batch_shell e hd ha hb'
    (h₁ _ (le_trans (by omega) (Bands.index_le j)))
    (h₂ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₃ _ (le_trans (by omega) (Bands.index_le j)))
    (h₄ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₅ _ (le_trans (by omega) (Bands.index_le j))) hf (by omega) (by omega)

theorem batch_main : ∃ N, ∀ n ≥ N, ¬GoalAt n → batch atPrime n :=
  batch_asymptotic (b₀:=120*2^2305+124) le_rfl


end
end A262954.LongLine
