import R6ax
open OMA.S_oeis_a262954
namespace A262954
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd)
variable {T U : Finset ℕ} {l₁ l₂ : ℝ}
open Bands (span' threshold)
variable {b₀ : ℕ}

theorem late_stable (L : ℕ) : ∃ i, ∀ Y ≥ i, stable Y L := by
  have hz : Filter.Tendsto (fun Y : ℕ => (Y:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_log_atTop.comp hz
  have hs : 0 < spare L / 100 := by have := spare_pos L; positivity
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop 2,
    hz.eventually (Filter.eventually_ge_atTop (4/(spare L/100))),
    ht.eventually (Filter.eventually_ge_atTop (4*Eight.limit/(spare L/100))),
    hz.eventually (Filter.eventually_ge_atTop
      (4*L*(L+1:ℝ)*(2*Real.exp (4*(L+7)))/0.001))] with Y hy hi hj hm
  have h₁ : 0 < (Y:ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have h₂ : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hy)
  refine ⟨?_,?_,?_⟩
  · rw [div_le_iff₀ h₁,mul_comm (spare L/100)]
    exact (div_le_iff₀ hs).mp hi
  · rw [div_le_iff₀ h₂,mul_comm (spare L/100)]
    exact (div_le_iff₀ hs).mp hj
  rw [Joint.cost,MainWeight.lossFactor,div_mul_eq_mul_div,div_le_iff₀ h₁,mul_comm (0.001:ℝ)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<0.001)).mp hm

theorem big_log : ∃ i, ∀ Z : ℕ, i ≤ Z → 500000 ≤ Real.log Z := by
  have hz : Filter.Tendsto (fun Z : ℕ => (Z:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp ((Real.tendsto_log_atTop.comp hz).eventually
    (Filter.eventually_ge_atTop _))

theorem relative (hb : high b₀) (hn : threshold b₀ (j+d) ≤ n) :
    Real.log (cutoff j) ≤ unit (8*n+1) := by
  have h₁ : cutoff j^10000 ≤ 8*n+1 := by
    have ht : cutoff j^10000 ≤ Bands.span b₀ (j+d) := by
      unfold Bands.span
      exact (Nat.pow_le_pow_left (order j d) 10000).trans
        (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (cutoff_le _)) (by have := hb.min;omega))
    have hu := Nat.le_self_pow (by decide : 4≠0) (4*Bands.span b₀ (j+d))
    unfold threshold at hn
    omega
  have he := Real.log_le_log (by exact_mod_cast pow_pos (Nat.zero_lt_of_lt (cutoff_le j)) 10000 :
    (0:ℝ) < ↑(cutoff j^10000:ℕ)) (by exact_mod_cast h₁ :
    (↑(cutoff j^10000:ℕ):ℝ) ≤ ↑(8*n+1:ℕ))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
  unfold unit
  linarith only [he]

end
end Tight
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd)
variable {T U : Finset ℕ} {l₁ l₂ : ℝ}
open Bands (span' threshold)
variable {b₀ : ℕ}
theorem strong_bias (hb : high b₀) (hd : tol (2^d) ≤ gain (2^d*(241*b₀)) (241*b₀)/2)
    (hn : threshold b₀ (j+d) ≤ n) (hn' : n < threshold b₀ (j+d+1))
    (hz : Large (cutoff j) (2^d*(241*b₀)) (241*b₀) (2^d*b₀))
    (hy : Large (cutoff (j+d)) (241*b₀) (241*b₀) b₀) (hlog : 500000 ≤ Real.log (cutoff j))
    (hstab : stable (cutoff (j+d)) (241*b₀)) (hf : ¬GoalAt n) :
    Spike 1 n (span' b₀ (j+d)) j (2^d*(241*b₀)) (2^d*b₀) ∨
    Spike 2 n (span' b₀ (j+d)) (j+d) (241*b₀) b₀ := by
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
  rcases tight_panels g with ⟨R,hR⟩|hR
  · have hh : tol (2^d*b₀) ≤ tol (2^d) := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hl))
    exact Or.inl (panelT_bias h₁ hz.ready.fine (Or.inl rfl) hR (hh.trans hd) hf)
  have hh : tol b₀ ≤ 0.008 := by
    apply le_trans (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^7)
      (pow_le_pow_right₀ (by norm_num) (by omega : 7 ≤ b₀)))
    norm_num
  exact Or.inr (panelT_bias h₂ hy.ready.fine (Or.inr rfl) hR hh hf)

theorem strong (hb : high b₀) :
    ∃ d J, ∀ n ≥ threshold b₀ (J+d), ¬GoalAt n → ∃ j ≥ J,
      threshold b₀ (j+d) ≤ n ∧ n < threshold b₀ (j+d+1) ∧
      (Spike 1 n (span' b₀ (j+d)) j (2^d*(241*b₀)) (2^d*b₀) ∨
       Spike 2 n (span' b₀ (j+d)) (j+d) (241*b₀) b₀) := by
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  obtain ⟨d,hd⟩ := gain_scale (241*b₀)
  obtain ⟨j₁,h₁⟩ := late (by positivity : 0 < 2^d*(241*b₀)) (241*b₀) (2^d*b₀)
  obtain ⟨j₂,h₂⟩ := late (by positivity : 0 < 241*b₀) (241*b₀) b₀
  obtain ⟨j₃,h₃⟩ := big_log
  obtain ⟨j₄,h₄⟩ := late_stable (241*b₀)
  refine ⟨d,j₁+j₂+j₃+j₄,?_⟩
  intro n hn hf
  obtain ⟨i,hi,ha,hb'⟩ := greedy_step (threshold b₀) (Bands.threshold_large hl) hn
  obtain ⟨j,rfl⟩ : ∃ j, i=j+d := ⟨i-d,by omega⟩
  exact ⟨j,by omega,ha,hb',strong_bias hb hd ha hb'
    (h₁ _ (le_trans (by omega) (Bands.index_le j)))
    (h₂ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₃ _ (le_trans (by omega) (Bands.index_le j)))
    (h₄ _ (le_trans (by omega) (Bands.index_le (j+d)))) hf⟩


end
end Tight

end A262954
