import R6al
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)
open Bands (freq modSet)
open MainWeight (cap)
variable {d a₀ b₀ : ℕ}
open Bands (span' threshold)

theorem stage_bias (hb : high b₀) (hd : tol (2^d) ≤ gain (2^d*(241*b₀)) (241*b₀)/2)
    (hn : threshold b₀ (j+d) ≤ n) (hn' : n < threshold b₀ (j+d+1))
    (hz : Large (cutoff j) (2^d*(241*b₀)) (241*b₀) (2^d*b₀))
    (hy : Large (cutoff (j+d)) (241*b₀) (241*b₀) b₀) (hf : ¬GoalAt n) :
    Bias 1 n (span' b₀ (j+d)) j (2^d*(241*b₀)) (2^d*b₀) ∨
    Bias 2 n (span' b₀ (j+d)) (j+d) (241*b₀) b₀ := by
  have h₁ := base_step hb hn hn' hz.wide
  have h₂ := base_second hb hn hn' hy.wide
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  have hg : Stage n (cutoff j) (cutoff (j+d)) (2^d*(241*b₀)) (241*b₀) :=
    ⟨by have h := h₁.len; have := MainWeight.size_of_gap hz.ready.fine.1 h₁.space
        exact le_trans (by omega) ((Nat.le_self_pow (by decide : 4≠0) _).trans this),
      hz.log,fit hb hn,order ..,hz.ready.fine,hy.ready,by positivity,by positivity,
      h₁.roof,h₂.roof,hz.cells,hz.small⟩
  rcases alternative hg with ⟨R,hR⟩|hR
  · have hh : tol (2^d*b₀) ≤ tol (2^d) := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hl))
    exact Or.inl (panel_bias h₁ hz.ready.fine (Or.inl rfl) hR (hh.trans hd) hf)
  have hh : tol b₀ ≤ 1 := by
    rw [tol,div_le_iff₀ (by positivity),one_mul]; exact one_le_pow₀ (by norm_num)
  exact Or.inr (panel_bias h₂ hy.ready.fine (Or.inr rfl) hR hh hf)

theorem large_bias (hb : high b₀) :
    ∃ d J, ∀ n ≥ threshold b₀ (J+d), ¬GoalAt n → ∃ j ≥ J,
      threshold b₀ (j+d) ≤ n ∧ n < threshold b₀ (j+d+1) ∧
      (Bias 1 n (span' b₀ (j+d)) j (2^d*(241*b₀)) (2^d*b₀) ∨
       Bias 2 n (span' b₀ (j+d)) (j+d) (241*b₀) b₀) := by
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  obtain ⟨d,hd⟩ := gain_scale (241*b₀)
  obtain ⟨j₁,h₁⟩ := late (by positivity : 0 < 2^d*(241*b₀)) (241*b₀) (2^d*b₀)
  obtain ⟨j₂,h₂⟩ := late (by positivity : 0 < 241*b₀) (241*b₀) b₀
  refine ⟨d,j₁+j₂,?_⟩
  intro n hn hf
  obtain ⟨i,hi,ha,hb'⟩ := greedy_step (threshold b₀) (Bands.threshold_large hl) hn
  obtain ⟨j,rfl⟩ : ∃ j, i=j+d := ⟨i-d,by omega⟩
  exact ⟨j,by omega,ha,hb',stage_bias hb hd ha hb'
    (h₁ _ (le_trans (by omega) (Bands.index_le j)))
    (h₂ _ (le_trans (by omega) (Bands.index_le (j+d)))) hf⟩

end
end Joint

end A262954
