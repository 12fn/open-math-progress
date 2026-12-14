import R6bh
open OMA.S_oeis_a262954
namespace A262954
namespace Flex
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
variable {b₀ : ℕ}
theorem shell (e : Params q u w (241*b₀) b₀) (hd : tol (2^d) ≤ gain (2^d*(241*b₀)) (241*b₀)/2)
    (hn : threshold b₀ (j+d) ≤ n) (hn' : n < threshold b₀ (j+d+1))
    (hz : Large (cutoff j) (2^d*(241*b₀)) (241*b₀) (2^d*b₀))
    (hy : Large (cutoff (j+d)) (241*b₀) (241*b₀) b₀) (hlog : 500000 ≤ Real.log (cutoff j))
    (hstab : stable (cutoff (j+d)) (241*b₀)) (hf : ¬GoalAt n)
    (hj : atLeast (241*b₀) b₀ ≤ j)
    (hj' : atLeast (2^d*(241*b₀)) (2^d*b₀) ≤ j) :
    LargeSum q n 1 ∨ LargeSum q n 2 := by
  have hb := e.high'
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
  obtain ⟨H,hH,hn₁,hn₂⟩ := maximum (Nat.zero_lt_of_lt (cutoff_le _)) h₂.space
  have hn₃ := near (h₂.len.trans_le hH) hn₂
  have hh₀ : cutoff (j+d)^(29*b₀) ≤ H := by
    apply le_trans _ hH
    exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt (cutoff_le _)) (by omega)
  have ht : cutoff j^(29*(2^d*b₀)) ≤ H := by
    rwa [shift,← pow_mul,show 2^d*(29*b₀)=29*(2^d*b₀) by ring] at hh₀
  have hy₁ : cutoff (j+d) ≤ cutoff j^(2^d*w) := by
    rw [shift]
    exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt (cutoff_le _))
      (Nat.le_mul_of_pos_right _ (by have := e.large; omega))
  have hy₂ : cutoff (j+d) ≤ cutoff (j+d)^w := Nat.le_self_pow (by have := e.large;omega) _
  have g₁ := enlarge h₁ (order j d) hH hn₁
  have g₂ := enlarge h₂ le_rfl hH hn₁
  rcases tight_panels g with ⟨R,hR⟩|hR
  · have hh : tol (2^d*b₀) ≤ tol (2^d) := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hl))
    exact Or.inl (largeSum (e.grow d) g₁ hj' hy₁ hn₃ ht <|
      panelT_bias (e.grow d).toEnough g₁ hz.ready.fine (Or.inl rfl) hR (hh.trans hd) hf)
  have hh : tol b₀ ≤ 0.008 := by
    apply le_trans (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^7)
      (pow_le_pow_right₀ (by norm_num) (by omega : 7 ≤ b₀)))
    norm_num
  exact Or.inr (largeSum e g₂ (hj.trans (Nat.le_add_right _ d)) hy₂ hn₃ hh₀ <|
    panelT_bias e.toEnough g₂ hy.ready.fine (Or.inr rfl) hR hh hf)


end
end Flex
namespace Flex
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
theorem main (q : ℕ) : ∃ N, ∀ n ≥ N, ¬GoalAt n → LargeSum q n 1 ∨ LargeSum q n 2 := by
  obtain ⟨u,w,b₀,e⟩ := choices q
  have hb := e.high'
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  obtain ⟨d,hd⟩ := gain_scale (241*b₀)
  obtain ⟨j₁,h₁⟩ := late (by positivity : 0 < 2^d*(241*b₀)) (241*b₀) (2^d*b₀)
  obtain ⟨j₂,h₂⟩ := late (by positivity : 0 < 241*b₀) (241*b₀) b₀
  obtain ⟨j₃,h₃⟩ := big_log
  obtain ⟨j₄,h₄⟩ := late_stable (241*b₀)
  let J := j₁+j₂+j₃+j₄+atLeast (241*b₀) b₀+atLeast (2^d*(241*b₀)) (2^d*b₀)
  refine ⟨threshold b₀ (J+d),?_⟩
  intro n hn hf
  obtain ⟨i,hi,ha,hb'⟩ := greedy_step (threshold b₀) (Bands.threshold_large hl) hn
  unfold J at hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+d := ⟨i-d,by omega⟩
  exact shell e hd ha hb'
    (h₁ _ (le_trans (by omega) (Bands.index_le j)))
    (h₂ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₃ _ (le_trans (by omega) (Bands.index_le j)))
    (h₄ _ (le_trans (by omega) (Bands.index_le (j+d)))) hf (by omega) (by omega)


end
end Flex

end A262954
