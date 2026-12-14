import R6ca
open OMA.S_oeis_a262954
namespace A262954
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000

theorem decide_peak (g : Setup n (cutoff j) (cutoff i) K L)
    (ga : Spec n H j K s) (gb : Spec n H i L q)
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) L)
    (hh : tol s ≤ gain K L / 2) (hf : ¬GoalAt n) : Peak n 1 ∨ Peak n 2 := by
  have hl : 5 ≤ L := by have := gb.momentum.min;have := gb.exactK; omega
  rcases first g hl hv with ⟨p,hp⟩|hR
  · rcases second g hp with ⟨R,hR⟩|hR
    · exact Or.inl (induce ga (Or.inr ⟨rfl,hp⟩) g.small (Or.inl rfl) hR hh hf)
    have ht : tol q ≤ 0.008 := by
      apply le_trans (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^7)
        (pow_le_pow_right₀ (by norm_num) (by have := gb.momentum.min;omega : 7 ≤ q)))
      norm_num
    rw [← show top n 1 = 8*n+1 by simp [top]] at hR
    exact Or.inr (induce gb (Or.inl rfl) g.small (Or.inr rfl) hR ht hf)
  rw [← show top n 1 = 8*n+1 by simp [top]] at hR
  exact Or.inl (induce ga (Or.inl rfl) g.small (Or.inl rfl) hR hh hf)

theorem lower_power (hn : threshold s j ≤ n) : cutoff j^(120*s) ≤ 8*n+1 := by
  unfold threshold Bands.span at hn
  rw [mul_pow,← pow_mul,show (30*s)*4=120*s by omega] at hn
  omega

theorem big_width (hl : 0 < L) : ∃ i, ∀ Z : ℕ, i ≤ Z →
    2*(50+2*surplus) ≤ width Z L := by
  have hz : Filter.Tendsto (fun Z : ℕ => (Z:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  obtain ⟨i,hi⟩ := Filter.eventually_atTop.mp ((Real.tendsto_log_atTop.comp hz).eventually
    (Filter.eventually_ge_atTop (2*(50+2*surplus)*(4*L))))
  exact ⟨i,fun Z h => (le_div_iff₀ (by positivity)).mpr (hi Z h)⟩

end
end Divide
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
variable {b₀ : ℕ}
theorem scale_shift (h : cutoff (j+d)^(120*s) ≤ M) : cutoff j^(120*(2^d*s)) ≤ M := by
  rw [shift,← pow_mul,mul_left_comm] at h
  exact h

set_option maxHeartbeats 500000 in
theorem shell (e : deep b₀) (hd : tol (2^d) ≤ gain (2^d*(241*b₀)) (241*b₀)/2)
    (hn : threshold b₀ (j+d) ≤ n) (hn' : n < threshold b₀ (j+d+1))
    (hz : Large (cutoff j) (2^d*(241*b₀)) (241*b₀) (2^d*b₀))
    (hy : Large (cutoff (j+d)) (241*b₀) (241*b₀) b₀) (hlog : 500000 ≤ Real.log (cutoff j))
    (hstab : stable (cutoff (j+d)) (241*b₀))
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) (241*b₀)) (hf : ¬GoalAt n)
    (hj : Flex.atLeast (241*b₀) b₀ ≤ j)
    (hj' : Flex.atLeast (2^d*(241*b₀)) (2^d*b₀) ≤ j) :
    Peak n 1 ∨ Peak n 2 := by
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
  exact decide_peak g ge gs hv (hh.trans hd) hf

end
end Divide

end A262954
