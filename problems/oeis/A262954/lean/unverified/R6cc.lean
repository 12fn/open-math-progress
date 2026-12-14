import R6cb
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
theorem asymptotic {b₀ : ℕ} (e : deep b₀) :
    ∃ N, ∀ n ≥ N, ¬GoalAt n → Peak n 1 ∨ Peak n 2 := by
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
  exact shell e hd ha hb'
    (h₁ _ (le_trans (by omega) (Bands.index_le j)))
    (h₂ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₃ _ (le_trans (by omega) (Bands.index_le j)))
    (h₄ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₅ _ (le_trans (by omega) (Bands.index_le j))) hf (by omega) (by omega)

theorem main : ∃ N, ∀ n ≥ N, ¬GoalAt n → Peak n 1 ∨ Peak n 2 :=
  asymptotic (b₀:=120*2^2305+124) le_rfl

end
end Divide

end A262954
