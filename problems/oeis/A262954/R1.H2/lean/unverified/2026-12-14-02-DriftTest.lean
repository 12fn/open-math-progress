import MeanCap
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open Wide (height grid transition start)
open Majority (spanT)
open Spectrum (freq)
def burst (n j : ℕ) (u : ℝ) :=
  ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (width n (laps j)),
    allowance (laps j) u < ‖sweep n d (width n (laps j)) 0 1 (freq z)‖

def test (n Z X k s j : ℕ) (δ u : ℝ) :=
  2≤Z ∧ Z ≤ start (spanT n) 1 ∧ 2^s*Z^s ≤ start (spanT n) 1 ∧
  2*spanT n≤X ∧ X≤2^k ∧ budgetOK n Z k s δ u ∧
  grid n ≠ 1 ∧ laps j+2≤4*bits n ∧ 0<u ∧ limit n≤2^j*u ∧ 8*(1+LogBound.tau n)<height n*u

theorem drift_test (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n)
    (ht : test n Z X k s j δ u) : ¬calm n Z X δ ∨ burst n j u := by
  obtain ⟨hz,hl,hd,hx,hk,hb,hg,hm,hu,hj,hh⟩ := ht
  by_cases hc : calm n Z X δ
  · right
    obtain ⟨d,hD,he⟩ := stationary hn hf ha hg hm (show oriented 0 1 by norm_num [oriented]) hu hj hh
    refine ⟨d,hD,he.resolve_left ?_⟩
    obtain ⟨lo,up⟩ := mem_Icc.mp hD
    have hs : shallow n d := fun p hp h => Wide.shallow_of hn hf ha p hp (h.trans up)
    exact (hc.predictCap hs hz (hl.trans lo) (up.trans hx) hk (hd.trans lo) hb).not_gt
  exact .inl hc

def stressed (n : ℕ) := ∀ Z X k s j δ u, test n Z X k s j δ u → ¬calm n Z X δ ∨ burst n j u

end
end A262954.Window
