import R3ba
open OMA.S_oeis_a262954
namespace A262954

namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

def span (s j : ℕ) := (cutoff j)^(30*s)
def threshold (s j : ℕ) := (4*span s j)^4

theorem index_le (j : ℕ) : j ≤ cutoff j := by
  have he : j < 2^j := Nat.lt_two_pow_self
  exact he.le.trans (Nat.pow_le_pow_right (by decide) he.le)

theorem threshold_large (hs : 0 < s) (j : ℕ) : j ≤ threshold s j := by
  have hu : cutoff j ≤ span s j := Nat.le_self_pow (by omega : 30*s ≠ 0) _
  exact (index_le j).trans (hu.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)))

theorem ready_eventually (K : ℕ) : ∃ J, ∀ j ≥ J, Straight.Ready j K := by
  have hz : Filter.Tendsto (fun j => (cutoff j:ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f:=fun j : ℕ => (j:ℝ))
      (fun j => by exact_mod_cast index_le j) tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hz
  apply Filter.eventually_atTop.mp
  filter_upwards [hl.eventually (Filter.eventually_ge_atTop (1:ℝ)),
    hl.eventually (Filter.eventually_ge_atTop (4*Straight.budget 10*40^20)),
    hz.eventually (Filter.eventually_ge_atTop ((2:ℝ)^130*((K:ℝ)+1)*2^K))]
    with j h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

theorem span_cap (hs : 11 ≤ s) (hn : n < threshold s (j+1)) :
    8*n+1 ≤ (cutoff j)^(241*s) := by
  have ht : n < 256*(cutoff j)^(240*s) := by
    rw [threshold,span,cutoff_succ,mul_pow,← pow_mul,← pow_mul,
      show 2*(30*s*4) = 240*s by omega] at hn
    exact hn
  have hz := cutoff_le j
  have he : 2048 ≤ (cutoff j)^s :=
    (Nat.pow_le_pow_left (by omega : 2 ≤ cutoff j) 11).trans
      (Nat.pow_le_pow_right (by omega) hs)
  rw [show 241*s = s+240*s by omega,pow_add]
  exact le_trans (by omega : 8*n+1 ≤ 2048*(cutoff j)^(240*s)) (Nat.mul_le_mul_right _ he)


def deviation (s j n X : ℕ) :=
  ∃ m ≤ (cutoff j)^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
    (span s j:ℚ)/(m:ℚ) * small j <
      |∑ i ∈ line (span s j) m r, beyond n (cutoff j) X i|

theorem scale_failure (hs : 120*2^257+124 ≤ s)
    (hr : Straight.Ready j (241*s))
    (hn : threshold s j ≤ n) (hn' : n < threshold s (j+1)) (hf : ¬ GoalAt n) :
    ∀ X, 0 < X → X ≤ (cutoff j)^10 → deviation s j n X := by
  intro X hx hx'
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  exact failure_line hn hf (span_cap (by omega) hn') hs
    (Nat.pow_le_pow_right hz (by omega : 4*s+498 ≤ 30*s))
    (by omega) hr hx hx'

theorem large_failure (hs : 120*2^257+124 ≤ s) :
    ∃ J, ∀ n ≥ threshold s J, ¬GoalAt n →
      ∃ j ≥ J, threshold s j ≤ n ∧ n < threshold s (j+1) ∧
        ∀ X, 0 < X → X ≤ (cutoff j)^10 → deviation s j n X := by
  obtain ⟨J,hJ⟩ := ready_eventually (241*s)
  refine ⟨J,?_⟩
  intro n hn hf
  obtain ⟨j,hj,hl,hu⟩ := greedy_step (threshold s) (threshold_large (by omega)) hn
  exact ⟨j,hj,hl,hu,scale_failure hs (hJ j hj) hl hu hf⟩

end
end Bands

end A262954
