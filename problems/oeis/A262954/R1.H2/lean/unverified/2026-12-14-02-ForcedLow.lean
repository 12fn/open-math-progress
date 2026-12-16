import LogHigh

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}
open SplitSieve (point)
variable {S : Finset ℕ}
open MainWeight (roughSet)
open LowFreq (smear blockSum band nonzero highBand)

open Spectrum (bits)

def rounds (n : ℕ) := 4*bits n+4
def span (n L : ℕ) := (L-1)/rounds n + 1

theorem span_ok (hl : 0<L) (n : ℕ) :
    0 < span n L ∧ rounds n*(span n L-1)<L := by
  rw [span,Nat.add_sub_cancel]
  exact ⟨Nat.succ_pos _,(Nat.mul_div_le _ _).trans_lt (by omega)⟩

theorem high_small (hw : 0<W) (n b : ℕ) :
    ‖tones (highBand W) n (8*n+1) b W (rounds n)‖ ≤ 1/16 := by
  apply (high_price hw n _ b _).trans
  have hh : ((↑(8*n+1:ℕ)):ℝ) ≤ 2^bits n := by exact_mod_cast Majority.precision n
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 4)
    (by positivity)).trans
  rw [rounds,mul_comm 4,pow_add,← pow_mul,div_pow,one_pow]
  norm_num

def lowPart (n b W : ℕ) := (tones (fun d => band d W) n (8*n+1) b W (rounds n)).re

theorem low_empty (hf : ¬GoalAt n) (hn : (2*H)^4≤n) (hh : b+L≤H)
    (he : emptyLine n b L) (hw : 0<W) (hj : rounds n*(W-1)<L) :
    lowPart n b W < -(1/10:ℝ) := by
  have hh' := tones_empty hf hn hh le_rfl he hw hj
  have ht := high_small hw n b
  rw [← tones_split,hh'] at ht
  have h := (Complex.abs_re_le_norm _).trans ht
  rw [Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at h
  unfold lowPart
  linarith only [(abs_le.mp h).1,uniform_forecast n (show 0<8*n+1 by omega)]

theorem forced_low (hf : ¬GoalAt n) (hn : (4*L)^4≤n) :
    ∃ b, (b=0 ∨ b=L) ∧ ∀ W, 0<W → rounds n*(W-1)<L → lowPart n b W < -(1/10:ℝ) := by
  have hh : (2*(2*L))^4≤n := by rw [show 2*(2*L)=4*L by omega]; exact hn
  rcases empty_half hf L with h|h
  · exact ⟨0,.inl rfl,fun _ hw hj => low_empty hf hh (by omega) h hw hj⟩
  exact ⟨L,.inr rfl,fun _ hw hj => low_empty hf hh (by omega) h hw hj⟩

theorem direct_low (hf : ¬GoalAt n) (hn : (4*L)^4≤n) (hl : 0<L) :
    lowPart n 0 (span n L) < -(1/10:ℝ) ∨ lowPart n L (span n L) < -(1/10:ℝ) := by
  obtain ⟨b,hb,h⟩ := forced_low hf hn
  have hv := h _ (span_ok hl n).1 (span_ok hl n).2
  rcases hb with hb|hb <;> rw [hb] at hv
  · exact .inl hv
  exact .inr hv

end
end A262954.LogMean

