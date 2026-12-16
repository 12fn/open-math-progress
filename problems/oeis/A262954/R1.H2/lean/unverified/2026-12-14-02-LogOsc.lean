import GapRow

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

def tax (n X d : ℕ) := weight n d*kernel X d*(chi 1 d:ℝ)

def oscillation (n X b i : ℕ) : ℂ :=
  ∑ d∈roughSet 2 X,(tax n X d:ℂ)*LowFreq.packet n 1 b d i

theorem tax_packet (hd : d∈roughSet 2 X) (n b i : ℕ) :
    (tax n X d:ℂ)*LowFreq.packet n 1 b d i =
      (↑((weight n d*kernel X d)*((hits n d (b+i) 1).card -
        (1:ℝ)*(blocked n d).card/d)):ℂ) := by
  have hm : Bilinear.smooth 2 1 := fun p hp h => (hp.not_dvd_one h).elim
  have hp := (Wide.odd_mem.mp hd).1
  have ho := (Wide.odd_mem.mp hd).2.2
  rw [LowFreq.packet_eq (by decide : 1<2) hm (mem_filter.mp hd).2 hp,Short.single,if_pos ho,
    hits,tax,one_mul]
  simp only [range_one,filter_singleton,add_zero]
  unfold chi
  split_ifs <;> norm_num <;> ring

theorem osc_centered (n X b i : ℕ) :
    oscillation n X b i = (centered n X (b+i) 1:ℂ) := by
  rw [oscillation,centered,Complex.ofReal_sum]
  apply Eq.trans (sum_congr rfl fun _ hd => tax_packet hd n b i)
  simp only [Nat.cast_one]
  apply sum_subset (filter_subset ..)
  intro d hd hn
  have ho : d%2≠1 := fun h => hn (Wide.odd_mem.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,h⟩)
  simp [hits,Window.blocked_even ho]

theorem osc_empty (hf : ¬GoalAt n) (hn : (2*H)^4≤n) (hh : b+L≤H) (hx : 8*n+1≤X)
    (he : emptyLine n b L) (hi : i<L) :
    oscillation n X b i = -(forecast (rated n) X:ℂ) := by
  rw [osc_centered,centered_eq hn (by omega : b+i+1≤H) hx,sum_range_one,add_zero,
    empty_score hf hn hh he hi X]
  simp

def tones (T : ℕ → Finset ℕ) (n X b W j : ℕ) :=
  ∑ d∈roughSet 2 X,(tax n X d:ℂ)*blockSum T n 1 b W 1 j d

theorem osc_apply (n X b W j : ℕ) :
    smear W 1 j (oscillation n X b) 0 = tones nonzero n X b W j := by
  unfold oscillation tones
  rw [LowFreq.smear_sum]
  exact sum_congr rfl fun d _ => by rw [LowFreq.smear_mul,LowFreq.apply_packet]

theorem tones_empty (hf : ¬GoalAt n) (hn : (2*H)^4≤n) (hh : b+L≤H) (hx : 8*n+1≤X)
    (he : emptyLine n b L) (hw : 0<W) (hj : j*(W-1)<L) :
    tones nonzero n X b W j = -(forecast (rated n) X:ℂ) := by
  rw [← osc_apply]
  exact Explicit.smear_const hw (fun _ hi => osc_empty hf hn hh hx he hi) (by omega)

end
end A262954.LogMean

