import FastSharper
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem fast_to_high (s : ℕ) : (fast b n s).card ≤ (highRatio b n (2*s)).card := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(h.fast_jump hi).le⟩

theorem sixtyfour60 (hc : ¬(X n).Prime) (hk : K b n ≤ 2^38) :
    64 ≤ (highRatio b n 60).card := by
  have hl := h.log_lower hc
  exact (h.fast_card_sharp (s:=30) (m:=8) hc hk (by decide) (by decide)
    (by decide) (by omega)).trans (h.fast_to_high 30)

theorem sixtyfour28 (hc : ¬(X n).Prime) (hk : K b n ≤ 2^54) :
    64 ≤ (highRatio b n 28).card := by
  have hl := h.log_lower hc
  exact (h.fast_card_sharp (s:=14) (m:=8) hc hk (by decide) (by decide)
    (by decide) (by omega)).trans (h.fast_to_high 14)

theorem ratios372 (hc : ¬(X n).Prime) (hk : K b n ≤ 1024) :
    372 ≤ (highRatio b n 28).card := by
  have hd : expense (fast b n 14) b n ≤ (12+1024*(12+2^14))*B b := by
    have ht : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
    have hb := h.root112 hc
    have hg := h.fast_kept 14
    unfold expense
    linarith only [ht,hb,hg,Nat.mul_le_mul_right (B b) hk,hk]
  have hr := h.sharp_number hc hd (by decide : 1200 ≤ 1200) (by decide +kernel)
  exact le_trans (by omega) (h.fast_to_high 14)

end Cycle
end ZeroSpacing

