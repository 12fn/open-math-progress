import CleanRow

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem Ladder.bend_zero (w : Ladder X A B Y) (hd : X≤d) :
    bend X A B Y d=0 := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  have ha' := w.hi.trans hd
  have hb' := w.mid.trans ha'
  simp [bend,ramp,rise_zero hx hd,rise_zero ha ha',rise_zero hb hb',
    rise_zero w.pos (w.lo.trans hb')]

theorem Ladder.score_hits (w : Ladder X A B Y) (hx : (point n i)^4<n) :
    bendScore X A B Y (res n (point n i)) =
    ∑ d∈Icc 1 X with (point n i)%d∈blocked n d,signOdd d * bend X A B Y d := by
  symm
  have hp : 0<res n (point n i) := by unfold res;omega
  have hs : ((Icc 1 X).filter fun d => (point n i)%d∈blocked n d) ⊆ (res n (point n i)).divisors := by
    intro d hd
    obtain ⟨hd,hb⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨(Straight.block_iff (mem_Icc.mp hd).1 hx).mp hb,hp.ne'⟩
  apply sum_subset hs
  intro d hd h
  have hd' := (Nat.mem_divisors.mp hd).1
  have hd₀ := Nat.pos_of_dvd_of_pos hd' hp
  have hh := (Straight.block_iff hd₀ hx).mpr hd'
  rw [mem_filter,mem_Icc] at h
  rw [w.bend_zero (show X≤d by by_contra hl;exact h ⟨⟨hd₀,by omega⟩,hh⟩),mul_zero]

def cleanError (n b L X A B Y : ℕ) :=
    ∑ d∈Icc 1 X with d.Coprime (8*n+1),signOdd d*bend X A B Y d *
      ((cleanHits n b L d).card - cleanCount n b L * (blocked n d).card/d)

theorem Ladder.clean_eq (w : Ladder X A B Y) (hn : (2*H)^4≤n) (hh : b+L≤H) :
    cleanError n b L X A B Y =
    (∑ i∈cleanLine n b L, bendScore X A B Y (res n (point n (b+i)))) -
      cleanCount n b L * bendSum (unram n) X A B Y := by
  have he (i) (hi : i∈cleanLine n b L) : point n (b+i)^4<n := by
    have ht := mem_range.mp (mem_filter.mp hi).1
    exact (phase_spec hn (show b+i<H by omega)).1
  rw [sum_congr rfl (fun i hi => w.score_hits (he i hi))]
  simp only [sum_filter]
  rw [sum_comm,bendSum,mul_sum,← sum_sub_distrib,cleanError,sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter,sum_const,nsmul_eq_mul,unram_eq]
  change _ = (↑(cleanHits n b L d).card:ℝ) * _ - _
  split
  · ring
  next h =>
    rw [clean_mod hn hh (mem_Icc.mp hd).1 h,card_empty]
    ring

end
end A262954.LogMean

