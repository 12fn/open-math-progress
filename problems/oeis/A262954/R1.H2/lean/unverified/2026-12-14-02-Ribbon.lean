import Voices
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def avg (c n H T m i : ℕ) := ∑ d ∈ roughSet 2 (2*T),
    (panel n H T m d i:ℂ)*(Short.single c n d:ℂ)

def kept (c n H T m W i : ℕ) :=
  layer (fun d => band d W) c n H T m i + avg c n H T m i

def test (c n H T m W A q : ℕ) :=
  (smear W A q (kept c n H T m W) 0).re

theorem weight_filter (hr : R%8=1) (T m c : ℕ) :
    row c T m R = ∑ d ∈ roughSet 2 (2*T), weight T m R d *
      (if d ∣ R then (chi c d:ℝ) else 0) := by
  have hf : {d ∈ roughSet 2 (2*T) | d ∣ R} = R.divisors.filter (fun d => d≤2*T) := by
    ext d
    rw [mem_filter,mem_filter,mem_rough,Nat.mem_divisors]
    refine ⟨fun ⟨⟨_,hl,_⟩,h⟩ => ⟨⟨h,by omega⟩,hl⟩,?_⟩
    rintro ⟨⟨h,hh⟩,hl⟩
    refine ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),hl,?_⟩,h⟩
    intro p hp hd
    have := hp.two_le
    have := hd.trans h
    by_contra! hv
    have : p=2 := by omega
    subst p
    omega
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,hf,row]
  symm
  apply sum_subset (filter_subset ..)
  intro d hd he
  have h : 2*T < d := lt_of_not_ge (fun h => he (mem_filter.mpr ⟨hd,h⟩))
  rw [weight,if_neg (by omega),if_neg h.not_ge,zero_mul]

theorem signal_eq (g : Box n H T) (hi : i<H) (c m : ℕ) :
    signal c n T m i = layer nonzero c n H T m i + avg c n H T m i := by
  have hx : (point n i)^4<n := (phase_spec g.le hi).1
  rw [signal,weight_filter (by unfold Sift.residual;omega),Complex.ofReal_sum,layer,
    avg,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hp,_,hr⟩ := mem_rough.mp hd
  have hm : d.Coprime (2*1) := by
    rw [mul_one,Nat.coprime_two_right,Nat.odd_iff]
    exact Straight.rough_odd le_rfl hr
  rw [chan,Spectrum.tone_eq (by decide : 1<2) hm hr hp,one_mul,zero_add,
    ← mul_add,panel_eq g hi hp,Complex.ofReal_mul]
  simp only [Straight.block_iff hp hx,Complex.ofReal_ratCast,sub_add_cancel]
  split <;> simp


theorem ribbon (g : Box n H T) (hi : i<H) (c m W : ℕ) :
    signal c n T m i = kept c n H T m W i + layer (highBand W) c n H T m i := by
  rw [signal_eq g hi,kept,add_right_comm]
  congr 1
  rw [layer,layer,layer,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [chan,chan,chan,← mul_add,Spectrum.tone,Spectrum.tone,Spectrum.tone,← mul_add,
    ← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun a _ => by
    rw [add_comm,highBand,sum_sdiff (show band d W ⊆ nonzero d from filter_subset ..)]

theorem required (hc : c=1 ∨ c=2) (hf : ¬GoalAt n) (g : Box n H T)
    (hw : 0<W) (hW : 8*(4*N m)*W ≤ H) (ha : A+q*W≤H) :
    test c n H T m W A q ≤ 8+A*(tax (8*n+1) m+toll T m q) := by
  have hh := observed (m:=m) hc hf g hw ha
  rw [smear_congr (fun i hi => ribbon g hi c m W) (by omega : 0+A+q*W ≤ H),
    Spectrum.smear_add,Complex.add_re] at hh
  have hh' := (Complex.abs_re_le_norm _).trans (discard g hw hW ha c)
  unfold test
  linarith only [hh,(abs_le.mp hh').1]

end
end A262954.Majority
