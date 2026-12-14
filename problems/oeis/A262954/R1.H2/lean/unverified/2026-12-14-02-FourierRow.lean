import SmearRow
namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

def factorR (n U d : ℕ) : ℂ := wt (8*n+1) U d

def forecast (c n T U : ℕ) := ∑ d ∈ roughSet 2 (T+U),
  wt (8*n+1) U d * (Short.single c n d:ℝ)

def sound (F : ℕ → Finset ℕ) (c n T U i : ℕ) :=
  ∑ d ∈ roughSet 2 (T+U), factorR n U d * Spectrum.tone F c n 1 0 d i

def modes (F : ℕ → Finset ℕ) (c n T U W A q : ℕ) :=
  ∑ d ∈ roughSet 2 (T+U), factorR n U d * Spectrum.piece F c n 1 0 W A q d

theorem weight_filter (hr : R%8=1) (ht : M<(T+1)^2) (hu : 0<U) (c : ℕ) :
    row c M U R = ∑ d ∈ roughSet 2 (T+U), wt M U d *
      (if d ∣ R then (chi c d:ℝ) else 0) := by
  have hf : {d ∈ roughSet 2 (T+U) | d ∣ R} = R.divisors.filter (fun d => d≤T+U) := by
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
  rw [wt_zero ht hu (lt_of_not_ge (fun h => he (mem_filter.mpr ⟨hd,h⟩))),zero_mul]

theorem signal_eq (hx : (point n i)^4 < n) (ht : 8*n+1<(T+1)^2) (hu : 0<U) (c : ℕ) :
    signal c n U i = sound nonzero c n T U i + forecast c n T U := by
  rw [signal,weight_filter (by unfold Sift.residual; omega) ht hu,Complex.ofReal_sum,sound,
    forecast,Complex.ofReal_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hp,_,hr⟩ := mem_rough.mp hd
  have hm : d.Coprime (2*1) := by
    rw [mul_one,Nat.coprime_two_right,Nat.odd_iff]
    exact Straight.rough_odd le_rfl hr
  rw [Spectrum.tone_eq (by decide : 1<2) hm hr hp,one_mul,zero_add,factorR,
    Complex.ofReal_mul,Complex.ofReal_mul,← mul_add]
  simp only [Straight.block_iff hp hx,Complex.ofReal_ratCast,sub_add_cancel]
  split <;> simp

theorem transform (F : ℕ → Finset ℕ) (c n T U W A q : ℕ) :
    smear W A q (sound F c n T U) 0 = modes F c n T U W A q := by
  unfold sound modes
  rw [smear_sum]
  apply sum_congr rfl
  intro d _
  rw [smear_mul,Spectrum.apply_tone]

theorem constant (hw : 0<W) (z : ℂ) (A q b : ℕ) :
    smear W A q (fun _ => z) b = A*z := by
  induction q generalizing b with
  | zero => simp [smear]
  | succ q ih =>
    simp only [smear,ih,sum_const,card_range,nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hw.ne' : (W:ℂ) ≠ 0)]

theorem spectrum_eq (hn : (2*H)^4≤n) (ht : 8*n+1<(T+1)^2) (hu : 0<U)
    (hw : 0<W) (ha : A+q*W ≤ H) (c : ℕ) :
    smear W A q (signal c n U) 0 =
      modes nonzero c n T U W A q + A*(forecast c n T U:ℂ) := by
  have he (i) (hi : i<H) := signal_eq (i:=i) (phase_spec hn hi).1 ht hu c
  rw [smear_congr he (by omega : 0+A+q*W≤H),Spectrum.smear_add,transform,constant hw]

end
end A262954.Taper
