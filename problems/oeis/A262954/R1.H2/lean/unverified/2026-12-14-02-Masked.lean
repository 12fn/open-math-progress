import Uniform
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Wave
variable {P : ℕ → ℝ}

def mask (P : ℕ → ℝ) (g : ℕ → ℂ) (i : ℕ) := (P i:ℂ)*g i
theorem damped_mul (g : Box n H T) (hP : Poly n H j u P) (hw : 0<W) (hd : 0<d)
    (hh : h ∈ highBand W d) (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (a : ℕ) :
    ‖smear W A q (fun i => (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-a)*(h/(d:ℝ)))) 0‖ ≤
      A*(u*price m)*(3/4:ℝ)^q := by
  have ht : 2*d ≤ W*((h:ℤ).bmod d).natAbs :=
    le_of_not_gt (fun he => (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨(mem_sdiff.mp hh).1,he⟩))
  have he (i : ℕ) : (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-a)*(h/(d:ℝ))) =
      e (-(a:ℝ)*(h/(d:ℝ)))*wave (fun i => P i*panel n H T m d i) (h/(d:ℝ)) i := by
    rw [wave,sub_eq_neg_add,add_mul,e_add,mul_left_comm]
  simp_rw [he]
  rw [smear_mul,_root_.norm_mul,e_norm,one_mul]
  exact shrink hw (LowFreq.high_le hw hd ht) hW ha (hP.mul (poly_panel g d m))

theorem channel_mul (g : Box n H T) (hP : Poly n H j u P) (hw : 0<W) (hd : 0<d)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (c : ℕ) :
    ‖smear W A q (mask P (chan (highBand W) c n H T m d)) 0‖ ≤
      (blocked n d).card*(A*(u*price m)*(3/4:ℝ)^q) := by
  have hu := hP.nn
  have hp : 0 ≤ price m := by unfold price;positivity
  have hc : (highBand W d).card ≤ d :=
    (card_le_card (show highBand W d ⊆ range d from sdiff_subset.trans
      (erase_subset ..))).trans (card_range _).le
  let f (a h i : ℕ) := (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-offset n 1 0 d a)*(h/(d:ℝ)))
  have he : mask P (chan (highBand W) c n H T m d) = fun i =>
      ((chi c d:ℂ)/d)*∑ a ∈ blocked n d,∑ h ∈ highBand W d,f a h i := by
    funext i
    rw [mask,chan,Spectrum.tone,← mul_assoc,mul_left_comm]
    simp only [mul_sum,f,Complex.ofReal_mul]
  have hb : ‖(chi c d:ℂ)‖ = 1 := by unfold chi;split <;> norm_num
  rw [he,smear_mul,smear_sum,_root_.norm_mul,norm_div,hb,Complex.norm_natCast,one_div,
    inv_mul_le_iff₀ (by positivity),mul_left_comm,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le ..).trans (sum_le_sum fun a _ => ?_)
  rw [smear_sum]
  apply (norm_sum_le ..).trans
  have hh := sum_le_sum (s:=highBand W d) fun h hh =>
    damped_mul g hP hw hd hh hW ha (offset n 1 0 d a)
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

theorem discard_mul (g : Box n H T) (hP : Poly n H j u P) (hw : 0<W)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (c : ℕ) :
    ‖smear W A q (mask P (layer (highBand W) c n H T m)) 0‖ ≤ u*(A*toll T m q) := by
  have hu := hP.nn
  have hp : 0 ≤ price m := by unfold price;positivity
  have hc : (roughSet 2 (2*T)).card ≤ 2*T := by
    have hh : roughSet 2 (2*T) ⊆ Icc 1 (2*T) := filter_subset ..
    simpa using card_le_card hh
  rw [show mask P (layer (highBand W) c n H T m) = (fun i => ∑ d ∈ roughSet 2 (2*T),
      mask P (chan (highBand W) c n H T m d) i) by funext i; simp only [mask,layer,mul_sum]]
  rw [smear_sum]
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _d ∈ roughSet 2 (2*T), 2*(T:ℝ)*(A*(u*price m)*(3/4:ℝ)^q))
  · apply sum_le_sum
    intro d hd
    obtain ⟨hd,hl,_⟩ := mem_rough.mp hd
    have hh : (blocked n d).card ≤ 2*T := (card_filter_le ..).trans ((card_range d).le.trans hl)
    exact (channel_mul g hP hw hd hW ha c).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity))
  rw [sum_const,nsmul_eq_mul,toll]
  exact (mul_le_mul_of_nonneg_right (show ((roughSet 2 (2*T)).card:ℝ) ≤ 2*T by exact_mod_cast hc)
    (by positivity)).trans_eq (by ring)

end
end A262954.Majority
