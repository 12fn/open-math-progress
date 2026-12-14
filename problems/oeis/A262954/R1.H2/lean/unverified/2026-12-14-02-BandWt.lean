import FourierRow
namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

def low (c n T U W A q : ℕ) := modes (fun d => band d W) c n T U W A q
def loss (T U q : ℕ) : ℝ := 2*((T:ℝ)+U)^2*(1/2)^q

theorem low_eq (c n T U W A q : ℕ) :
    low c n T U W A q = ∑ d ∈ roughSet 2 (T+U) with W < 2*d,
      factorR n U d * Spectrum.piece (fun k => band k W) c n 1 0 W A q d := by
  symm
  apply sum_subset (filter_subset ..)
  intro d hd h
  have hb := band_empty (le_of_not_gt (fun hh => h (mem_filter.mpr ⟨hd,hh⟩)))
  simp [Spectrum.piece,hb]

theorem split_modes (c n T U W A q : ℕ) :
    modes nonzero c n T U W A q - low c n T U W A q =
      modes (highBand W) c n T U W A q := by
  rw [low,modes,modes,modes,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [← mul_sub,Spectrum.piece,Spectrum.piece,Spectrum.piece,← mul_sub,← sum_sub_distrib]
  exact congrArg _ (congrArg _ (sum_congr rfl fun a _ =>
    (sum_sdiff_eq_sub (show band d W ⊆ nonzero d from filter_subset ..)).symm))

theorem high_le (hw : 0<W) (c n T U A q : ℕ) :
    ‖modes (highBand W) c n T U W A q‖ ≤ A*loss T U q := by
  let S := roughSet 2 (T+U)
  have hc : S.card ≤ T+U := by
    have hh : S ⊆ Icc 1 (T+U) := filter_subset ..
    simpa using card_le_card hh
  have hh (d) (hd : d ∈ S) :
      ‖factorR n U d * Spectrum.piece (highBand W) c n 1 0 W A q d‖ ≤
        2*((T:ℝ)+U)*(A*(1/2)^q) := by
    have ha := (wt_bounds (8*n+1) U d)
    rw [_root_.norm_mul,factorR,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1,mul_assoc]
    apply mul_le_mul ha.2 _ (norm_nonneg _) (by positivity)
    apply (Spectrum.high_piece hw (mem_rough.mp hd).1 _ _ _ _ _ _).trans
    have hb : (blocked n d).card ≤ T+U :=
      (card_filter_le ..).trans ((card_range d).le.trans (mem_rough.mp hd).2.1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  refine (norm_sum_le ..).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul,loss]
  exact (mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ T+(U:ℝ) by exact_mod_cast hc)
    (by positivity)).trans_eq (by ring)

theorem necessary (hc : c=1 ∨ c=2) (hf : ¬GoalAt n)
    (hn : 2*(2*H)^4≤n) (ht : T^2 ≤ 8*n+1) (ht' : 8*n+1<(T+1)^2)
    (hu : 0<U) (hv : U≤T) (hV : ∀ r ≤ 8*n+1, (Nat.divisors r).card ≤ V)
    (hw : 0<W) (ha : A+q*W ≤ H) :
    (low c n T U W A q).re + A*forecast c n T U ≤ 8+A*(cost H V T U+loss T U q) := by
  have he := observed hc hf hn ht hu hv hV hw ha
  rw [spectrum_eq (by omega : (2*H)^4≤n) ht' hu hw ha,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,mul_zero,sub_zero] at he
  have hh := (Complex.abs_re_le_norm _).trans (high_le hw c n T U A q)
  rw [← split_modes,Complex.sub_re] at hh
  linarith only [he,(abs_le.mp hh).1]

end
end A262954.Taper
