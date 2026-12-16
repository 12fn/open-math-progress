import Hundred
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

def box (P W h : ℕ) := G W ((h:ℝ)/P)/(W:ℂ)

theorem high_interval (hP : 0<P) (hw : 0<W) :
    highBand W P = Ico ((2*P-1)/W+1) (P-(2*P-1)/W) := by
  ext x
  rw [highBand,band_union hP hw,mem_sdiff,nonzero,mem_erase,mem_range,
    firstBand,lastBand,mem_union,mem_Ico,mem_Ico,mem_Ico]
  generalize (2*P-1)/W = l
  omega

theorem box_small (hP : 0<P) (hw : 0<W) (hh : h ∈ highBand W P) :
    ‖box P W h‖ ≤ 1/2 :=
  LowFreq.high_le hw hP (le_of_not_gt (fun he =>
    (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨(mem_sdiff.mp hh).1,he⟩)))

theorem cut_geo (hP : 0<P) (hh : h ∈ nonzero P) (W : ℕ) :
    G W ((h:ℝ)/P) = G (W%P) ((h:ℝ)/P) := by
  have ht : ¬ h ≡ 0 [MOD P] := by
    obtain ⟨ha,hb⟩ := mem_erase.mp hh
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hb)] using ha
  have he : e ((h:ℝ)/P) ≠ 1 := by
    simpa using mt (Wave.e_mod (u:=h) (v:=0) hP).mp ht
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  unfold G
  simp_rw [Wave.e_pow]
  rw [geom_sum_mul,geom_sum_mul,← Wave.e_pow,← Wave.e_pow,← mul_div_assoc,
    ← mul_div_assoc,← Nat.cast_mul,← Nat.cast_mul]
  exact congrArg (fun z => z - 1) (Local.psi_eq hP ((Nat.mod_modEq W P).symm.mul_right h))

theorem box_mass (hP : 0<P) (hw : 0<W) :
    ∑ h ∈ highBand W P, ‖box P W h‖^2 ≤ P/(W:ℝ) := by
  have hm : ∑ h ∈ range P, ‖G (W%P) ((h:ℝ)/P)‖^2 ≤ (W%P:ℕ)*(P:ℝ) := by
    have h := Wave.bessel hP (range (W%P)) id 0 (K:=1) (by
      intro i hi
      rw [card_le_one_iff]
      intro a b ha hb
      obtain ⟨ha,h₁⟩ := mem_filter.mp ha
      obtain ⟨hb,h₂⟩ := mem_filter.mp hb
      exact (h₁.symm.trans h₂).eq_of_lt_of_lt ((mem_range.mp ha).trans (Nat.mod_lt W hP))
        ((mem_range.mp hb).trans (Nat.mod_lt W hP)))
    simpa [Wave.wave,G,mul_comm] using h
  have he : highBand W P ⊆ nonzero P := sdiff_subset
  unfold box
  simp_rw [norm_div,Complex.norm_natCast,div_pow]
  rw [← sum_div,sum_congr rfl (fun h hh => by rw [cut_geo hP (he hh)]),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h := (sum_le_sum_of_subset_of_nonneg (he.trans (erase_subset ..))
    (f:=fun h : ℕ => ‖G (W%P) ((h:ℝ)/P)‖^2) (by intros;positivity)).trans hm
  exact (mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mod_le W P)) (by positivity))) (by positivity : (0:ℝ)≤W)).trans_eq (by ring)

end
end A262954.Window
