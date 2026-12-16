import J23
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

variable {u v z : ℂ}

theorem norm_sub_sq (u v : ℂ) :
    ‖u-v‖^2 = ‖u‖^2 + ‖v‖^2 - 2*(u*conj v).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem norm_one_sub (hu : ‖u‖ = 1) : ‖u-1‖^2 = 2-2*u.re := by
  rw [norm_sub_sq,hu]
  simp
  ring

theorem gap (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    2*u.re+2*v.re-3 ≤ (u*conj v).re := by
  have h := dist_triangle u (1:ℂ) v
  simp only [dist_eq_norm] at h
  rw [norm_sub_rev 1 v] at h
  have ht := pow_le_pow_left₀ (norm_nonneg _) h 2
  have he := sq_nonneg (‖u-1‖-‖v-1‖)
  have hs : ‖u-v‖^2 ≤ 2*‖u-1‖^2 + 2*‖v-1‖^2 := by linarith only [he,ht]
  rw [norm_sub_sq,hu,hv,norm_one_sub hu,norm_one_sub hv] at hs
  linarith

theorem mean_sq (u v : ℂ) :
    4*‖(u+v)/2‖^2 + ‖u-v‖^2 = 2*‖u‖^2+2*‖v‖^2 := by
  rw [norm_div,Complex.norm_ofNat]
  simp only [div_pow,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im]
  ring

theorem mean_bound (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖(u+v)/2‖ ≤ 1 := by
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  linarith only [hu,hv,norm_add_le u v]

end
end A239428.Cyclic
