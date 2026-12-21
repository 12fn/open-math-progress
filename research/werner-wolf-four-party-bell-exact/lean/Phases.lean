import Triple
import Support

namespace Bell
noncomputable section
open Complex

abbrev Four := ℂ → ℂ → ℂ → ℂ → ℂ

-- This takes the polynomial multiplied by 8.
def Optimum (P : Four) (s : ℝ) : Prop :=
  (∀ u v w t : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → ‖t‖ = 1 → ‖P u v w t‖ / 8 ≤ s) ∧
  ∃ u v w t : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ‖t‖ = 1 ∧ ‖P u v w t‖ / 8 = s

structure Coeff where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

def Coeff.diag (A : Coeff) (z : ℂ) := tri A.a A.b A.c A.d z z z

def form (A B : Coeff) : Four := fun u v w t =>
  tri (A.a+t*B.a) (A.b+t*B.b) (A.c+t*B.c) (A.d+t*B.d) u v w

lemma form_diag (A B : Coeff) (z t : ℂ) :
    form A B z z z t = A.diag z + t*B.diag z := by
  unfold form Coeff.diag tri
  ring

def HasNorm (A : Coeff) (a : ℝ → ℝ) :=
  ∀ z : ℂ, ‖z‖ = 1 → ‖A.diag z‖^2 = 8*a z.re

lemma norm_diag {A : Coeff} {a : ℝ → ℝ} (h : HasNorm A a) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖A.diag z‖ = Real.sqrt (8*a z.re) ∧ 0 ≤ a z.re := by
  have e := h z hz
  constructor
  · rw [← e, Real.sqrt_sq (norm_nonneg _)]
  · linarith [sq_nonneg ‖A.diag z‖]

private lemma align (a b : ℂ) : ∃ t : ℂ, ‖t‖ = 1 ∧ ‖a + t*b‖ = ‖a‖+‖b‖ := by
  by_cases ha : a = 0
  · exact ⟨1,by simp,by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨1,by simp,by simp [hb]⟩
  have hp := norm_pos_iff.mpr ha
  have hq := norm_pos_iff.mpr hb
  let u : ℂ := a / ↑‖a‖
  have hu : ‖u‖ = 1 := by
    unfold u; rw [norm_div, norm_real, Real.norm_eq_abs,abs_norm,div_self hp.ne']
  refine ⟨u*(↑‖b‖/b), ?_, ?_⟩
  · rw [norm_mul,hu,norm_div,norm_real,Real.norm_eq_abs,abs_norm,div_self hq.ne',one_mul]
  · have eu : u*↑‖a‖ = a := div_mul_cancel₀ _ (ofReal_ne_zero.mpr hp.ne')
    rw [mul_assoc,div_mul_cancel₀ _ hb,show a+u*↑‖b‖ = u*↑(‖a‖+‖b‖) by
      rw [ofReal_add,mul_add,eu],norm_mul,hu,norm_real,Real.norm_eq_abs,
      abs_of_pos (add_pos hp hq),one_mul]

private lemma liftPhase {r : ℝ} (l : -1 ≤ r) (h : r ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = r := by
  let z := Complex.mk r (Real.sqrt (1-r^2))
  refine ⟨z, ?_, rfl⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, normSq_apply]
  change r*r+Real.sqrt (1-r^2)*Real.sqrt (1-r^2) = _
  rw [Real.mul_self_sqrt (by nlinarith)]
  ring

theorem optimize {A B : Coeff} {a b : ℝ → ℝ} {r : ℝ}
    (ha : HasNorm A a) (hb : HasNorm B b) (h : Peak a b r) :
    Optimum (form A B) (score a b r) := by
  constructor
  · intro u v w t hu hv hw ht
    obtain ⟨z,hz,le⟩ := diagonal (A.a+t*B.a) (A.b+t*B.b) (A.c+t*B.c) (A.d+t*B.d)
      u v w hu hv hw
    change ‖form A B u v w t‖ ≤ ‖form A B z z z t‖ at le
    rw [form_diag] at le
    have m := le.trans (norm_add_le _ _)
    obtain ⟨ae,an⟩ := norm_diag ha hz
    obtain ⟨be,bn⟩ := norm_diag hb hz
    rw [norm_mul,ht,one_mul,ae,be] at m
    have ⟨l,g⟩ := abs_le.mp ((abs_re_le_norm z).trans_eq hz)
    exact (div_le_div_of_nonneg_right m (by norm_num : (0:ℝ) ≤ 8)).trans (h.2.2 _ l g an bn)
  · obtain ⟨z,hz,er⟩ := liftPhase h.1 h.2.1
    obtain ⟨t,ht,et⟩ := align (A.diag z) (B.diag z)
    refine ⟨z,z,z,t,hz,hz,hz,ht,?_⟩
    rw [form_diag,et,(norm_diag ha hz).1,(norm_diag hb hz).1,er]
    rfl

end
end Bell
