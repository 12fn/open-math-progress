import TripD
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation
variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma limit_four {L d : ℕ} (hl : 3 ≤ L)
    (h : ∀ j : ℕ, L ≤ j → j ≤ L+3*d → x (K^2) j ≤ first j) :
    third L d ≤ 3 ∧ ((∃ z : ℤ, (d:ℝ)*(1/K^2) = z) → third L d = 0) := by
  have he (j : ℕ) (hj : L ≤ j) (hu : j ≤ L+3*d) :
      0 ≤ first j - x (K^2) j ∧ first j - x (K^2) j < 1 :=
    ⟨sub_nonneg.mpr (h _ hj hu),by linarith only [(first_bounds hk hm (by omega : 3 ≤ j)).2]⟩
  constructor
  · have hh : (third L d:ℝ) < 4 := by
      have hx : x (K^2) (L+3*d)-3*x (K^2) (L+2*d)+3*x (K^2) (L+d)-x (K^2) L = 0 := by
        unfold x; push_cast; ring
      unfold third
      push_cast
      linarith only [he L le_rfl (by omega),he (L+d) (by omega) (by omega),
        he (L+2*d) (by omega) (by omega),he (L+3*d) (by omega) le_rfl,hx]
    have hh' : third L d < 4 := by exact_mod_cast hh
    omega
  · rintro ⟨z,hz⟩
    have test (k : ℕ) (h₁ : L+k*d ≤ L+3*d) :
        (first (L+k*d):ℤ) = offset L (2*L*z) (d*z) k + 0 := by
      apply ceil_correct (ε := 0) (by rw [sub_zero]; exact h _ (by omega) h₁)
        (first_bounds hk hm (by omega)).2
      rw [rem_eq]
      push_cast
      rw [mul_assoc (2*(L:ℝ)) d,pow_two (d:ℝ),mul_assoc (d:ℝ) d,hz]
      simp only [sub_self,mul_zero,add_zero]
      constructor <;> linarith only [he L le_rfl (by omega)]
    rw [trip (test 1 (by omega)) (test 2 (by omega)) (test 3 (by omega))]
    norm_num

theorem progression_criterion : H3 ↔ Regular (K^2) := by
  rw [h3_first hk hm]
  refine ⟨fun h L d hl _ => limit_four hk hm hl (fun j hj _ => h _ (hl.trans hj)),?_⟩
  intro h L hl
  by_contra! hc
  by_cases ha : Irrational (1/K^2)
  · obtain ⟨d,hd,h'⟩ := jump hk hm hl hc ha 0
    have := (h L d hl hd).1
    omega
  · obtain ⟨d,hd,hv,h'⟩ := echo hk hm hl hc ha 0
    have := (h L d hl hd).2 hv
    omega

theorem irrational_criterion (ha : Irrational (K^2)) :
    H3 ↔ ∀ L d : ℕ, 3 ≤ L → 1 ≤ d → third L d ≤ 3 := by
  rw [progression_criterion hk hm]
  refine ⟨fun h L d hl hd => (h L d hl hd).1,fun h L d hl hd => ⟨h L d hl hd,?_⟩⟩
  rintro ⟨z,hz⟩
  have hi : Irrational (1/K^2) := by simpa using ha.inv
  exact ((hi.natCast_mul (by omega : d ≠ 0)).ne_int z hz).elim

end
end HeightSwitch.Four
