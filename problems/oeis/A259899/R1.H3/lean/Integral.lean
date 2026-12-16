import Both
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation

def Aligned (d : ℕ) : Prop := ∃ z : ℤ, ∀ J : ℕ, 3 ≤ J →
  |(d:ℤ)*first J-z*J^2| ≤ 3*(d:ℤ)

def Avoid : Prop := ∀ L d : ℕ, 10^2048 ≤ L → L^2 < 32*d →
  third L d ≠ 4 ∧ (third L d = 1 → ¬ Aligned d)

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma width_bound {J : ℕ} (h : 3 ≤ J) :
    |(first J:ℝ) - 1/K^2 * (J:ℝ)^2| ≤ 3 := by
  obtain ⟨ha,hb⟩ := first_bounds hk hm h
  have hs := sq_pos_of_pos hk
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  have h₁ : (J:ℝ)^2-shiftQ (K^2) ≤ (first J+1:ℝ)*K^2 := by
    rw [← div_le_iff₀ hs]
    unfold x at ha
    linarith
  have h₂ : ((first J:ℝ)-1)*K^2 < (J:ℝ)^2-shiftQ (K^2) := by
    rw [← lt_div_iff₀ hs]
    unfold x at hb
    linarith
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [h₁,h₂,hq,hq',(scale_bounds hk hm).1]

lemma aligned_iff {d : ℕ} :
    Aligned d ↔ ∃ z : ℤ, (d:ℝ)*(1/K^2) = z := by
  have hw (J : ℕ) (h : 3 ≤ J) :
      |d*(first J:ℝ)-d*(1/K^2)*(J:ℝ)^2| ≤ 3*(d:ℝ) := by
    rw [mul_assoc (d:ℝ),← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),
      mul_comm 3]
    exact mul_le_mul_of_nonneg_left (width_bound hk hm h) (Nat.cast_nonneg _)
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    by_contra h
    let e := |(d:ℝ)*(1/K^2)-z|
    have hp : 0 < e := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨M,hM⟩ := exists_nat_gt (6*(d:ℝ)/e)
    let J := M+3
    have hj : 3 ≤ J := by unfold J; omega
    have h₁ : |d*(first J:ℝ)-z*(J:ℝ)^2| ≤ 3*(d:ℝ) := by exact_mod_cast hz J hj
    have ht : e*(J:ℝ)^2 ≤ 6*(d:ℝ) := by
      unfold e
      rw [← abs_of_nonneg (sq_nonneg (J:ℝ)),← abs_mul,sub_mul]
      refine (abs_sub_le _ (d*(first J:ℝ)) _).trans ?_
      rw [abs_sub_comm _ (d*(first J:ℝ))]
      linarith only [h₁,hw J hj]
    rw [div_lt_iff₀ hp] at hM
    have hm' : (M:ℝ) ≤ (J:ℝ)^2 := by unfold J; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) M]
    linarith only [ht,hM,mul_le_mul_of_nonneg_left hm' hp.le]
  · rintro ⟨z,hz⟩
    refine ⟨z,fun J h => ?_⟩
    have hx := hw J h
    rw [hz] at hx
    exact_mod_cast hx

omit hk hm in
theorem integer_obstruction : H3 ↔ Avoid := by
  obtain ⟨X,hx,hM,_⟩ := scale_exists
  constructor
  · intro h L d hl hd
    have hh := (progression_criterion hx hM).mp h L d (by omega) (by omega)
    exact ⟨by omega,fun he ha => by have := hh.2 ((aligned_iff hx hM).mp ha); omega⟩
  · intro h
    rw [h3_first hx hM]
    intro L hl
    by_contra! he
    have hu : 10^2048 ≤ L := by
      by_contra! hL
      have h₁ : 10^2048 ≤ (18:ℕ)*10^2047 := by
        rw [show (10:ℕ)^2048=10^2047*10 by rw [← pow_succ],mul_comm 18]
        exact Nat.mul_le_mul_left _ (by decide)
      obtain ⟨ht,hw⟩ := first_spec hl
      have hh := Wide.Lattice.known_prefix hx hM (show 1 ≤ L-2 by omega)
        (show L-2+2 < Wide.Lattice.limit by have := Wide.power_limit; omega) ht hw
      rw [as_ceil _ hl,Nat.ceil_le] at hh
      exact he.not_ge hh
    by_cases ha : Irrational (1/X^2)
    · obtain ⟨d,hd,hd'⟩ := jump hx hM hl he ha (L^2)
      exact (h L d hu (by omega)).1 hd'
    · obtain ⟨d,hd,ha',hd'⟩ := echo hx hM hl he ha (L^2)
      exact (h L d hu (by omega)).2 hd' ((aligned_iff hx hM).mpr ha')

end
end HeightSwitch.Four
