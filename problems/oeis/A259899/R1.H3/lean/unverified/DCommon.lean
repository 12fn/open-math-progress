import DScreen
open Real OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds Chords

def C : ℝ := (10^185)^2
lemma big : 10^7 < C := by norm_num [C]
lemma cpos : 0 < C := by norm_num [C]
lemma frac_pos (n : ℕ) : 0 < C/width n := div_pos cpos (width_pos n)

def Common (s c : ℝ) := 0.08 ≤ c ∧ c ≤ 0.105 ∧ ∀ n : ℕ, 1 ≤ n →
  width n * downR s n - C/width n ≤ c ∧ c ≤ width n * up s n + C/width n

lemma small_frac {n : ℕ} (hn : n < 10^6) : 1 ≤ C/width n := by
  rw [le_div_iff₀ (width_pos n)]
  have h : (n:ℝ) < 10^6 := by exact_mod_cast hn
  unfold width
  linarith only [h,big]

lemma down_eq {s : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    downR s n = residual s n (modalHeight n-1) := by
  unfold downR Gaps.R Gaps.A residual
  rw [Nat.cast_sub (mode_spec n hn).1]
  push_cast
  ring

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma spread {i j a b : ℕ} (h₁ : State (K^2) i a) (h₂ : State (K^2) j b) :
    adjustment (K^2) j b - adjustment (K^2) i a ≤ C/width i+C/width j := by
  refine (le_abs_self _).trans ?_
  rcases le_total i j with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (frac_pos j).le)
    rw [abs_sub_comm,le_div_iff₀ (width_pos _),mul_comm]
    exact compare hk hm h₁ h₂ h
  · refine le_trans ?_ (le_add_of_nonneg_left (frac_pos i).le)
    rw [le_div_iff₀ (width_pos _),mul_comm]
    exact compare hk hm h₂ h₁ h

lemma overlap {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    width i * downR (K^2) i - C/width i ≤ width j * up (K^2) j + C/width j := by
  have hl := down_scaled hk hm hi
  have hu := up_scaled hk hm hj
  have hp := frac_pos i
  have hq := frac_pos j
  by_contra! he
  have hi' : 10^6 ≤ i := by by_contra! hh; linarith only [he,hl,hu,small_frac hh,hq]
  have hj' : 10^6 ≤ j := by by_contra! hh; linarith only [he,hl,hu,small_frac hh,hp]
  rw [down_eq hi] at hl he
  unfold up at hu he
  have h₁ := state_of_small hk hm hi'
    (pos_of_mul_pos_right (by linarith only [he,hu,hp,hq] :
        0 < width i * residual (K^2) i (modalHeight i-1)) (width_pos _).le)
    (by unfold scaled; linarith only [hl])
  have h₂ := state_of_small hk hm hj'
    (pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ)<0.08) hu) (width_pos _).le)
    (by unfold scaled; linarith only [he,hl,hp,hq])
  have ha : observed (K^2) i (modalHeight i-1) < 0 := by
    rw [observed_sign,Nat.sub_add_cancel (mode_spec i hi).1]
    exact mode_strict i _ hi h₁.lo (by have := h₁.lo; omega)
  have hb : 0 ≤ observed (K^2) j (modalHeight j) := by
    rw [← not_lt,observed_sign,not_lt]
    exact (mode_spec j hj).2.2 _ (by omega) h₂.hi
  have hs := (slope_scale_bound h₁.sharp.smin h₁.sharp.smax).1
  have hf := spread hk hm h₁ h₂
  unfold adjustment scaled at hf
  have hv : 0 < width i * residual (K^2) i (modalHeight i-1) -
      width j * residual (K^2) j (modalHeight j) := by linarith only [he,hp,hq]
  linarith only [ha,hb,he,hf,hp,hq,mul_le_mul_of_nonneg_right hs hv.le]

theorem common : ∃ c : ℝ, Common (K^2) c := by
  let f := fun n => width n * downR (K^2) n - C/width n
  let S := insert (0.08:ℝ) (f '' Set.Ici 1)
  have hs : 0.08 ∈ S := Set.mem_insert _ _
  have hb : (0.105:ℝ) ∈ upperBounds S := by
    rintro _ (rfl | ⟨n,hn,rfl⟩)
    · norm_num
    · unfold f
      linarith only [down_scaled hk hm hn,frac_pos n]
  refine ⟨sSup S,le_csSup ⟨_,hb⟩ hs,csSup_le ⟨_,hs⟩ hb,?_⟩
  intro n hn
  refine ⟨le_csSup ⟨_,hb⟩ (show f n ∈ S from Set.mem_insert_of_mem _ ⟨n,hn,rfl⟩),?_⟩
  apply csSup_le ⟨_,hs⟩
  rintro _ (rfl | ⟨m,hm',rfl⟩)
  · linarith only [up_scaled hk hm hn,frac_pos n]
  · exact overlap hk hm hm' hn

end
end HeightSwitch.Uniform
