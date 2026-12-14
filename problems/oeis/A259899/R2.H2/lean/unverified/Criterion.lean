import Sample
namespace HeightSwitch.Discrete
open Real Bounds Endpoints OMA.S_oeis_a259899

/-- Extrapolate a rational comparison at two enlarged heights. -/
def Test (h t n u v : ℕ) : Prop :=
  ((t:ℚ)^2+1)*J (stretch t h) u ≤ (t:ℚ)^2*(n+1) + (v+1) + 3

def Arithmetic : Prop :=
  ∀ h t n u v : ℕ, 100 < h → 1 ≤ t →
    Cross h n → Cross (stretch t h) u → Cross (stretch (t^2) h) v →
      Test h t n u v

variable {K : ℝ} {h n t u v : ℕ}

lemma test_real : Test h t n u v ↔ ((t:ℝ)^2+1)*(J (stretch t h) u : ℝ) ≤
    (t:ℝ)^2*(n+1) + (v+1) + 3 := by
  unfold Test
  rw [← Rat.cast_le (K := ℝ)]
  push_cast; rfl

lemma upper_iff (hk : 0 < K) (h n : ℕ) :
    x (K^2) h ≤ (n:ℝ)+1 ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n+1 := by
  rw [x,X,div_le_iff₀ (sq_pos_of_pos hk),boundary_le (sq_pos_of_pos hk),Nat.cast_succ]
  constructor <;> intro <;> linarith

lemma test_of_law (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : Law) (hh : 100 < h) (ht : 1 ≤ t)
    (hc : Cross h n) (hu : Cross (stretch t h) u) (hv : Cross (stretch (t^2) h) v) :
    Test h t n u v := by
  have ht' := (win_iff ((law_iff_switches hk hm).mp hl)
    (n+1) h (by omega) (by have := hc.1; omega)).mp
    ((sign_exact (n+1) h (by omega) (by have := hc.1; omega)).mp hc.2.2)
  have hx := (upper_iff hk h n).mpr ht'
  have he := (abs_le.mp (samples hk hm hh ht hu hv)).2
  rw [test_real]
  linarith only [he,mul_le_mul_of_nonneg_left hx (sq_nonneg (t:ℝ))]

lemma extrapolate (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : Arithmetic) (hh : 100 < h) (hc : Cross h n) :
    x (K^2) h ≤ (n:ℝ)+1 := by
  by_contra! hbad
  let d := x (K^2) h - ((n:ℝ)+1)
  have hd : 0 < d := sub_pos.mpr hbad
  obtain ⟨t,ht⟩ := exists_nat_gt (6/d)
  have ht' : 0 < (t:ℝ) := lt_trans (by positivity) ht
  have ht₁ : 1 ≤ t := by exact_mod_cast (show 0 < t by exact_mod_cast ht')
  obtain ⟨u,hu⟩ := cross_exists hk hm (hh.trans_le (stretch_ge ht₁ h))
  obtain ⟨v,hv⟩ := cross_exists hk hm
    (hh.trans_le (stretch_ge (one_le_pow₀ (n := 2) ht₁) h))
  have he := (abs_le.mp (samples hk hm hh ht₁ hu hv)).1
  have hf := test_real.mp (H h t n u v hh ht₁ hc hu hv)
  have hq : 6 < (t:ℝ)^2*d := by
    have ht₂ : (1:ℝ) ≤ t := by exact_mod_cast ht₁
    exact ((div_lt_iff₀ hd).mp ht).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) hd.le)
  unfold d at hq
  linarith only [he,hf,hq]

theorem h2_iff_arithmetic : OMA.R_oeis_a259899_R2.H2 ↔ Arithmetic := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  rw [← law_iff_h2]
  constructor
  · exact fun H _ _ _ _ _ hh ht hc hu hv => test_of_law hk hm H hh ht hc hu hv
  · intro H
    apply (law_iff_late hk hm).mpr
    intro h hh
    obtain ⟨n,hc⟩ := cross_exists hk hm hh
    have hle := (upper_iff hk h n).mp (extrapolate hk hm H hh hc)
    have he := cross_region hk hm hh hc
    have hb := (before_boundary hk hm hh).2
    have hprev : previous (K^2) h = n := by unfold SwitchRow at he; omega
    unfold lateTest
    rw [hprev]
    exact hc.2.1
end HeightSwitch.Discrete
#print axioms HeightSwitch.Discrete.h2_iff_arithmetic
