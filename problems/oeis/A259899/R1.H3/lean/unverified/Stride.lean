import Area
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform

lemma ordered {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L d : ℕ} (hl : 3 ≤ L) (h : 4 ≤ third L d) :
    r (K^2) (L+3*d)+1 < r (K^2) L ∧
    3*(r (K^2) (L+d)+1)+(r (K^2) (L+3*d)+1) ≤ r (K^2) L+3*r (K^2) (L+2*d) := by
  have hr : r (K^2) (L+2*d) < r (K^2) (L+d)+1 := by
    by_contra! he
    have ht := (forward_order hk hm (by omega) (by omega) he).2
    omega
  have h' : (4:ℝ) ≤ third L d := by exact_mod_cast h
  rw [identity (K^2)] at h'
  constructor <;> linarith only [hr,h']

theorem moderate (L d : ℕ) (hl : 3 ≤ L) (hd : 32*d ≤ L^2) :
    third L d ≤ 3 := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  by_contra! hh
  obtain ⟨he,ht⟩ := ordered hk hm hl (by omega : 4 ≤ third L d)
  obtain ⟨h₁,h₂⟩ := forward_order hk hm hl (by omega) he.le
  obtain ⟨hL,hD⟩ := size h₁ h₂
  have hu : (L:ℝ)^2 * r (K^2) (L+2*d) < 0.105 := by
    rcases le_total 0 (r (K^2) (L+2*d)) with h|h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr; omega) h)
        (left_small hk hm (by omega : 3 ≤ L+2*d))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans_lt (by norm_num)
  have ha := small_area hL (Nat.cast_nonneg (α := ℝ) d) (by exact_mod_cast hd)
    (left_small hk hm hl) hu (right_positive hk hm (by omega : 3 ≤ L+d))
    (right_positive hk hm (by omega : 3 ≤ L+3*d)) ht
  obtain ⟨z,hz⟩ := integer_area (K^2) L d
  rw [← hz] at ha
  have hb : |z| < 1 := by exact_mod_cast ha
  rw [abs_lt] at hb
  have hf : z = 0 := by omega
  rw [hf,Int.cast_zero] at hz
  obtain ⟨c,hc⟩ := common hk hm
  have hx := (transport hk hm hl (by omega : L ≤ L+d) hc).2
  have hy := (transport hk hm hl (by omega : L ≤ L+2*d) hc).1
  have h₃ := (transport hk hm hl (by omega : L ≤ L+3*d) hc).2
  push_cast at hx hy h₃
  exact curved hL hD hc.1 hx hy h₃ hz.symm

theorem far_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (ha : Irrational (K^2)) :
    H3 ↔ ∀ L d : ℕ, 10^2048 ≤ L → L^2 < 32*d → third L d ≤ 3 := by
  rw [irrational_criterion hk hm ha]
  refine ⟨fun h L d hl hd => h L d (by omega) (by omega),?_⟩
  intro h L d hl hd
  rcases le_or_gt (32*d) (L^2) with hh|hh
  · exact moderate L d hl hh
  by_contra! ht
  have he := (ordered hk hm hl (by omega : 4 ≤ third L d)).1
  have hu := (forward_order hk hm hl (by omega) he.le).1
  exact ht.not_ge (h L d hu hh)

end
end HeightSwitch.Four
