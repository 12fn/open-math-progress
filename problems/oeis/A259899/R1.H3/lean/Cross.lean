import ThirdD
open OMA.S_oeis_a259899
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform

def r (s : ℝ) (J : ℕ) := x s J - first J

lemma first_pos {J : ℕ} (h : 3 ≤ J) : 2 ≤ first J := by
  have := (first_spec h).1
  omega

lemma win_mode {J : ℕ} (h : 3 ≤ J) :
    J ≤ modalHeight (first J)+1 ∧ modalHeight (first J-1)+2 ≤ J := by
  obtain ⟨hl,hw⟩ := first_spec h
  constructor
  · have ha : 1 ≤ first J := by omega
    by_contra! he
    exact (after_mode ha (by omega : modalHeight (first J) ≤ J-2) hl).not_gt
      ((sign_exact _ _ (by omega) hl).mpr hw)
  · let n := first J-1
    have ht : 1 ≤ n := by unfold n; omega
    have hx : ¬ win J n := by rw [← first_le h]; unfold n; omega
    obtain ⟨ha,hb,hM⟩ := mode_spec n ht
    change modalHeight n+2 ≤ J
    by_contra! he
    have hh : 1 ≤ J-2 := by omega
    have hi : J-2 < n := by omega
    have h₁ : dyckHeightCount n (J-2+1) ≤ dyckHeightCount n (J-2) :=
      le_of_not_gt (fun hg => hx ⟨hi,hg⟩)
    have h₂ := mode_strict n (modalHeight n-1) ht (by omega) (by omega)
    by_cases h₃ : J-2 = modalHeight n-1
    · rw [h₃,Nat.sub_add_cancel ha] at h₁
      exact h₂.not_ge h₁
    · have h₄ := unimodal n (J-2) (modalHeight n-1) hh (by omega) (by omega) h₁
      rw [Nat.sub_add_cancel ha] at h₄
      exact h₂.not_ge h₄

lemma ends {s : ℝ} (hs : 0 < s) {J : ℕ} (h : 3 ≤ J) :
    s*r s J ≤ downR s (first J) ∧ up s (first J-1) ≤ s*(r s J+1) := by
  obtain ⟨hl,hu⟩ := win_mode h
  have h₁ : (J:ℝ) ≤ modalHeight (first J)+1 := by exact_mod_cast hl
  have h₂ : (modalHeight (first J-1):ℝ)+2 ≤ J := by exact_mod_cast hu
  have hf := first_pos h
  have he : s*r s J = (J:ℝ)^2 - s*first J - shiftQ s := by
    unfold r x; field_simp; ring
  constructor
  · unfold downR Gaps.R Gaps.A
    rw [he]
    push_cast
    gcongr
  · unfold up residual
    rw [Nat.cast_sub (by omega : 1 ≤ first J),Nat.cast_one,mul_add s,he]
    linarith only [pow_le_pow_left₀ (by positivity) h₂ 2]

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma forward_order {L J : ℕ} (hl : 3 ≤ L) (hj : 3 ≤ J) (he : r (K^2) J+1 ≤ r (K^2) L) :
    10^2048 ≤ L ∧ L+Dual.D < J := by
  have hp := sq_pos_of_pos hk
  have ha : 1 ≤ first L := by have := first_pos hl; omega
  have hb : 1 ≤ first J-1 := by have := first_pos hj; omega
  have hc := (ends hp hj).2.trans ((mul_le_mul_of_nonneg_left he hp.le).trans (ends hp hl).1)
  have h₁ := distant hk hm ha hb hc
  obtain ⟨h₂,_⟩ := win_mode hl
  obtain ⟨_,h₃⟩ := win_mode hj
  refine ⟨?_,by omega⟩
  have hh : 0 < r (K^2) J+1 := pos_of_mul_pos_right
    (lt_of_lt_of_le (violated hk hm ha hb hc).2 (ends hp hj).2) hp.le
  have hy := hh.trans_le he
  unfold r at hy
  rw [sub_pos] at hy
  by_contra! hu
  obtain ⟨hn,hw⟩ := first_spec hl
  have ht := Wide.Lattice.known_prefix hk hm (show 1 ≤ L-2 by omega)
    (show L-2+2 < Wide.Lattice.limit by
      have h' : 10^2048 ≤ (18:ℕ)*10^2047 := by
        rw [show (10:ℕ)^2048=10^2047*10 by rw [← pow_succ],mul_comm 18]
        exact Nat.mul_le_mul_left _ (by decide)
      have := Wide.power_limit; omega) hn hw
  rw [as_ceil _ hl,Nat.ceil_le] at ht
  exact hy.not_ge ht

end
end HeightSwitch.Four
