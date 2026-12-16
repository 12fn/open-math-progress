import DTight
open Real OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Uniform
noncomputable section
open Chords Threshold

def Safe (s c : ℝ) : Prop := ∀ n h : ℕ, 10^4096 < n → 1 ≤ h → h < n →
  0 < residual s n h → bot c n < residual s n h ∧ (residual s n h ≤ top c n → 0 ≤ signTest n h)

lemma after_mode {h n : ℕ} (hn : 1 ≤ n) (hh : modalHeight n ≤ h) (hu : h < n) :
    0 ≤ signTest n h := by
  obtain ⟨hl,_,hx⟩ := mode_spec n hn
  rw [← not_lt,sign_exact n h (hl.trans hh) hu,not_lt]
  have h₁ := hx (modalHeight n+1) (by omega) (by omega)
  rcases eq_or_lt_of_le hh with rfl|h'
  · exact h₁
  exact unimodal n _ _ hl h' hu h₁

lemma criterion {K c : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Common (K^2) c) : H3 ↔ Safe (K^2) c := by
  rw [Envelope.exact_prediction hk hm]
  constructor
  · intro h n j hn hj hu hr
    have hn' : 1 ≤ n := by omega
    have hp := (low_test hk hm hn').mp (h n hn')
    rw [low_cast] at hp
    unfold residual at hr
    have hh : modalHeight n ≤ j := by
      by_contra! hh
      have hv : (j:ℝ)+2 ≤ (modalHeight n:ℝ)+1 := by
        have : (j:ℝ) < modalHeight n := by exact_mod_cast hh
        exact_mod_cast (by omega : j+2 ≤ modalHeight n+1)
      linarith only [pow_le_pow_left₀ (by positivity) hv 2,hr,hp]
    refine ⟨(full_band hk hm hc hn').2.trans_le ?_,fun _ => after_mode hn' hh hu⟩
    unfold up residual
    gcongr
  · intro h n hn
    rw [low_test hk hm hn]
    by_contra! he
    have hb : Gaps.Bad (K^2) n := ⟨hn,fun hg => he.not_ge
      ((low_test hk hm hn).mp ((Local.pass_iff hn _).mp hg))⟩
    have hu : 10^4096 < n := by
      by_contra! h'
      rw [show (10:ℕ)^4096 = RowGap.T by unfold RowGap.T; rw [← pow_mul]] at h'
      exact hb.2 ((Local.pass_iff hn _).mpr (Wide.Lattice.certified_4096 hk hm n hn h').2)
    have ha : 1 ≤ modalHeight n-1 := by
      have hv := (Dual.close_of_bad hk hm hb).1
      have hs : (100:ℝ) ≤ Dual.H := by linarith only [Dual.largeD,Dual.largeH]
      by_contra! hf
      have hy : (↑(modalHeight n+1:ℕ):ℝ) ≤ 2 := by exact_mod_cast (by omega : modalHeight n+1 ≤ 2)
      linarith
    have ht : modalHeight n-1 < n := by have := (mode_spec n hn).2.1; omega
    have hl : 0 < downR (K^2) n := by rw [downR,← low_eq]; linarith only [he]
    have hx := (full_band hk hm hc hn).1
    rw [down_eq hn] at hl hx
    have hz := (h n _ hu ha ht hl).2 hx
    rw [← not_lt,sign_exact _ _ ha ht,Nat.sub_add_cancel (mode_spec n hn).1] at hz
    exact hz (mode_strict n _ hn ha (by omega))

theorem sandwich :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧
      (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+bot c n)-1⌋ ≤ (m:ℤ) ∧ (m:ℤ) ≤ ⌊√(K^2*n+q+top c n)-1⌋ ∧
        Local.Left n m ∧ Local.Right n m) ∧ (H3 ↔ Safe (K^2) c) := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  obtain ⟨c,hl,hu,hc⟩ := tight hk hm
  refine ⟨K,shiftQ (K^2),c,hk,hm,by linarith only [(shift_range hk hm).1],hl,hu,?_,criterion hk hm hc⟩
  intro n hn
  obtain ⟨m,h₁,h₂,he,h₃,h₄⟩ := (Local.pass_iff hn (modalHeight n)).mpr rfl
  obtain ⟨ha,hb⟩ := floors hk hm hc hn
  rw [← he] at ha hb
  exact ⟨m,h₁,h₂,ha,hb,h₃,h₄⟩

end
end HeightSwitch.Uniform
