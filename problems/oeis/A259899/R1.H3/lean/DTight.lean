import DFraction
open Real OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Uniform
noncomputable section
open Chords Threshold

def bot (c : ℝ) (n : ℕ) := max 0 ((c-2*C/width n)/width n)
def top (c : ℝ) (n : ℕ) := (c+C/width n)/width n

lemma top_bot {c : ℝ} (n : ℕ) : top c n - bot c n ≤ 3*C/(width n)^2 := by
  have h := width_pos n
  unfold top bot
  refine (sub_le_sub_left (le_max_right _ _) _).trans_eq ?_
  field_simp
  ring

lemma band {s c : ℝ} (hc : Common s c) {n : ℕ} (hn : 1 ≤ n) :
    downR s n ≤ top c n ∧ bot c n < up s n ∨ up s n ≤ 0 := by
  rcases le_or_gt (up s n) 0 with h|h
  · exact .inr h
  obtain ⟨hl,hu⟩ := hc.2.2 n hn
  unfold top bot
  rw [le_div_iff₀ (width_pos n),max_lt_iff,div_lt_iff₀ (width_pos n),mul_div_assoc]
  exact .inl ⟨by linarith, h,by linarith only [hu,frac_pos n]⟩

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma tight : ∃ c : ℝ, cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧ Common (K^2) c := by
  obtain ⟨c,hc⟩ := common hk hm
  obtain ⟨ha,hb,hd⟩ := hc
  obtain ⟨_,hl,hu,_⟩ := Envelope.slope_bounds
  refine ⟨min (cutoff 3) (max (cutoff (-2)) c),le_min hl.le (le_max_left _ _),
    min_le_left _ _,le_min (by linarith only [hl,edge_bounds.2.2.1])
      (ha.trans (le_max_right _ _)),(min_le_left _ _).trans hu.le,?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := hd n hn
  have hp := width_pos n
  refine ⟨le_min ?_ (h₁.trans (le_max_right _ _)),min_le_of_right_le (max_le ?_ h₂)⟩
  · have he := Envelope.upper_residual hk hm hn
    by_cases h : 0 ≤ downR (K^2) n
    · unfold downR width at *
      linarith only [he,h,show 0 < C/((n:ℝ)+5/2) from frac_pos n]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge h),frac_pos n,hl,
        edge_bounds.2.2.1]
  · have hh := Envelope.lower_residual hk hm hn
    have hf : (0.08:ℝ) < width n*up (K^2) n := up_scaled hk hm hn
    by_cases h : 1 ≤ width n*up (K^2) n
    · linarith only [hl,hu,h,frac_pos n]
    · have ht : up (K^2) n ≤ C/width n := by
        rw [le_div_iff₀ hp]
        linarith only [le_of_not_ge h,big]
      unfold width up at hf ht ⊢
      linarith only [ht,hh,show 0 < C/((n:ℝ)+5/2) from frac_pos n]

lemma full_band {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    downR (K^2) n ≤ top c n ∧ bot c n < up (K^2) n := by
  have hp := pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ)<0.08)
    (up_scaled hk hm hn)) (width_pos _).le
  exact (band hc hn).resolve_right hp.not_ge

def adjust (s e : ℝ) (n : ℕ) : ℤ := ⌊√(s*n+shiftQ s+e)-1⌋

theorem floors {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    adjust (K^2) (bot c n) n ≤ modalHeight n ∧
    (modalHeight n:ℤ) ≤ adjust (K^2) (top c n) n := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  obtain ⟨hu,hl⟩ := full_band hk hm hc hn
  have hp := width_pos n
  have ht : 0 < top c n := div_pos (add_pos (lt_of_lt_of_le (by norm_num) hc.1) (frac_pos _)) hp
  constructor
  · rw [adjust,← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    rw [sub_lt_iff_lt_add,sqrt_lt' (by positivity)]
    unfold up residual at hl
    linarith only [hl]
  · rw [adjust,Int.le_floor]
    push_cast
    rw [le_sub_iff_add_le,le_sqrt (by positivity) (by positivity)]
    unfold downR Gaps.R Gaps.A at hu
    push_cast at hu
    linarith only [hu]

end
end HeightSwitch.Uniform
