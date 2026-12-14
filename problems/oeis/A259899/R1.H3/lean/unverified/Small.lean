import Sparse
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real
namespace HeightSwitch.Envelope
open Threshold
noncomputable section

def guard (h : ℕ) : Prop :=
  let n := firstRow h - 1
  10500000+(n+3)*(n*267996987+359343000) < (n+3)*(h+2)^2*100000000

instance (h : ℕ) : Decidable (guard h) := by unfold guard; infer_instance

lemma small_check : ∀ h ∈ Icc 1 100, guard h := by decide +kernel

lemma slope_bounds :
    0 < cutoff (-2) ∧ cutoff (-2) < cutoff 3 ∧ cutoff 3 < 0.105 ∧
      cutoff 3 = cutoff 2 + 1/10^160 ∧ cutoff 3 - cutoff (-2) = 5/10^160 := by
  norm_num [cutoff,Threshold.digits]

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma small_residual {h n : ℕ} (hh : 1 ≤ h) (hu : h ≤ 100)
    (hn : n = previous (K^2) h) : 0.105 < ((n:ℝ)+3)*residual (K^2) n h := by
  have hw := small_check h (mem_Icc.mpr ⟨hh,hu⟩)
  have hb := (checked_row hk hm hh (verified_prefix h hh hu)).1
  rw [previous,hb] at hn
  have ht : (10500000:ℝ)+(n+3)*(n*267996987+359343000) <
      (n+3)*(h+2:ℝ)^2*100000000 := by
    rw [hn]
    exact_mod_cast (show 10500000+(firstRow h-1+3)*((firstRow h-1)*267996987+359343000) <
      (firstRow h-1+3)*(h+2)^2*100000000 from hw)
  have hs := (precise_scale hk hm).2
  have hq := (precise_shift hk hm).2
  unfold sHi at hs
  unfold qHi at hq
  unfold residual
  have h1 := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
  linarith only [ht,mul_le_mul_of_nonneg_left (add_le_add h1 hq) (by positivity : 0 ≤ (n:ℝ)+3)]

lemma previous_grid {n h : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) :
    grid (K^2) h ≤ ((n:ℝ)+3)*residual (K^2) n h ∧
    (n:ℝ)*residual (K^2) n h ≤ grid (K^2) h := by
  obtain ⟨_,hp,_,hr,hl,_⟩ := grid_facts hk hm h hh
  rw [← hn] at hr hl
  have hR : 0 < residual (K^2) n h := by rw [hr]; positivity
  have hx : K^2*n ≤ ((h:ℝ)+2)^2 := by
    unfold residual at hR
    linarith only [hR,(shift_range hk hm).1]
  constructor
  · unfold scaled width at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  · rw [hr,← mul_assoc,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right hx hp.le

lemma lower_aux {n h : ℕ} (hh : 1 ≤ h)
    (hl : n = previous (K^2) h)
    (hw : h < n → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n h := by
  by_cases hu : h ≤ 100
  · exact (slope_bounds.2.1.trans slope_bounds.2.2.1).trans (small_residual hk hm hh hu hl)
  have hp := (previous_grid hk hm (by omega : 2 ≤ h) hl).1
  refine lt_of_lt_of_le ?_ hp
  rcases lt_or_ge (18*10^99) (h+2) with h₁|h₁
  · apply (sharp_late hk hm h₁ tight_cert).1
    rw [late_iff hk hm (by omega : 100 < h),← hl]
    apply hw
    rw [hl]
    exact (before_boundary hk hm (by omega : 100 < h)).1
  · exact (slope_bounds.2.1.trans (slope_bounds.2.2.1.trans (by norm_num : (0.105:ℝ)<0.18))).trans_le
      (Lattice.grid_prefix hk hm h (by omega) (h₁.trans_lt Lattice.covered))

lemma lower_residual {n : ℕ} (hn : 1 ≤ n) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n (modalHeight n) := by
  have hp := sq_pos_of_pos hk
  have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have hl : n < boundary (K^2) (shiftQ (K^2)) (modalHeight n) := by
    rw [← not_le,floor_boundary hp _ _ (by positivity)]
    exact (all_rows hk hm n hn).1.not_gt
  obtain ⟨ha,_,hmax⟩ := mode_spec n hn
  by_cases hb : n+1 = boundary (K^2) (shiftQ (K^2)) (modalHeight n)
  · exact lower_aux hk hm ha (by unfold previous; omega)
      (fun hm' => hmax _ (by omega) hm')
  have hR : K^2 < residual (K^2) n (modalHeight n) := by
    have ht : ¬ boundary (K^2) (shiftQ (K^2)) (modalHeight n) ≤ n+1 := by omega
    rw [boundary_le hp,Nat.cast_succ] at ht
    unfold residual
    linarith
  have hq := (scale_bounds hk hm).1
  have ht := mul_pos (show 0 < (n:ℝ)+2 by positivity) (hp.trans hR)
  linarith only [ht,hq,hR,slope_bounds.2.1,slope_bounds.2.2.1]

lemma upper_residual {n : ℕ} (hn : 1 ≤ n) :
    ((n:ℝ)+3)*Gaps.R (K^2) n ≤ cutoff 3 := by
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · have hf := (mode_spec n hn).1
    have hp : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
    have hs := sq_pos_of_pos hk
    have hb : boundary (K^2) (shiftQ (K^2)) (modalHeight n-1) ≤ n := by
      rw [floor_boundary hs _ _ (by positivity)]
      change ((modalHeight n-1:ℕ):ℤ) < guess (K^2) n
      omega
    rw [boundary_le hs,Nat.cast_sub hf,Nat.cast_one] at hb
    have hr : Gaps.R (K^2) n ≤ 0 := by
      unfold Gaps.R Gaps.A
      push_cast
      linarith only [hb]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr).trans
      (slope_bounds.1.trans slope_bounds.2.1).le
  have hu : 10^200 < n := lt_of_not_ge fun hl => he (Lattice.certified_200 hk hm n hn hl).2
  have hu' : (10:ℝ)^200 < n := by exact_mod_cast hu
  obtain ⟨hr,ht⟩ := Gaps.bad_sharp hk hm ⟨hn,mt (Local.pass_iff hn _).mp he⟩
  have h3 : 3*Gaps.R (K^2) n < 1/10^160 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 10^160)]
    have hn' : (3:ℝ)*10^160 < n := lt_trans (by norm_num) hu'
    linarith only [mul_lt_mul_of_pos_right hn' hr,ht,edge_bounds.2.2.2]
  rw [slope_bounds.2.2.2.1]
  linarith only [ht,h3]

def refined (s c : ℝ) (n : ℕ) : ℤ :=
  ⌊√(s*n + shiftQ s + c/((n:ℝ)+3)) - 1⌋

theorem bracket {n : ℕ} (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ refined (K^2) (cutoff 3) n := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have h3 := slope_bounds.1.trans slope_bounds.2.1
  constructor
  · rw [refined,← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    rw [sub_lt_iff_lt_add,sqrt_lt' (by positivity)]
    have he := lower_residual hk hm hn
    unfold residual at he
    have ht := (div_lt_iff₀' (by positivity : 0 < (n:ℝ)+3)).mpr he
    linarith only [ht]
  · rw [refined,Int.le_floor]
    push_cast
    rw [le_sub_iff_add_le,le_sqrt (by positivity) (by positivity)]
    have he := upper_residual hk hm hn
    have ht := (le_div_iff₀' (by positivity : 0 < (n:ℝ)+3)).mpr he
    unfold Gaps.R Gaps.A at ht
    push_cast at ht
    linarith only [ht]

theorem exact_prediction :
    H3 ↔ ∀ n : ℕ, 1 ≤ n → (modalHeight n:ℤ) = guess (K^2) n := by
  rw [Local.h3_iff_law]
  constructor
  · rintro ⟨J,q,r,hj,hj',hf⟩
    have e := scale_unique.unique (y₁ := J) (y₂ := K) ⟨hj,hj'⟩ ⟨hk,hm⟩
    subst J
    exact fun n hn => forced_prediction hk hm hf n hn
  · intro ht
    refine ⟨K,shiftQ (K^2),-1,hk,hm,?_⟩
    have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
    intro n hn
    exact ⟨by positivity,by rw [← sub_eq_add_neg]; exact ht n hn⟩

lemma prediction_mono {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    guess (K^2) n ≤ refined (K^2) c n := by
  unfold guess refined
  apply Int.floor_mono
  refine sub_le_sub (sqrt_le_sqrt ?_) le_rfl
  exact le_add_of_nonneg_right (by positivity)

theorem necessary (ht : H3) (n : ℕ) (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n = guess (K^2) n := by
  exact le_antisymm ((bracket hk hm hn).1.trans_eq ((exact_prediction hk hm).mp ht n hn))
    (prediction_mono hk hm slope_bounds.1.le n)

theorem sufficient (ht : ∀ n : ℕ, 1 ≤ n → refined (K^2) (cutoff 3) n = guess (K^2) n) : H3 := by
  apply (exact_prediction hk hm).mpr
  intro n hn
  exact le_antisymm ((bracket hk hm hn).2.trans_eq (ht n hn)) (all_rows hk hm n hn).1

omit hk hm in
theorem uniform_envelope :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      0 < q ∧ 0.10471295192345 < c ∧ c < 0.10471295192346 ∧
      ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+c/((n:ℝ)+3))-1⌋ ≤ (m:ℤ) ∧
        (m:ℤ) ≤ ⌊√(K^2*n+q+(c+5/10^160)/((n:ℝ)+3))-1⌋ ∧
        Local.Left n m ∧ Local.Right n m := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  refine ⟨K,_,cutoff (-2),hk,hm,hs,edge_bounds.2.2.1,?_,?_⟩
  · linarith only [edge_bounds.2.2.2,width_cutoff]
  intro n hn
  obtain ⟨m,hl,hu,hv,ha,hb⟩ := (Local.pass_iff hn _).mpr (Eq.refl (modalHeight n:ℤ))
  obtain ⟨h₁,h₂⟩ := bracket hk hm hn
  have he : cutoff (-2)+5/10^160 = cutoff 3 := by linarith only [slope_bounds.2.2.2.2]
  rw [he]
  exact ⟨m,hl,hu,h₁.trans_eq hv.symm,hv.trans_le h₂,ha,hb⟩
end
end HeightSwitch.Envelope
