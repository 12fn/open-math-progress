import Narrow
namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real
noncomputable section

variable {K : ℝ} {n h : ℕ}

lemma lower_tight (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hn : 1 ≤ n) : U (K^2) n (low (K^2) n) < X (modalHeight n) := by
  let s := K^2
  let h := modalHeight n
  have hs : 0 < s := sq_pos_of_pos hk
  have hq : 0 < shiftQ s := by have := shift_range hk hm; unfold s; linarith
  apply lt_of_not_ge
  rw [compare hs (cutoff_pos.1.trans_le (low_bounds _ _).1) n (Xpos _),not_le]
  have hn' : ¬ boundary s (shiftQ s) h ≤ n := by
    rw [floor_boundary hs _ _ (by positivity)]
    exact (all_rows hk hm n hn).1.not_gt
  have hc : low (K^2) n < 0.15 := by linarith only [(low_bounds (K^2) n).2,edge_bounds.2.2.2]
  obtain ⟨ha,_,hmax⟩ := mode_spec n hn
  change 1 ≤ h at ha
  change s*low (K^2) n < X h*(X h-s*n-shiftQ s)
  rcases le_or_gt h 100 with hh|hh
  · have he : (n:ℝ) < Descent.arg s (h+2) := by
      rw [boundary_le hs,not_le] at hn'
      rw [Descent.arg,lt_div_iff₀ hs]
      push_cast
      linarith
    have hf := tiny_safe hk hm (by omega : 3 ≤ h+2) (by omega) he
    rw [Nat.cast_add,Nat.cast_ofNat] at hf
    exact (mul_lt_mul_of_pos_left (by linarith : low (K^2) n < 3/20) hs).trans hf
  have hp := (before_boundary hk hm hh).2
  have hnp : n ≤ previous s h := by unfold previous; omega
  have hgrid := previous_mul hk hm (by omega : 2 ≤ h)
  rcases hnp.eq_or_lt with h₁|h₁
  · have hl : lateTest (K^2) h := by
      apply (late_iff hk hm hh).mpr
      rw [← show n = previous (K^2) h from h₁]
      exact hmax _ (by omega) ((Nat.succ_le_of_lt (before_boundary hk hm hh).1).trans h₁.ge)
    have he : low (K^2) n < grid s h := by
      rcases lt_or_ge (18*10^99) (h+2) with hg|hg
      · apply max_lt ((sharp_late hk hm hg tight_cert).1 hl)
        have ht : (n:ℝ)+1 ≤ X h := by rw [h₁]; exact big_X hk hm (by omega)
        exact lt_of_le_of_lt (sub_le_sub_left (div_le_div_of_nonneg_left
          (by norm_num) (by positivity) ht) _) ((refine_test hk hm hg).1 hl)
      · exact lt_of_lt_of_le (by linarith only [hc] : low (K^2) n < 0.18)
          (Lattice.grid_prefix hk hm h hh (hg.trans_lt Lattice.covered))
    rw [h₁] at he ⊢
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left he hs) hgrid.symm
  · have hr : 0 ≤ grid (K^2) h := mul_nonneg (sq_nonneg _)
      (grid_facts hk hm h (by omega)).2.1.le
    have ht : s*low (K^2) n < s*X h := mul_lt_mul_of_pos_left (by
      unfold X; nlinarith [Nat.cast_nonneg (α := ℝ) h]) hs
    have h₁' : (n:ℝ)+1 ≤ previous s h := by exact_mod_cast h₁
    change X h * (X h-s*previous s h-shiftQ s) = s*grid (K^2) h at hgrid
    linarith only [ht,hgrid,mul_nonneg hs.le hr,
      mul_le_mul_of_nonneg_left h₁' (mul_pos hs (Xpos h)).le]

lemma upper_tight (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hn : 1 ≤ n) :
    ((modalHeight n:ℝ)+1)^2 ≤ U (K^2) n (high (K^2) n) := by
  have hs := sq_pos_of_pos hk
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  rw [compare hs (cutoff_pos.1.trans (high_bounds _ _).1) n (by positivity)]
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · have ht := (Int.le_floor (a := Real.sqrt (K^2*n+shiftQ (K^2))-1)).mp he.le
    rw [Int.cast_natCast] at ht
    have hh : ((modalHeight n:ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2) :=
      (le_sqrt (by positivity) (by positivity)).mp (by linarith only [ht])
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hh]))
      (mul_pos hs (cutoff_pos.1.trans (high_bounds _ _).1)).le
  let h := modalHeight n-1
  obtain ⟨⟨hl,_⟩,hp⟩ := Isolation.miss_position hk hm hn he
  change 18*10^99 < h+2 at hl
  change n = previous (K^2) h at hp
  have hi : modalHeight n = h+1 := by unfold h at *; omega
  have hf : ¬ lateTest (K^2) h := by
    intro hlate
    have ht := (late_iff hk hm (by omega : 100 < h)).mp hlate
    rw [← hp] at ht
    have hu := mode_strict n h hn (by omega) (by omega)
    rw [hi] at hu
    exact hu.not_ge ht
  have hg : grid (K^2) h < high (K^2) n := by
    apply lt_min (lt_of_not_ge (mt (sharp_late hk hm hl tight_cert).2 hf))
    have ht : (n:ℝ)+1 ≤ X h := by rw [hp]; exact big_X hk hm (by omega)
    exact lt_of_lt_of_le (lt_of_not_ge (mt (refine_test hk hm hl).2 hf))
      (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) ht))
  rw [hp] at hg
  have hsq : ((modalHeight n:ℝ)+1)^2 = X h := by rw [hi,Nat.cast_succ,X]; ring
  rw [hsq,hp,previous_mul hk hm (by omega)]
  exact (mul_lt_mul_of_pos_left hg hs).le

theorem tight_sandwich (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ⌊√(U (K^2) n (low (K^2) n)) - 1⌋ ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ ⌊√(U (K^2) n (high (K^2) n)) - 1⌋ := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have hp : 0 < K^2*n+shiftQ (K^2) := by positivity
  constructor
  · have ht := (sqrt_lt (hp.le.trans (U_ge (sq_pos_of_pos hk) hq (cutoff_pos.1.trans_le (low_bounds _ _).1) n))
      (show (0:ℝ) ≤ modalHeight n+2 by positivity)).mpr (lower_tight hk hm hn)
    rw [← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    linarith
  · have ht := (le_sqrt (by positivity : (0:ℝ) ≤ modalHeight n+1)
      (hp.le.trans (U_ge (sq_pos_of_pos hk) hq (cutoff_pos.1.trans (high_bounds _ _).1) n))).mpr (upper_tight hk hm hn)
    rw [Int.le_floor,Int.cast_natCast]
    linarith

lemma tight_gap (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) :
    U (K^2) n (high (K^2) n) - U (K^2) n (low (K^2) n) ≤ 2*10^90/((n:ℝ)+1)^2 := by
  let a := U (K^2) n (low (K^2) n)
  let b := U (K^2) n (high (K^2) n)
  let y := K^2*n + shiftQ (K^2)
  have hs := sq_pos_of_pos hk
  have hq : K^2 ≤ shiftQ (K^2) := by linarith [(scale_bounds hk hm).2,(shift_range hk hm).1]
  have ha : y ≤ a := U_ge hs (hs.trans_le hq) (cutoff_pos.1.trans_le (low_bounds _ _).1) n
  have hb : y ≤ b := U_ge hs (hs.trans_le hq) (cutoff_pos.1.trans (high_bounds _ _).1) n
  have he : K^2*(n+1:ℝ) ≤ b+a-y := by unfold y at *; linarith
  have h : (b-a)*(b+a-y) = K^2*(high (K^2) n-low (K^2) n) := by
    unfold a b y
    linear_combination (U_eq hs (cutoff_pos.1.trans (high_bounds _ _).1) n) - (U_eq hs (cutoff_pos.1.trans_le (low_bounds _ _).1) n)
  change b-a ≤ _
  rcases le_or_gt (b-a) 0 with hn|hn
  · exact hn.trans (by positivity)
  have hw : high (K^2) n-low (K^2) n ≤ 2*10^90/((n:ℝ)+1) := by
    unfold high low
    have hmax := le_max_right (cutoff (-2)) (centerCut (K^2)-10^90/((n:ℝ)+1))
    have hmin := min_le_right (cutoff 2) (centerCut (K^2)+10^90/((n:ℝ)+1))
    simp only [div_eq_mul_inv] at *
    linarith only [hmax,hmin]
  rw [sq, ← div_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,mul_le_mul_of_nonneg_left he hn.le,mul_le_mul_of_nonneg_left hw hs.le]

end
end HeightSwitch.Root
