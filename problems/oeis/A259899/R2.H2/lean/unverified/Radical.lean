import Combined
namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real
noncomputable section

def U (s : ℝ) (n : ℕ) (d : ℝ) :=
  let y := s*n+shiftQ s
  (y+√(y^2+4*s*d))/2

lemma compare {s d Z : ℝ} (hs : 0 < s) (hd : 0 < d) (n : ℕ) (hz : 0 < Z) :
    Z ≤ U s n d ↔ Z*(Z-s*n-shiftQ s) ≤ s*d := by
  let y := s*n+shiftQ s
  have hp : 0 < y^2+4*s*d := by positivity
  have hh := sq_sqrt hp.le
  have ht : 0 < √(y^2+4*s*d) := sqrt_pos.mpr hp
  have hq : y < √(y^2+4*s*d) := by nlinarith [mul_pos hs hd]
  have he : 0 < 2*Z-y+√(y^2+4*s*d) := by linarith
  change Z ≤ (y+√(y^2+4*s*d))/2 ↔ _
  have hf : (2*Z-y-√(y^2+4*s*d))*(2*Z-y+√(y^2+4*s*d)) =
      4*(Z*(Z-s*n-shiftQ s)-s*d) := by
    unfold y at *
    linear_combination -hh
  rw [show Z ≤ (y+√(y^2+4*s*d))/2 ↔ 2*Z-y-√(y^2+4*s*d) ≤ 0 by
    constructor <;> intro <;> linarith,← mul_le_mul_iff_left₀ he,zero_mul,hf]
  constructor <;> intro <;> linarith

lemma tiny_table : ∀ L : Fin 103, 3 ≤ L.val →
    267996987*3+20*L.val^2*(267996987*Descent.approx L) <
      20*L.val^2*(100000000*L.val^2+176650970) := by decide +kernel

variable {K : ℝ} {n h : ℕ}

lemma tiny_safe (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L : ℕ} (hl : 3 ≤ L) (hu : L < 103) (hn : (n:ℝ) < arg (K^2) L) :
    K^2*(3/20) < (L:ℝ)^2*((L:ℝ)^2-K^2*n-shiftQ (K^2)) := by
  let w := Descent.approx L
  have ha : 267996987*3+20*(L:ℝ)^2*(267996987*w) <
      20*(L:ℝ)^2*(100000000*(L:ℝ)^2+176650970) := by
    exact_mod_cast tiny_table ⟨L,hu⟩ hl
  have hb : 100000000*(L:ℝ)^2+176653974 < 267996985*((w:ℝ)+1) :=
    by exact_mod_cast (small_table ⟨L,hu⟩).2
  obtain ⟨hs,hs'⟩ := precise_scale hk hm
  obtain ⟨hq,hq'⟩ := precise_shift hk hm
  unfold sLo at hs
  unfold sHi at hs'
  unfold qLo at hq
  unfold qHi at hq'
  have hi : arg (K^2) L < (w:ℝ)-1 := by
    rw [arg,div_lt_iff₀ (sq_pos_of_pos hk)]
    linarith only [hb,hs,hs',hq,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg w)]
  have he : (n:ℝ)+1 < (w:ℝ) := by linarith only [hn,hi]
  have he' : n+1 < w := by exact_mod_cast he
  have hw : (n:ℝ)+2 ≤ w := by exact_mod_cast (show n+2 ≤ w by omega)
  have hf : K^2*n+shiftQ (K^2) ≤ (267996987*(w:ℝ)-176650970)/100000000 := by
    linarith only [hw,mul_le_mul_of_nonneg_left hw (sq_nonneg K),hs,hq',
      mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg w)]
  linarith only [ha,hs',mul_le_mul_of_nonneg_left hf (sq_nonneg (L:ℝ))]

lemma previous_mul (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 2 ≤ h) :
    X h * (X h-K^2*previous (K^2) h-shiftQ (K^2)) = K^2 * grid (K^2) h := by
  change X h * residual (K^2) (previous (K^2) h) h = K^2 * (X h * remainder (K^2) h)
  rw [(grid_facts hk hm h hh).2.2.2.1]; ring

lemma lower_rad (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hn : 1 ≤ n) : U (K^2) n (cutoff (-2)) < X (modalHeight n) := by
  let s := K^2
  let h := modalHeight n
  have hs : 0 < s := sq_pos_of_pos hk
  have hq : 0 < shiftQ s := by have := shift_range hk hm; unfold s; linarith
  apply lt_of_not_ge
  rw [compare hs (by linarith only [edge_bounds.2.2.1]) n (Xpos _),not_le]
  have hn' : ¬ boundary s (shiftQ s) h ≤ n := by
    rw [floor_boundary hs _ _ (by positivity)]
    exact (all_rows hk hm n hn).1.not_gt
  have hc : cutoff (-2) < 0.15 := by linarith only [width_cutoff,edge_bounds.2.2.2]
  obtain ⟨ha,_,hmax⟩ := mode_spec n hn
  change 1 ≤ h at ha
  change s*cutoff (-2) < X h*(X h-s*n-shiftQ s)
  rcases le_or_gt h 100 with hh|hh
  · have he : (n:ℝ) < Descent.arg s (h+2) := by
      rw [boundary_le hs,not_le] at hn'
      rw [Descent.arg,lt_div_iff₀ hs]
      push_cast
      linarith
    have hf := tiny_safe hk hm (by omega : 3 ≤ h+2) (by omega) he
    rw [Nat.cast_add,Nat.cast_ofNat] at hf
    exact (mul_lt_mul_of_pos_left (by linarith : cutoff (-2) < 3/20) hs).trans hf
  have hp := (before_boundary hk hm hh).2
  have hnp : n ≤ previous s h := by unfold previous; omega
  have hgrid := previous_mul hk hm (by omega : 2 ≤ h)
  rcases hnp.eq_or_lt with h₁|h₁
  · have hl : lateTest (K^2) h := by
      apply (late_iff hk hm hh).mpr
      rw [← show n = previous (K^2) h from h₁]
      exact hmax _ (by omega) ((Nat.succ_le_of_lt (before_boundary hk hm hh).1).trans h₁.ge)
    have he : cutoff (-2) < grid s h := by
      rcases lt_or_ge (18*10^99) (h+2) with hg|hg
      · exact (sharp_late hk hm hg tight_cert).1 hl
      · exact lt_of_lt_of_le (by linarith only [hc] : cutoff (-2) < 0.18)
          (Lattice.grid_prefix hk hm h hh (hg.trans_lt Lattice.covered))
    rw [h₁]
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left he hs) hgrid.symm
  · have hr : 0 ≤ grid (K^2) h := mul_nonneg (sq_nonneg _)
      (grid_facts hk hm h (by omega)).2.1.le
    have ht : s*cutoff (-2) < s*X h := mul_lt_mul_of_pos_left (by
      unfold X; nlinarith [Nat.cast_nonneg (α := ℝ) h]) hs
    have h₁' : (n:ℝ)+1 ≤ previous s h := by exact_mod_cast h₁
    change X h * (X h-s*previous s h-shiftQ s) = s*grid (K^2) h at hgrid
    linarith only [ht,hgrid,mul_nonneg hs.le hr,
      mul_le_mul_of_nonneg_left h₁' (mul_pos hs (Xpos h)).le]

lemma cutoff_pos : 0 < cutoff (-2) ∧ 0 < cutoff 2 := by
  constructor <;> linarith only [edge_bounds.2.2.1,width_cutoff]

lemma upper_rad (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hn : 1 ≤ n) :
    ((modalHeight n:ℝ)+1)^2 ≤ U (K^2) n (cutoff 2) := by
  have hs := sq_pos_of_pos hk
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  rw [compare hs cutoff_pos.2 n (by positivity)]
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · have ht := (Int.le_floor (a := Real.sqrt (K^2*n+shiftQ (K^2))-1)).mp he.le
    rw [Int.cast_natCast] at ht
    have hh : ((modalHeight n:ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2) :=
      (le_sqrt (by positivity) (by positivity)).mp (by linarith only [ht])
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hh]))
      (mul_pos hs cutoff_pos.2).le
  let h := modalHeight n-1
  obtain ⟨⟨hl,_⟩,hp⟩ := Isolation.miss_position hk hm hn he
  change 18*10^99 < h+2 at hl
  change n = previous (K^2) h at hp
  have hi : modalHeight n = h+1 := by unfold h at *; omega
  have hg : grid (K^2) h < cutoff 2 := by
    by_contra! hb
    have ht := (late_iff hk hm (by omega : 100 < h)).mp
      ((sharp_late hk hm hl tight_cert).2 hb)
    rw [← hp] at ht
    have hu := mode_strict n h hn (by omega) (by omega)
    rw [hi] at hu
    exact hu.not_ge ht
  have hsq : ((modalHeight n:ℝ)+1)^2 = X h := by rw [hi,Nat.cast_succ,X]; ring
  rw [hsq,hp,previous_mul hk hm (by omega)]
  exact (mul_lt_mul_of_pos_left hg hs).le

lemma U_ge {s d : ℝ} (hs : 0 < s) (hq : 0 < shiftQ s) (hd : 0 < d) (n : ℕ) :
    s*n+shiftQ s ≤ U s n d := by
  rw [compare hs hd n (by positivity)]
  have ht : s*n+shiftQ s-s*n-shiftQ s = 0 := by ring
  rw [ht,mul_zero]
  positivity

theorem sandwich (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ⌊√(U (K^2) n (cutoff (-2))) - 1⌋ ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ ⌊√(U (K^2) n (cutoff 2)) - 1⌋ := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have hp : 0 < K^2*n+shiftQ (K^2) := by positivity
  constructor
  · have ht := (sqrt_lt (hp.le.trans (U_ge (sq_pos_of_pos hk) hq cutoff_pos.1 n))
      (show (0:ℝ) ≤ modalHeight n+2 by positivity)).mpr (lower_rad hk hm hn)
    rw [← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    linarith
  · have ht := (le_sqrt (by positivity : (0:ℝ) ≤ modalHeight n+1)
      (hp.le.trans (U_ge (sq_pos_of_pos hk) hq cutoff_pos.2 n))).mpr (upper_rad hk hm hn)
    rw [Int.le_floor,Int.cast_natCast]
    linarith

lemma U_eq {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (n : ℕ) :
    (U s n d - (s*n+shiftQ s))*U s n d = s*d := by
  let y := s*n+shiftQ s
  change ((y+√(y^2+4*s*d))/2-y)*((y+√(y^2+4*s*d))/2) = s*d
  linear_combination sq_sqrt (by positivity : 0 ≤ y^2+4*s*d) / 4

lemma U_width (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {d : ℝ} (hd : 0 < d) (n : ℕ) :
    0 ≤ U (K^2) n d - (K^2*n+shiftQ (K^2)) ∧
    U (K^2) n d - (K^2*n+shiftQ (K^2)) ≤ d/((n:ℝ)+1) := by
  have hs := sq_pos_of_pos hk
  have hq : K^2 ≤ shiftQ (K^2) := by linarith [(scale_bounds hk hm).2,(shift_range hk hm).1]
  have ht := U_ge hs (hs.trans_le hq) hd n
  have he : K^2*(n+1:ℝ) ≤ U (K^2) n d := by linarith
  refine ⟨sub_nonneg.mpr ht,?_⟩
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht),U_eq hs hd n]

lemma radical_gap (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) :
    U (K^2) n (cutoff 2) - U (K^2) n (cutoff (-2)) ≤ (4/10^160)/((n:ℝ)+1) := by
  let a := U (K^2) n (cutoff (-2))
  let b := U (K^2) n (cutoff 2)
  let y := K^2*n + shiftQ (K^2)
  have hs := sq_pos_of_pos hk
  have hq : K^2 ≤ shiftQ (K^2) := by linarith [(scale_bounds hk hm).2,(shift_range hk hm).1]
  have ha : y ≤ a := U_ge hs (hs.trans_le hq) cutoff_pos.1 n
  have hb : y ≤ b := U_ge hs (hs.trans_le hq) cutoff_pos.2 n
  have he : K^2*(n+1:ℝ) ≤ b+a-y := by unfold y at *; linarith
  have h : (b-a)*(b+a-y) = K^2*(4/10^160) := by
    unfold a b y
    rw [← width_cutoff]
    linear_combination (U_eq hs cutoff_pos.2 n) - (U_eq hs cutoff_pos.1 n)
  have hab : 0 < b-a := pos_of_mul_pos_left (h.symm ▸ (by positivity : 0 < K^2*(4/10^160)))
    (le_trans (by positivity) he)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  change K^2*((b-a)*(n+1:ℝ)) ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left he hab.le]

theorem near_formula (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ cutoff 2 / ((max n (10^10000:ℕ):ℝ)+1) ∧
      (modalHeight n:ℤ) = ⌊√(K^2*n+shiftQ (K^2)+e) - 1⌋ := by
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · exact ⟨0,le_rfl,div_nonneg cutoff_pos.2.le (by positivity),by rw [add_zero]; exact he⟩
  have hbig : 10^10000 < n := by
    by_contra! hn'
    exact he (Rapid.Fast.certified_10000 hk hm n hn hn').2
  have hh : (modalHeight n:ℤ) = guess (K^2) (n+1) := by
    have ht := all_rows hk hm n hn
    have hg := guess_step hk hm n
    omega
  obtain ⟨hl,hu⟩ := U_width hk hm cutoff_pos.2 n
  rw [max_eq_left (Nat.cast_le (α := ℝ) |>.mpr hbig.le)]
  refine ⟨_,hl,hu,?_⟩
  rw [add_sub_cancel]
  refine le_antisymm (sandwich hk hm n hn).2 ?_
  rw [hh]
  apply Int.floor_mono
  apply sub_le_sub _ le_rfl
  apply Real.sqrt_le_sqrt
  have hd : cutoff 2/((n:ℝ)+1) ≤ 0.18 :=
    (div_le_self cutoff_pos.2.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans edge_bounds.1.le
  rw [Nat.cast_succ]
  linarith only [hu,hd,(scale_bounds hk hm).1]

theorem uniform_bracket (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    guess (K^2) n ≤ (modalHeight n:ℤ) ∧ (modalHeight n:ℤ) ≤
      ⌊√(K^2*n+shiftQ (K^2)+cutoff 2/((10:ℝ)^10000+1)) - 1⌋ := by
  obtain ⟨e,_,he,hm'⟩ := near_formula hk hm n hn
  refine ⟨(all_rows hk hm n hn).1,?_⟩
  rw [hm']
  apply Int.floor_mono
  apply sub_le_sub _ le_rfl
  apply Real.sqrt_le_sqrt
  apply add_le_add le_rfl
  apply he.trans
  apply div_le_div_of_nonneg_left cutoff_pos.2.le (by positivity)
  apply add_le_add _ le_rfl
  exact_mod_cast le_max_right n (10^10000:ℕ)

end
end HeightSwitch.Root
