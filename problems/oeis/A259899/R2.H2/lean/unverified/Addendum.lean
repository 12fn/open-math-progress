import Extra

namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real Records Bounds
noncomputable section

def reference (s : ℝ) := ∑' b, refBlock s (w0 s) b
def centerCut (s : ℝ) := min (cutoff 2) (max (cutoff (-2)) (-reference s/slopeScale s))

variable {K : ℝ} {n m h : ℕ}

lemma reference_error (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Required (K^2) m h) :
    |errAt (K^2) h-reference (K^2)| ≤ 10^90/X h := by
  let s := K^2
  let f := measured s (previous s h) h
  let g := refBlock s (w0 s)
  have hf : HasSum f (adjustment s (previous s h) h) := has_adjust hk hm hr
  have ht := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (4*10^84/X h)
  have he (b : ℕ) : |f b-g b| ≤ (4*10^84/X h)*(1/2)^b := approx_block hk hm hr b
  have hd : Summable (fun b => f b-g b) := Summable.of_norm_bounded ht.summable
    (by simpa only [Real.norm_eq_abs] using he)
  have hg : Summable g := by
    convert! hf.summable.sub hd using 1
    funext b
    simp
  have hv := hf.sub hg.hasSum
  have hu := hasSum_le (fun b => (abs_le.mp (he b)).2) hv ht
  have hl := hasSum_le (fun b => (abs_le.mp (he b)).1) ht.neg hv
  have hq := abs_le.mp (point hk hm hr).2.2.2
  change -((4*10^84/X h)*(1-(1:ℝ)/2)⁻¹) ≤ adjustment (K^2) (previous (K^2) h) h-reference (K^2) at hl
  change adjustment (K^2) (previous (K^2) h) h-reference (K^2) ≤ (4*10^84/X h)*(1-(1:ℝ)/2)⁻¹ at hu
  rw [abs_le]
  norm_num at hl hu
  simp only [div_eq_mul_inv] at hl hu hq ⊢
  constructor <;> linarith only [hl,hu,hq.1,hq.2,inv_pos.mpr (Xpos h)]

lemma center_bounds (s : ℝ) : cutoff (-2) ≤ centerCut s ∧ centerCut s ≤ cutoff 2 :=
  ⟨le_min (by linarith only [width_cutoff]) (le_max_left _ _),min_le_left _ _⟩

lemma refine_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 18*10^99 < h+2) :
    (lateTest (K^2) h → centerCut (K^2)-10^90/X h < grid (K^2) h) ∧
    (centerCut (K^2)+10^90/X h ≤ grid (K^2) h → lateTest (K^2) h) := by
  have h₀ := sharp_late hk hm hh tight_cert
  have hd : 0 < 10^90/X h := div_pos (by norm_num) (Xpos _)
  have hc := (center_bounds (K^2)).2
  by_cases hg : grid (K^2) h < cutoff 2
  · have hb : grid (K^2) h < 0.11 := hg.trans (by linarith only [edge_bounds.2.2.2])
    obtain ⟨m,_,_,hcan⟩ := candidate_exists hk hm hh hb
    have hr : Required (K^2) m h := ⟨hh,hcan,hb⟩
    have he := abs_le.mp (reference_error hk hm hr)
    unfold errAt at he
    have hl := (slope_scale_bound (precise_scale hk hm).1 (precise_scale hk hm).2).1
    have hp : 0 < slopeScale (K^2) := by linarith
    have hx : 10^90/X h < slopeScale (K^2)*(10^90/X h) :=
      lt_mul_of_one_lt_left hd (by linarith only [hl])
    constructor
    · intro ht
      have hf := h₀.1 ht
      have hs := (test_iff hk hm hr).mp ht
      rw [sub_lt_iff_lt_add,centerCut]
      apply lt_of_le_of_lt (min_le_right _ _)
      apply max_lt (by linarith only [hf,hd])
      rw [div_lt_iff₀ hp]
      linarith only [hs,he.2,hx]
    · intro ht
      have h1 : centerCut (K^2) < cutoff 2 := by linarith only [ht,hg,hd]
      have h2 : -reference (K^2)/slopeScale (K^2) ≤ centerCut (K^2) := by
        unfold centerCut at h1 ⊢
        rw [min_eq_right ((min_lt_iff.mp h1).resolve_left (lt_irrefl _)).le]
        exact le_max_right _ _
      rw [div_le_iff₀ hp] at h2
      apply (test_iff hk hm hr).mpr
      linarith only [he.1,h2,hx,mul_le_mul_of_nonneg_left ht hp.le]
  · exact ⟨fun _ => by linarith only [hg,hc,hd],fun _ => h₀.2 (le_of_not_gt hg)⟩

def low (s : ℝ) (n : ℕ) := max (cutoff (-2)) (centerCut s-10^90/((n:ℝ)+1))
def high (s : ℝ) (n : ℕ) := min (cutoff 2) (centerCut s+10^90/((n:ℝ)+1))

lemma low_bounds (s : ℝ) (n : ℕ) : cutoff (-2) ≤ low s n ∧ low s n < cutoff 2 := by
  have h : 0 < 10^90/((n:ℝ)+1) := by positivity
  exact ⟨le_max_left _ _,max_lt (by linarith only [width_cutoff])
    (by linarith only [h,(center_bounds s).2])⟩

lemma high_bounds (s : ℝ) (n : ℕ) : cutoff (-2) < high s n ∧ high s n ≤ cutoff 2 := by
  have h : 0 < 10^90/((n:ℝ)+1) := by positivity
  exact ⟨lt_min (by linarith only [width_cutoff])
    (by linarith only [h,(center_bounds s).1]),min_le_left _ _⟩

lemma big_X (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 2 ≤ h) : (previous (K^2) h:ℝ)+1 ≤ X h := by
  obtain ⟨_,hr,_,he,_⟩ := grid_facts hk hm h hh
  unfold residual at he
  unfold X
  linarith only [he, (shift_range hk hm).1,mul_pos (sq_pos_of_pos hk) hr,
    mul_le_mul_of_nonneg_right (scale_bounds hk hm).1 (Nat.cast_nonneg (α := ℝ) (previous (K^2) h)),
    Nat.cast_nonneg (α := ℝ) (previous (K^2) h)]

end
end HeightSwitch.Root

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

namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real Records Bounds
noncomputable section
variable {K : ℝ} {i j : ℕ}

lemma first_spacing (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : 100 < i) (hij : i < j) (hj : 18*10^99 < j+2)
    (hti : lateTest (K^2) i) (htj : ¬lateTest (K^2) j) :
    0.10471295*(X j-X i) <
      X i*X j*(remainder (K^2) i-remainder (K^2) j) := by
  let s := K^2
  have hjg : grid s j < cutoff 2 :=
    lt_of_not_ge (mt (sharp_late hk hm hj tight_cert).2 htj)
  have ha : 0 < (X j-X i)*(grid s i-0.10471295) + X i*(grid s i-grid s j) := by
    rcases le_or_gt (i+2) (18*10^99) with h|h
    · have h0 : 0.18 ≤ grid s i :=
        Lattice.grid_prefix hk hm i hi (h.trans_lt Lattice.covered)
      exact add_pos (mul_pos (sub_pos.mpr (Xmono hij)) (by linarith only [h0]))
        (mul_pos (Xpos _) (by linarith only [h0,hjg,edge_bounds.1]))
    have h0 : 10^100 ≤ X j-X i := by
      have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      have hl : 18*10^99 < (i:ℝ)+2 := by exact_mod_cast h
      unfold X
      linarith only [hl,pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+1+2)
        (add_le_add_left hu 2) 2]
    have h1 : 1/10^9 < grid s i-0.10471295 := by
      unfold s
      linarith only [(sharp_late hk hm h tight_cert).1 hti, edge_bounds.2.2.1]
    have h2 : grid s j < centerCut s + 10^90/X i :=
      lt_of_lt_of_le (lt_of_not_ge (mt (refine_test hk hm hj).2 htj))
        (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (Xpos _) (Xmono hij).le))
    have h3 : grid s j-grid s i < 2*10^90/X i := by
      have ht : centerCut s-10^90/X i < grid s i := (refine_test hk hm h).1 hti
      simp only [div_eq_mul_inv] at h2 ht ⊢
      linarith
    rw [lt_div_iff₀ (Xpos _)] at h3
    linarith only [h3,mul_le_mul h0 h1.le (by norm_num) (by linarith only [h0])]
  change 0 < (X j-X i)*(X i*remainder (K^2) i-0.10471295) +
      X i*(X i*remainder (K^2) i-X j*remainder (K^2) j) at ha
  linarith only [ha]

def Spaced (s : ℝ) (j : ℕ) : Prop :=
  ∀ i : ℕ, 100 < i → i < j → ∀ z : ℤ, (X j-X i)/s ≤ z →
    0.10471295*(X j-X i) < X i*X j*((z:ℝ) - (X j-X i)/s)

lemma first_spaced (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hj : 18*10^99 < j+2) (htj : ¬lateTest (K^2) j)
    (hi : ∀ i, 100 < i → i < j → lateTest (K^2) i) :
    Spaced (K^2) j := by
  intro i hi' hij z hz
  apply (first_spacing hk hm hi' hij hj (hi i hi' hij) htj).trans_le
  apply mul_le_mul_of_nonneg_left _ (mul_pos (Xpos i) (Xpos j)).le
  let b := boundary (K^2) (shiftQ (K^2))
  have he : remainder (K^2) i-remainder (K^2) j =
      ((b j:ℝ)-b i)-(X j-X i)/K^2 := by
    unfold b remainder X
    ring
  have hn : ((b j:ℝ)-b i) < z+1 := by
    linarith only [(grid_facts hk hm i (by omega)).2.2.1,
      (grid_facts hk hm j (by omega)).2.1,hz,he]
  have hn' : (b j:ℤ)-b i < z+1 := by exact_mod_cast hn
  rw [he]
  exact sub_le_sub (by exact_mod_cast (by omega : (b j:ℤ)-b i ≤ z)) le_rfl

end
end HeightSwitch.Root

namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real Records Bounds Last Rapid.Fast
noncomputable section
attribute [local instance] Rapid.High.config Rapid.High.quality
variable {K : ℝ} {i j m : ℕ}

def Survivor (s : ℝ) (m j : ℕ) :=
  Keep s m j ∧ Spaced s j ∧ grid s j < centerCut s + 10^90/X j

def Check (s : ℝ) (m h : ℕ) : Prop :=
  Survivor s m h ∧ ((∀ i, Survivor s m i → h ≤ i) ∨ (∀ i, Survivor s m i → i ≤ h))

lemma survivor_pass (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (ht : ∀ i, Check (K^2) m i → lateTest (K^2) i)
    (hh : Survivor (K^2) m j) : lateTest (K^2) j := by
  classical
  have hf : {i | Survivor (K^2) m i}.Finite :=
    (finite_step hk hm m hr).subset fun _ h => h.1.1
  let T := hf.toFinset
  have mem (i) : i ∈ T ↔ Survivor (K^2) m i := Set.Finite.mem_toFinset _
  have H : j ∈ T := (mem _).mpr hh
  have ht' : T.Nonempty := ⟨_,H⟩
  let i := T.min' ht'
  let k := T.max' ht'
  have hi : Survivor (K^2) m i := (mem _).mp (T.min'_mem ht')
  have hk' : Survivor (K^2) m k := (mem _).mp (T.max'_mem ht')
  have ti := ht i ⟨hi,.inl (fun j hj => T.min'_le _ ((mem j).mpr hj))⟩
  have tk := ht k ⟨hk',.inr (fun j hj => T.le_max' _ ((mem j).mpr hj))⟩
  rcases (T.min'_le _ H).eq_or_lt with he|he
  · exact he ▸ ti
  rcases (T.le_max' _ H).eq_or_lt with he'|he'
  · exact he'.symm ▸ tk
  exact interior hk hm hr hl hi.1.1 hh.1.1 hk'.1.1 he he' ti tk


theorem root_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ m : ℕ, den ≤ m → Record (1/K^2) m →
        ∀ j, Check (K^2) m j →
        max (cutoff (-2)) (centerCut (K^2) - 10^90/X j) < grid (K^2) j ∧
        dyckHeightCount (previous (K^2) j) (j+1) ≤ dyckHeightCount (previous (K^2) j) j := by
  constructor
  · intro h m _ _ j hj
    have hlarge := hj.1.1.1.1
    have ht := (law_iff_late hk hm).mp (law_iff_h2.mpr h) j (by omega)
    exact ⟨max_lt ((sharp_late hk hm hlarge tight_cert).1 ht)
      ((refine_test hk hm hlarge).1 ht),(late_iff hk hm (by omega : 100 < j)).mp ht⟩
  intro ht
  apply law_iff_h2.mp
  apply (law_iff_late hk hm).mpr
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hh
    by_cases hl : (j+2)^2 < den
    · apply (late_bounds hk hm hh).2
      exact Rapid.Fast.grid_prefix Rapid.High.valid 19295 pass19295 hk hm j hh hl
    by_contra hf
    have hj : 18*10^99 < j+2 := by
      by_contra! he
      exact hf ((late_bounds hk hm hh).2
        (Lattice.grid_prefix hk hm j hh (he.trans_lt Lattice.covered)))
    have hmin : Minimum (K^2) (j+2) := by
      intro L hL
      by_contra! he
      rcases le_or_gt L (18*10^99) with h|h
      · exact hf (prefix_level hk hm h hj he)
      let i := L-2
      have hi : i+2 = L := by unfold i; omega
      rw [← hi] at he
      exact hf (inherit_rem hk hm (by omega) (by omega) (ih i (by omega) (by omega)) he)
    have hg := lt_of_not_ge (mt (sharp_late hk hm hj tight_cert).2 hf)
    have hb : grid (K^2) j < 0.11 := hg.trans (by linarith only [edge_bounds.2.2.2])
    obtain ⟨m,hm',hr,hc⟩ := candidate_exists hk hm hj hb
    have hden := Last.lower (scale_bounds hk hm).1 Last.certificate.1 (den_error hk hm) hr.1
      (le_of_not_gt hl) hc.2.1
    have hs : Survivor (K^2) m j := ⟨⟨⟨hj,hc,hb⟩,le_of_not_gt hl,hmin,hg⟩,
      first_spaced hk hm hj hf (fun i h₁ h₂ => ih i h₂ h₁),
      lt_of_not_ge (mt (refine_test hk hm hj).2 hf)⟩
    apply hf
    apply survivor_pass hk hm hr hm' _ hs
    intro i hi
    have := hi.1.1.1.1
    exact (late_iff hk hm (by omega : 100 < i)).mpr (ht m hden hr i hi).2

end
end HeightSwitch.Root

namespace HeightSwitch.Secant
open OMA.S_oeis_a259899 Discrete Periods Endpoints
noncomputable section

def slope (i j u v : ℕ) : ℚ :=
  ((v:ℚ)-u-1)/(((j:ℚ)+2)^2-((i:ℚ)+2)^2)

def Upper (s : ℝ) : Prop :=
  ∀ i j u v : ℕ, 1000 ≤ i → i < j → Cross i u → Cross j v → (slope i j u v:ℝ) < 1/s

def Extend : Prop :=
  ∀ i j u v : ℕ, 1000 ≤ i → i < j → Cross i u → Cross j v →
    ∃ k w : ℕ, j < k ∧ Cross k w ∧ slope i j u v < slope j k v w

variable {K : ℝ} {i j u v : ℕ}

lemma slope_cast (i j u v : ℕ) : (slope i j u v:ℝ) =
    ((v:ℝ)-u-1)/(X j-X i) := by unfold slope X; push_cast; rfl

lemma below_iff {s : ℝ} (hij : i < j) :
    (slope i j u v:ℝ) < 1/s ↔ (v:ℝ)-u-1 < x s j - x s i := by
  rw [slope_cast,div_lt_iff₀ (sub_pos.mpr (Xmono hij))]
  have he : 1/s*(X j-X i) = x s j - x s i := by unfold x; simp only [div_eq_mul_inv]; ring
  rw [he]

lemma recover (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hu : Upper (K^2)) (hi : 1000 ≤ i) (hc : Cross i u) :
    x (K^2) i ≤ (u:ℝ)+1 := by
  by_contra! hf
  let δ := x (K^2) i - ((u:ℝ)+1)
  have hd : 0 < δ := sub_pos.mpr hf
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  obtain ⟨t,ht,a,b,hlo,hhi⟩ := simultaneous (K^2)⁻¹ (N+1)
    (show 0 < (δ/2)/(2*((i:ℝ)+1)^2) by positivity) (show 1 ≤ 2*((i:ℝ)+2) by linarith)
  have ha := drift_bounds (by positivity : 0 < δ/2) (le_refl i) (by omega : 1 ≤ i) hlo hhi
  rw [← drift_eq,one_mul] at ha
  obtain ⟨v,hv⟩ := cross_exists hk hm (show 100 < i+t by omega)
  have hx : (N:ℝ) ≤ X (i+t) := by
    have he : (N:ℝ) ≤ (i+t:ℕ) := by exact_mod_cast (show N ≤ i+t by omega)
    unfold X
    nlinarith
  have hδ : 1 < X (i+t)*δ := (div_lt_iff₀ hd).mp (hN.trans_le hx)
  have hp : x (K^2) (i+t)-((v:ℝ)+1) < δ/2 := by
    apply lt_of_mul_lt_mul_right _ (Xpos (i+t)).le
    linarith only [hδ,upper_gap hk hm (by omega) hv]
  have he := (below_iff (by omega : i < i+t)).mp (hu i (i+t) u v hi (by omega) hc hv)
  have hl : (u:ℤ)+Periods.step a b i 1 < v := by
    have h : (u:ℝ)+Periods.step a b i 1 < v := by unfold δ at *; linarith only [ha.1,hp]
    exact_mod_cast h
  have hh : (v:ℤ) < (u:ℤ)+Periods.step a b i 1+1 := by
    have h : (v:ℝ) < (u:ℝ)+Periods.step a b i 1+1 := by linarith only [he,ha.2]
    exact_mod_cast h
  omega

theorem upper_iff_h2 (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔ Upper (K^2) := by
  rw [← law_iff_h2]
  constructor
  · intro hl i j u v hi hij hc hd
    have hu := rounded hk hm hl (by omega) hc
    have hv := rounded hk hm hl (by omega) hd
    exact (below_iff hij).mpr (by linarith)
  · intro hr
    apply (law_iff_late hk hm).mpr
    intro h hh
    rcases le_or_gt 1000 h with hh'|hh'
    · obtain ⟨n,hc⟩ := cross_exists hk hm hh
      have hb := (upper_iff hk h n).mp (recover hk hm hr hh' hc)
      have hv := (before_boundary hk hm hh).2
      have he := cross_region hk hm hh hc
      have hprev : previous (K^2) h = n := by unfold SwitchRow at he; omega
      unfold lateTest
      rw [hprev]
      exact hc.2.1
    · apply (late_bounds hk hm hh).2
      exact Lattice.grid_prefix hk hm h hh ((by omega : h+2 ≤ 18*10^99).trans_lt Lattice.covered)


lemma near (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : 1000 ≤ i) (hij : i < j) (hc : Cross i u) (he : Cross j v)
    {δ : ℝ} (hd : 0 < δ) (hj : 3/δ < j) :
    |(slope i j u v:ℝ) - 1/K^2| < δ := by
  have hs : (j:ℝ) ≤ X j-X i := by
    have ht : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    unfold X
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hd' := (div_lt_iff₀ hd).mp (hj.trans_le hs)
  have h := abs_le.mp (cross_coarse hk hm (by omega) hc)
  have h' := abs_le.mp (cross_coarse hk hm (by omega) he)
  have hp := sub_pos.mpr (Xmono hij)
  have hx : 1/K^2*(X j-X i) = x (K^2) j - x (K^2) i := by
    unfold x
    simp only [div_eq_mul_inv]; ring
  rw [slope_cast,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ hp,sub_lt_iff_lt_add,div_lt_iff₀ hp]
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2,hx,hd']

lemma chain (hr : Extend) (hi : 1000 ≤ i) (hij : i < j) (hc : Cross i u) (he : Cross j v)
    (N : ℕ) : ∃ a b c d : ℕ, 1000 ≤ a ∧ a < b ∧ Cross a c ∧ Cross b d ∧
      N ≤ b ∧ slope i j u v ≤ slope a b c d := by
  induction N with
  | zero => exact ⟨i,j,u,v,hi,hij,hc,he,Nat.zero_le _,le_rfl⟩
  | succ N ih =>
    obtain ⟨a,b,c,d,ha,hb,hc',hd',hn,hs⟩ := ih
    obtain ⟨k,w,hk,hw,ht⟩ := hr a b c d ha hb hc' hd'
    exact ⟨b,k,d,w,by omega,hk,hd',hw,by omega,hs.trans ht.le⟩

theorem h2_iff_extend : OMA.R_oeis_a259899_R2.H2 ↔ Extend := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  rw [upper_iff_h2 hk hm]
  constructor
  · intro hu i j u v hi hij hc he
    have hd := sub_pos.mpr (hu i j u v hi hij hc he)
    obtain ⟨N,hN⟩ := exists_nat_gt (3/(1/K^2-(slope i j u v:ℝ)))
    let k := N+j+1
    have hjk : j < k := by unfold k; omega
    obtain ⟨w,hw⟩ := cross_exists hk hm (show 100 < k by omega)
    have h := near hk hm (by omega) hjk he hw hd
      (hN.trans_le (by exact_mod_cast (show N ≤ k by unfold k; omega)))
    have h' : (slope i j u v:ℝ) < slope j k v w := by linarith only [(abs_lt.mp h).1]
    exact ⟨k,w,hjk,hw,by exact_mod_cast h'⟩
  · intro hr i j u v hi hij hc he
    by_contra! hf
    obtain ⟨k,w,hk',hw,ht⟩ := hr i j u v hi hij hc he
    have hd := sub_pos.mpr (hf.trans_lt (show (slope i j u v:ℝ) < slope j k v w by exact_mod_cast ht))
    obtain ⟨N,hN⟩ := exists_nat_gt (3/((slope j k v w:ℝ)-1/K^2))
    obtain ⟨a,b,c,d,ha,hb,hc',hd',hn,hs⟩ := chain hr (by omega) hk' he hw N
    have h := near hk hm ha hb hc' hd' hd (hN.trans_le (by exact_mod_cast hn))
    have h' : (slope j k v w:ℝ) ≤ slope a b c d := by exact_mod_cast hs
    linarith only [h',(abs_lt.mp h).2]

end
end HeightSwitch.Secant
#print axioms HeightSwitch.Root.first_spaced
#print axioms HeightSwitch.Root.tight_sandwich
#print axioms HeightSwitch.Root.tight_gap
#print axioms HeightSwitch.Root.root_test
#print axioms HeightSwitch.Secant.h2_iff_extend
