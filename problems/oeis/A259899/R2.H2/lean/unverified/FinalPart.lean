import salvage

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
namespace HeightSwitch.Rapid.Fast
attribute [local instance] High.config High.quality
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
lemma band0 : OK 0 1000 := by decide +kernel
lemma band18 : OK 18000 1295 := by decide +kernel
end HeightSwitch.Rapid.Fast
#print axioms HeightSwitch.left
#print axioms HeightSwitch.right
#print axioms HeightSwitch.step
#print axioms HeightSwitch.terminal
#print axioms HeightSwitch.diagonal
#print axioms HeightSwitch.terminal_pos
#print axioms HeightSwitch.cross
#print axioms HeightSwitch.compare_space
#print axioms HeightSwitch.compare_time
#print axioms HeightSwitch.W_zero
#print axioms HeightSwitch.W_out
#print axioms HeightSwitch.W_init
#print axioms HeightSwitch.W_step
#print axioms HeightSwitch.J_first
#print axioms HeightSwitch.C_zero
#print axioms HeightSwitch.C_step
#print axioms HeightSwitch.J_second
#print axioms HeightSwitch.E_swap
#print axioms HeightSwitch.unfold_walk
#print axioms HeightSwitch.W_return
#print axioms HeightSwitch.mem_P
#print axioms HeightSwitch.trim
#print axioms HeightSwitch.P_step
#print axioms HeightSwitch.P_card
#print axioms HeightSwitch.count_E
#print axioms HeightSwitch.count_pos
#print axioms HeightSwitch.middle_pos
#print axioms HeightSwitch.chain_ratio
#print axioms HeightSwitch.compare_next
#print axioms HeightSwitch.compare_rows
#print axioms HeightSwitch.higher_later
#print axioms HeightSwitch.compare_columns
#print axioms HeightSwitch.mode_spec
#print axioms HeightSwitch.mode_strict
#print axioms HeightSwitch.mode_mono
#print axioms HeightSwitch.peak
#print axioms HeightSwitch.win_iff
#print axioms HeightSwitch.mode_of_switches
#print axioms HeightSwitch.boundary_le
#print axioms HeightSwitch.floor_boundary
#print axioms HeightSwitch.boundary_above
#print axioms HeightSwitch.boundary_incr
#print axioms HeightSwitch.formula_of_switches
#print axioms HeightSwitch.switches_of_formula
#print axioms HeightSwitch.floor_criterion
#print axioms HeightSwitch.sufficient
#print axioms HeightSwitch.term_sum
#print axioms HeightSwitch.term_deriv
#print axioms HeightSwitch.G_deriv
#print axioms HeightSwitch.theta_int
#print axioms HeightSwitch.inversion
#print axioms HeightSwitch.density_eq
#print axioms HeightSwitch.G_sq
#print axioms HeightSwitch.G_inv
#print axioms HeightSwitch.inversion_one
#print axioms HeightSwitch.density_dual
#print axioms HeightSwitch.G_positive
#print axioms HeightSwitch.G_grows
#print axioms HeightSwitch.density_deriv
#print axioms HeightSwitch.weighted_deriv
#print axioms HeightSwitch.tail_negative
#print axioms HeightSwitch.right_tail
#print axioms HeightSwitch.dual_tail
#print axioms HeightSwitch.left_tail
#print axioms HeightSwitch.scale_exists
#print axioms HeightSwitch.major_start
#print axioms HeightSwitch.major_step
#print axioms HeightSwitch.major_bound
#print axioms HeightSwitch.summand_major
#print axioms HeightSwitch.curvature_neg
#print axioms HeightSwitch.density_second
#print axioms HeightSwitch.slope_strict
#print axioms HeightSwitch.scale_range
#print axioms HeightSwitch.scale_unique
#print axioms HeightSwitch.bin_vanish
#print axioms HeightSwitch.bin_reflect
#print axioms HeightSwitch.bin_pascal
#print axioms HeightSwitch.per_sum
#print axioms HeightSwitch.per_step
#print axioms HeightSwitch.per_symm
#print axioms HeightSwitch.per_shift
#print axioms HeightSwitch.per_init
#print axioms HeightSwitch.images
#print axioms HeightSwitch.B_symm
#print axioms HeightSwitch.paired
#print axioms HeightSwitch.reflection
#print axioms HeightSwitch.telescope_down
#print axioms HeightSwitch.telescope_up
#print axioms HeightSwitch.triangle
#print axioms HeightSwitch.compare_sum
#print axioms HeightSwitch.bin_raise
#print axioms HeightSwitch.bin_raise'
#print axioms HeightSwitch.delta_step
#print axioms HeightSwitch.delta_one
#print axioms HeightSwitch.delta_two
#print axioms HeightSwitch.delta_three
#print axioms HeightSwitch.delta_four
#print axioms HeightSwitch.delta_diff
#print axioms HeightSwitch.fourth
#print axioms HeightSwitch.compare_weighted
#print axioms HeightSwitch.width_pos
#print axioms HeightSwitch.B_nonneg
#print axioms HeightSwitch.B_pos
#print axioms HeightSwitch.ratio_nonneg
#print axioms HeightSwitch.ratio_zero
#print axioms HeightSwitch.B_next
#print axioms HeightSwitch.ratio_step
#print axioms HeightSwitch.loss_step
#print axioms HeightSwitch.ratio_exp
#print axioms HeightSwitch.step_upper
#print axioms HeightSwitch.step_lower
#print axioms HeightSwitch.ratio_upper
#print axioms HeightSwitch.fifth
#print axioms HeightSwitch.ratio_lower
#print axioms HeightSwitch.exp_upper
#print axioms HeightSwitch.loss_bounds
#print axioms HeightSwitch.bin_error_hi
#print axioms HeightSwitch.bin_error_lo
#print axioms HeightSwitch.bin_error
#print axioms HeightSwitch.kernel_eq
#print axioms HeightSwitch.pol_bound
#print axioms HeightSwitch.ratio_le
#print axioms HeightSwitch.ratio_scaled
#print axioms HeightSwitch.kernel_bound
#print axioms HeightSwitch.quad_der
#print axioms HeightSwitch.lead_der1
#print axioms HeightSwitch.lead_der2
#print axioms HeightSwitch.lead_der3
#print axioms HeightSwitch.lead_der4
#print axioms HeightSwitch.corr_der1
#print axioms HeightSwitch.corr_der2
#print axioms HeightSwitch.lead_bounds
#print axioms HeightSwitch.corr_bounds
#print axioms HeightSwitch.center_bound
#print axioms HeightSwitch.cubic_der
#print axioms HeightSwitch.taylor_lead
#print axioms HeightSwitch.linear_der
#print axioms HeightSwitch.taylor_corr
#print axioms HeightSwitch.kernel_taylor
#print axioms HeightSwitch.avg_eq
#print axioms HeightSwitch.avg_bound
#print axioms HeightSwitch.Window.square
#print axioms HeightSwitch.radius_ge
#print axioms HeightSwitch.center_range
#print axioms HeightSwitch.arg_range
#print axioms HeightSwitch.geom_bounds
#print axioms HeightSwitch.deviation
#print axioms HeightSwitch.kernel_window
#print axioms HeightSwitch.pair_estimate
#print axioms HeightSwitch.offset_ge
#print axioms HeightSwitch.offset_cast
#print axioms HeightSwitch.block_sum
#print axioms HeightSwitch.block_avg
#print axioms HeightSwitch.sum_first
#print axioms HeightSwitch.sum_square
#print axioms HeightSwitch.moment
#print axioms HeightSwitch.sum_local
#print axioms HeightSwitch.block_estimate
#print axioms HeightSwitch.error_pos
#print axioms HeightSwitch.cost_sum
#print axioms HeightSwitch.bias_sum
#print axioms HeightSwitch.slope_sum
#print axioms HeightSwitch.base_sum
#print axioms HeightSwitch.model_sum
#print axioms HeightSwitch.scale_bounds
#print axioms HeightSwitch.scale_curv
#print axioms HeightSwitch.shift_formula
#print axioms HeightSwitch.comparison_expansion
#print axioms HeightSwitch.comparison_sign
#print axioms HeightSwitch.outside_error
#print axioms HeightSwitch.exp_eight
#print axioms HeightSwitch.exp_large
#print axioms HeightSwitch.two_bound
#print axioms HeightSwitch.tail_power
#print axioms HeightSwitch.three_tail
#print axioms HeightSwitch.base_general
#print axioms HeightSwitch.base_small
#print axioms HeightSwitch.scale_refined
#print axioms HeightSwitch.test_eq
#print axioms HeightSwitch.poly_bound
#print axioms HeightSwitch.test_bounds
#print axioms HeightSwitch.test_tail
#print axioms HeightSwitch.shift_range
#print axioms HeightSwitch.boundary_window
#print axioms HeightSwitch.near_iff
#print axioms HeightSwitch.reduction
#print axioms HeightSwitch.from_close
#print axioms HeightSwitch.wave_positive
#print axioms HeightSwitch.wave_zero
#print axioms HeightSwitch.wave_end
#print axioms HeightSwitch.rate_pos
#print axioms HeightSwitch.rate_lt
#print axioms HeightSwitch.wave_step
#print axioms HeightSwitch.W_reach
#print axioms HeightSwitch.W_upper
#print axioms HeightSwitch.W_lower
#print axioms HeightSwitch.W_return_upper
#print axioms HeightSwitch.W_growth
#print axioms HeightSwitch.eventually_win
#print axioms HeightSwitch.mode_unbounded
#print axioms HeightSwitch.stable_sign
#print axioms HeightSwitch.wide_boundary
#print axioms HeightSwitch.straddle
#print axioms HeightSwitch.stable_comparisons
#print axioms HeightSwitch.mode_straddles
#print axioms HeightSwitch.eventual_floor_bounds
#print axioms HeightSwitch.formula_cross
#print axioms HeightSwitch.mode_cross
#print axioms HeightSwitch.formula_dist
#print axioms HeightSwitch.forced_r
#print axioms HeightSwitch.circle_return
#print axioms HeightSwitch.square_return
#print axioms HeightSwitch.tiny_square
#print axioms HeightSwitch.square_grid
#print axioms HeightSwitch.signed_grid
#print axioms HeightSwitch.irrational_squares
#print axioms HeightSwitch.gap_hits
#print axioms HeightSwitch.forced_q
#print axioms HeightSwitch.exact_criterion
#print axioms HeightSwitch.loss2_step
#print axioms HeightSwitch.log_step2
#print axioms HeightSwitch.seventh
#print axioms HeightSwitch.ratio_sandwich
#print axioms HeightSwitch.loss2_cast
#print axioms HeightSwitch.exp_small_limit
#print axioms HeightSwitch.exp_ratio_limit
#print axioms HeightSwitch.bin_second
#print axioms HeightSwitch.kernel_second
#print axioms HeightSwitch.remainder_point
#print axioms HeightSwitch.fourth_remainder
#print axioms HeightSwitch.second_remainder
#print axioms HeightSwitch.tendsto_mid
#print axioms HeightSwitch.point_limit
#print axioms HeightSwitch.tilt_square_limit
#print axioms HeightSwitch.tendsto_zero_sq
#print axioms HeightSwitch.tilt_limit
#print axioms HeightSwitch.drift_limit
#print axioms HeightSwitch.offset_limit
#print axioms HeightSwitch.extra_limit
#print axioms HeightSwitch.pair_limit
#print axioms HeightSwitch.block_limit
#print axioms HeightSwitch.second_expansion
#print axioms HeightSwitch.exp_eight_up
#print axioms HeightSwitch.two_lower
#print axioms HeightSwitch.base_tail
#print axioms HeightSwitch.sharp_scale
#print axioms HeightSwitch.sharp_tests
#print axioms HeightSwitch.sharp_shift
#print axioms HeightSwitch.coeff_plain
#print axioms HeightSwitch.abs_monomial
#print axioms HeightSwitch.plain_bound
#print axioms HeightSwitch.block_plain
#print axioms HeightSwitch.shifted_bound
#print axioms HeightSwitch.eval_block_0
#print axioms HeightSwitch.bound_block_0
#print axioms HeightSwitch.eval_block_1
#print axioms HeightSwitch.bound_block_1
#print axioms HeightSwitch.eval_block_2
#print axioms HeightSwitch.bound_block_2
#print axioms HeightSwitch.correction_tail
#print axioms HeightSwitch.tail_actual
#print axioms HeightSwitch.correction_neg
#print axioms HeightSwitch.tau_pos
#print axioms HeightSwitch.focus_rows
#print axioms HeightSwitch.width_top
#print axioms HeightSwitch.focus_mem
#print axioms HeightSwitch.focus_zero
#print axioms HeightSwitch.focus_limit
#print axioms HeightSwitch.normalized_sign
#print axioms HeightSwitch.close_estimate
#print axioms HeightSwitch.near_close
#print axioms HeightSwitch.timely
#print axioms HeightSwitch.grid_facts
#print axioms HeightSwitch.previous_estimate
#print axioms HeightSwitch.rational_spacing
#print axioms HeightSwitch.rational_grid
#print axioms HeightSwitch.required_grid_gap
#print axioms HeightSwitch.eventual_switches
#print axioms HeightSwitch.all_large_columns
#print axioms HeightSwitch.eventually_unimodal
#print axioms HeightSwitch.between_rows
#print axioms HeightSwitch.guess_step
#print axioms HeightSwitch.guess_mono
#print axioms HeightSwitch.exceptions
#print axioms HeightSwitch.density_one
#print axioms HeightSwitch.fastB_cast
#print axioms HeightSwitch.double_diff
#print axioms HeightSwitch.unit_cast
#print axioms HeightSwitch.fastSum_eq
#print axioms HeightSwitch.strip_eq
#print axioms HeightSwitch.sign_exact
#print axioms HeightSwitch.exp_interval
#print axioms HeightSwitch.exp_close_bounds
#print axioms HeightSwitch.four_tail
#print axioms HeightSwitch.rel_exp
#print axioms HeightSwitch.base_tail3
#print axioms HeightSwitch.precise_scale
#print axioms HeightSwitch.tight_tests
#print axioms HeightSwitch.test_tail3
#print axioms HeightSwitch.precise_shift
#print axioms HeightSwitch.segment_spec
#print axioms HeightSwitch.checked_row
#print axioms HeightSwitch.quartic_pos
#print axioms HeightSwitch.descending_tail
#print axioms HeightSwitch.win_of_check
#print axioms HeightSwitch.tail_agrees
#print axioms HeightSwitch.first_segment
#print axioms HeightSwitch.second_segment
#print axioms HeightSwitch.verified_prefix
#print axioms HeightSwitch.prefix_comparison
#print axioms HeightSwitch.prefix_formula
#print axioms HeightSwitch.Bounds.S_pos
#print axioms HeightSwitch.Bounds.Fits.whole
#print axioms HeightSwitch.Bounds.Fits.add
#print axioms HeightSwitch.Bounds.Fits.neg
#print axioms HeightSwitch.Bounds.Fits.sub
#print axioms HeightSwitch.Bounds.down_le
#print axioms HeightSwitch.Bounds.le_up
#print axioms HeightSwitch.Bounds.Fits.div
#print axioms HeightSwitch.Bounds.mul_corners
#print axioms HeightSwitch.Bounds.Fits.mul
#print axioms HeightSwitch.Bounds.compute_fits
#print axioms HeightSwitch.Bounds.valid_three
#print axioms HeightSwitch.Bounds.bounds_three
#print axioms HeightSwitch.Bounds.scale_fits
#print axioms HeightSwitch.Bounds.x_fits
#print axioms HeightSwitch.Bounds.w_fits
#print axioms HeightSwitch.Bounds.rem_fits
#print axioms HeightSwitch.Bounds.err_fits
#print axioms HeightSwitch.Bounds.mult_fits
#print axioms HeightSwitch.Bounds.valid.safe_at
#print axioms HeightSwitch.Bounds.box_approx
#print axioms HeightSwitch.jet_bound
#print axioms HeightSwitch.exp_jet
#print axioms HeightSwitch.cosh_jet
#print axioms HeightSwitch.sinh_jet
#print axioms HeightSwitch.expo_split
#print axioms HeightSwitch.quart_split
#print axioms HeightSwitch.mean_exp
#print axioms HeightSwitch.cosh_expand
#print axioms HeightSwitch.sinh_expand
#print axioms HeightSwitch.exp_expand
#print axioms HeightSwitch.inside_expand
#print axioms HeightSwitch.outer_expand
#print axioms HeightSwitch.localX_eq
#print axioms HeightSwitch.sample_pair
#print axioms HeightSwitch.small_log
#print axioms HeightSwitch.seventh_tight
#print axioms HeightSwitch.ratio_refined
#print axioms HeightSwitch.ratio_pair
#print axioms HeightSwitch.Sharp.arg
#print axioms HeightSwitch.quart_nonneg
#print axioms HeightSwitch.ratio_weight
#print axioms HeightSwitch.real_pair_sandwich
#print axioms HeightSwitch.fit_sandwich
#print axioms HeightSwitch.scaled_sample
#print axioms HeightSwitch.paired_box
#print axioms HeightSwitch.piece_fits
#print axioms HeightSwitch.measured_eq
#print axioms HeightSwitch.head_fits
#print axioms HeightSwitch.Sharp.weight
#print axioms HeightSwitch.sharp_kernel_window
#print axioms HeightSwitch.sharp_pair_estimate
#print axioms HeightSwitch.sharp_block_estimate
#print axioms HeightSwitch.sharpCost_eq
#print axioms HeightSwitch.sharp_tail
#print axioms HeightSwitch.measured_tail
#print axioms HeightSwitch.measured_sum
#print axioms HeightSwitch.effective_tail
#print axioms HeightSwitch.slope_term_bound
#print axioms HeightSwitch.slope_scale_bound
#print axioms HeightSwitch.fit_bounds
#print axioms HeightSwitch.adjustment_bounds
#print axioms HeightSwitch.switch_estimates
#print axioms HeightSwitch.sign_arithmetic
#print axioms HeightSwitch.observed_sign
#print axioms HeightSwitch.switch_signs
#print axioms HeightSwitch.all_timely
#print axioms HeightSwitch.extra_certificate
#print axioms HeightSwitch.two_before
#print axioms HeightSwitch.column_bounds
#print axioms HeightSwitch.unimodal
#print axioms HeightSwitch.all_rows
#print axioms HeightSwitch.rational_repeat
#print axioms HeightSwitch.exact_residual
#print axioms HeightSwitch.forced_prediction
#print axioms HeightSwitch.law_iff_switches
#print axioms HeightSwitch.before_boundary
#print axioms HeightSwitch.late_iff
#print axioms HeightSwitch.late_bounds
#print axioms HeightSwitch.law_iff_late
#print axioms HeightSwitch.effective_reduction
#print axioms HeightSwitch.of_grid_bound
#print axioms HeightSwitch.Lattice.powers_ok
#print axioms HeightSwitch.Lattice.series_ok
#print axioms HeightSwitch.Lattice.series_accuracy
#print axioms HeightSwitch.Lattice.ev_ok
#print axioms HeightSwitch.Lattice.ev_power
#print axioms HeightSwitch.Lattice.baseB_ok
#print axioms HeightSwitch.Lattice.testB_ok
#print axioms HeightSwitch.Lattice.first_ok
#print axioms HeightSwitch.Lattice.sign_cert
#print axioms HeightSwitch.Lattice.far_terms
#print axioms HeightSwitch.Lattice.far_fit
#print axioms HeightSwitch.Lattice.base_eval
#print axioms HeightSwitch.Lattice.test_eval
#print axioms HeightSwitch.Lattice.neg_of_cert
#print axioms HeightSwitch.Lattice.pos_of_cert
#print axioms HeightSwitch.Lattice.val_ok
#print axioms HeightSwitch.Lattice.val_s
#print axioms HeightSwitch.Lattice.val_q
#print axioms HeightSwitch.Lattice.fine_bounds
#print axioms HeightSwitch.Lattice.clearRun_spec
#print axioms HeightSwitch.Lattice.excluded
#print axioms HeightSwitch.Lattice.band_impossible
#print axioms HeightSwitch.Lattice.mul_interval
#print axioms HeightSwitch.Lattice.threat_impossible
#print axioms HeightSwitch.Lattice.scan_safe
#print axioms HeightSwitch.Lattice.threat_of_small
#print axioms HeightSwitch.Lattice.grid_prefix
#print axioms HeightSwitch.Lattice.known_prefix
#print axioms HeightSwitch.Lattice.long_prefix
#print axioms HeightSwitch.Lattice.covered
#print axioms HeightSwitch.Lattice.certified_200
#print axioms HeightSwitch.Lattice.unbounded_test
#print axioms HeightSwitch.Threshold.tail13
#print axioms HeightSwitch.Threshold.measured13
#print axioms HeightSwitch.Threshold.effective13
#print axioms HeightSwitch.Threshold.audit_ok
#print axioms HeightSwitch.Threshold.tested_ok
#print axioms HeightSwitch.Threshold.sumB_ok
#print axioms HeightSwitch.Threshold.fine_power
#print axioms HeightSwitch.Threshold.precise_piece
#print axioms HeightSwitch.Threshold.double_eq
#print axioms HeightSwitch.Threshold.total_fit
#print axioms HeightSwitch.Threshold.slope_fit
#print axioms HeightSwitch.Threshold.close_input
#print axioms HeightSwitch.Threshold.cutoff_fit
#print axioms HeightSwitch.Threshold.threshold_fit
#print axioms HeightSwitch.Threshold.sign_cut
#print axioms HeightSwitch.Threshold.edge_bounds
#print axioms HeightSwitch.Threshold.sharp_late
#print axioms HeightSwitch.Threshold.with_cutoff
#print axioms HeightSwitch.Threshold.width_cutoff
#print axioms HeightSwitch.Threshold.tight_cert
#print axioms HeightSwitch.Threshold.exact_test
#print axioms HeightSwitch.Threshold.sufficient_gap
#print axioms HeightSwitch.Isolation.residual_small
#print axioms HeightSwitch.Isolation.triangle
#print axioms HeightSwitch.Isolation.rational_cert
#print axioms HeightSwitch.Isolation.rational_est
#print axioms HeightSwitch.Isolation.separated
#print axioms HeightSwitch.Isolation.isolated
#print axioms HeightSwitch.Isolation.irr_sep
#print axioms HeightSwitch.Isolation.sparse_all
#print axioms HeightSwitch.Isolation.miss_position
#print axioms HeightSwitch.Isolation.sort_three
#print axioms HeightSwitch.Isolation.sparse_card
#print axioms HeightSwitch.Isolation.sparse_misses
#print axioms HeightSwitch.Isolation.sparse_estimate
#print axioms HeightSwitch.Isolation.uniform_exceptions
#print axioms HeightSwitch.Isolation.negligible
#print axioms HeightSwitch.Records.record_exists
#print axioms HeightSwitch.Records.class_forced
#print axioms HeightSwitch.Records.record_coprime
#print axioms HeightSwitch.Records.unique_class
#print axioms HeightSwitch.Records.check_star
#print axioms HeightSwitch.Records.star_est
#print axioms HeightSwitch.Records.record_large
#print axioms HeightSwitch.Records.candidate_exists
#print axioms HeightSwitch.Records.record_criterion
#print axioms HeightSwitch.Records.record_opposite
#print axioms HeightSwitch.Records.records_double
#print axioms HeightSwitch.Records.determinant_ne
#print axioms HeightSwitch.Records.candidate_span
#print axioms HeightSwitch.Records.candidate_unique
#print axioms HeightSwitch.Records.later_record
#print axioms HeightSwitch.Records.finite_step
#print axioms HeightSwitch.Records.sparse_criterion
#print axioms HeightSwitch.Records.rootClass_spec
#print axioms HeightSwitch.Records.candidate_mod
#print axioms HeightSwitch.Records.candidate_index
#print axioms HeightSwitch.Records.final_criterion
#print axioms HeightSwitch.Records.by_records
#print axioms HeightSwitch.Records.first_best
#print axioms HeightSwitch.Records.best_step
#print axioms HeightSwitch.Records.best_convergent
#print axioms HeightSwitch.Records.record_convergent
#print axioms HeightSwitch.Records.convergent_criterion
#print axioms HeightSwitch.Records.sufficient_nonsquare
#print axioms HeightSwitch.empirical_shift_fails
#print axioms HeightSwitch.empirical_example
#print axioms HeightSwitch.law_through_200
#print axioms HeightSwitch.law_iff_test
#print axioms HeightSwitch.Endpoints.Cap.same
#print axioms HeightSwitch.Endpoints.Cap.whole
#print axioms HeightSwitch.Endpoints.Cap.enlarge
#print axioms HeightSwitch.Endpoints.Cap.neg
#print axioms HeightSwitch.Endpoints.Cap.add
#print axioms HeightSwitch.Endpoints.Cap.sub
#print axioms HeightSwitch.Endpoints.Cap.mul
#print axioms HeightSwitch.Endpoints.Cap.div
#print axioms HeightSwitch.Endpoints.computation
#print axioms HeightSwitch.Endpoints.parameters
#print axioms HeightSwitch.Endpoints.pair_bound
#print axioms HeightSwitch.Endpoints.sample_bound
#print axioms HeightSwitch.Endpoints.far_pair
#print axioms HeightSwitch.Endpoints.pair_est
#print axioms HeightSwitch.Endpoints.block_est
#print axioms HeightSwitch.Endpoints.poly_exp
#print axioms HeightSwitch.Endpoints.gaussian
#print axioms HeightSwitch.Endpoints.summand
#print axioms HeightSwitch.Endpoints.Xpos
#print axioms HeightSwitch.Endpoints.Xmono
#print axioms HeightSwitch.Endpoints.point
#print axioms HeightSwitch.Endpoints.approx_block
#print axioms HeightSwitch.Endpoints.has_adjust
#print axioms HeightSwitch.Endpoints.variation
#print axioms HeightSwitch.Endpoints.class_eq
#print axioms HeightSwitch.Endpoints.affine
#print axioms HeightSwitch.Endpoints.gap_div
#print axioms HeightSwitch.Endpoints.gap_prod
#print axioms HeightSwitch.Endpoints.square_gap
#print axioms HeightSwitch.Endpoints.interp
#print axioms HeightSwitch.Endpoints.gain
#print axioms HeightSwitch.Endpoints.test_iff
#print axioms HeightSwitch.Endpoints.propagate
#print axioms HeightSwitch.Endpoints.interior
#print axioms HeightSwitch.Endpoints.law_iff_h2
#print axioms HeightSwitch.Endpoints.at_most_two
#print axioms HeightSwitch.Endpoints.all_of_extremes
#print axioms HeightSwitch.Endpoints.h2_iff_extremes
#print axioms HeightSwitch.Endpoints.h2_iff_two_per_convergent
#print axioms HeightSwitch.Discrete.sign_cast
#print axioms HeightSwitch.Discrete.V_cast
#print axioms HeightSwitch.Discrete.V_sign
#print axioms HeightSwitch.Discrete.c_pos
#print axioms HeightSwitch.Discrete.V_approx
#print axioms HeightSwitch.Discrete.second_prev
#print axioms HeightSwitch.Discrete.cross_exists
#print axioms HeightSwitch.Discrete.cross_region
#print axioms HeightSwitch.Discrete.cross_coarse
#print axioms HeightSwitch.Discrete.cross_est
#print axioms HeightSwitch.Discrete.interp_zero
#print axioms HeightSwitch.Discrete.sample_est
#print axioms HeightSwitch.Discrete.stretch_ge
#print axioms HeightSwitch.Discrete.stretch_X
#print axioms HeightSwitch.Discrete.samples
#print axioms HeightSwitch.Discrete.test_real
#print axioms HeightSwitch.Discrete.upper_iff
#print axioms HeightSwitch.Discrete.test_of_law
#print axioms HeightSwitch.Discrete.extrapolate
#print axioms HeightSwitch.Discrete.h2_iff_arithmetic
#print axioms HeightSwitch.Discrete.exp_scale
#print axioms HeightSwitch.Discrete.close_iff
#print axioms HeightSwitch.Discrete.residual_eq
#print axioms HeightSwitch.Discrete.win_negative
#print axioms HeightSwitch.Discrete.narrow
#print axioms HeightSwitch.Discrete.early_close
#print axioms HeightSwitch.Discrete.close_range
#print axioms HeightSwitch.Discrete.strip_det
#print axioms HeightSwitch.Discrete.line
#print axioms HeightSwitch.Discrete.line_safe
#print axioms HeightSwitch.Discrete.unique_cross
#print axioms HeightSwitch.Discrete.cross_bound
#print axioms HeightSwitch.Discrete.lift_test
#print axioms HeightSwitch.Discrete.in_block
#print axioms HeightSwitch.Discrete.same_block
#print axioms HeightSwitch.Discrete.two_targets
#print axioms HeightSwitch.Discrete.block_safe
#print axioms HeightSwitch.Discrete.h2_iff_endpoint_tests
#print axioms HeightSwitch.Extend.S_pos
#print axioms HeightSwitch.Extend.Fits.whole
#print axioms HeightSwitch.Extend.Fits.add
#print axioms HeightSwitch.Extend.Fits.neg
#print axioms HeightSwitch.Extend.Fits.sub
#print axioms HeightSwitch.Extend.down_le
#print axioms HeightSwitch.Extend.le_up
#print axioms HeightSwitch.Extend.Fits.div
#print axioms HeightSwitch.Extend.mul_corners
#print axioms HeightSwitch.Extend.Fits.mul
#print axioms HeightSwitch.Extend.powers_ok
#print axioms HeightSwitch.Extend.series_ok
#print axioms HeightSwitch.Extend.series_accuracy
#print axioms HeightSwitch.Extend.ev_ok
#print axioms HeightSwitch.Extend.ev_power
#print axioms HeightSwitch.Extend.baseB_ok
#print axioms HeightSwitch.Extend.testB_ok
#print axioms HeightSwitch.Extend.first_ok
#print axioms HeightSwitch.Extend.far_terms
#print axioms HeightSwitch.Extend.far_fit
#print axioms HeightSwitch.Extend.base_eval
#print axioms HeightSwitch.Extend.test_eval
#print axioms HeightSwitch.Extend.neg_of_cert
#print axioms HeightSwitch.Extend.pos_of_cert
#print axioms HeightSwitch.Extend.val_ok
#print axioms HeightSwitch.Extend.val_s
#print axioms HeightSwitch.Extend.val_q
#print axioms HeightSwitch.Extend.fine_bounds
#print axioms HeightSwitch.Extend.band_impossible
#print axioms HeightSwitch.Extend.threat_impossible
#print axioms HeightSwitch.Extend.scan_safe
#print axioms HeightSwitch.Extend.grid_prefix
#print axioms HeightSwitch.Extend.known_prefix
#print axioms HeightSwitch.Extend.long_prefix
#print axioms HeightSwitch.Extend.certify
#print axioms HeightSwitch.Extend.Big.valid
#print axioms HeightSwitch.Extend.Fast.square_bit
#print axioms HeightSwitch.Extend.Fast.square_masks
#print axioms HeightSwitch.Extend.Fast.clearRun_spec
#print axioms HeightSwitch.Extend.Fast.excluded
#print axioms HeightSwitch.Extend.Fast.band_impossible
#print axioms HeightSwitch.Extend.Fast.threat_impossible
#print axioms HeightSwitch.Extend.Fast.scan_safe
#print axioms HeightSwitch.Extend.Fast.grid_prefix
#print axioms HeightSwitch.Extend.Fast.known_prefix
#print axioms HeightSwitch.Extend.Fast.long_prefix
#print axioms HeightSwitch.Extend.Fast.certify
#print axioms HeightSwitch.Extend.Fast.covered
#print axioms HeightSwitch.Extend.Fast.certified_1000
#print axioms HeightSwitch.Extend.Fast.h2_through_1000
#print axioms HeightSwitch.Runs.miss_small
#print axioms HeightSwitch.Runs.numeric
#print axioms HeightSwitch.Runs.det_eq
#print axioms HeightSwitch.Runs.triple
#print axioms HeightSwitch.Runs.four
#print axioms HeightSwitch.Runs.extend_line
#print axioms HeightSwitch.Runs.linear_impossible
#print axioms HeightSwitch.Runs.empty_interval
#print axioms HeightSwitch.Runs.exact_intervals
#print axioms HeightSwitch.Periods.translate
#print axioms HeightSwitch.Periods.compose
#print axioms HeightSwitch.Periods.vadd
#print axioms HeightSwitch.Periods.vsub
#print axioms HeightSwitch.Periods.relax
#print axioms HeightSwitch.Periods.lift_orbit
#print axioms HeightSwitch.Periods.signed_fiber
#print axioms HeightSwitch.Periods.simultaneous
#print axioms HeightSwitch.Periods.rounded
#print axioms HeightSwitch.Periods.buffer
#print axioms HeightSwitch.Periods.drift_bounds
#print axioms HeightSwitch.Periods.drift_eq
#print axioms HeightSwitch.Periods.repeats_of_law
#print axioms HeightSwitch.Periods.uniform_square
#print axioms HeightSwitch.Periods.uniform_return
#print axioms HeightSwitch.Periods.parity_of_repeats
#print axioms HeightSwitch.Periods.upper_gap
#print axioms HeightSwitch.Periods.parity_upper
#print axioms HeightSwitch.Periods.h2_iff_parity
#print axioms HeightSwitch.Periods.h2_iff_repeats
#print axioms HeightSwitch.Weyl.E_norm
#print axioms HeightSwitch.Weyl.E_add
#print axioms HeightSwitch.Weyl.E_mul
#print axioms HeightSwitch.Weyl.E_zero
#print axioms HeightSwitch.Weyl.E_int
#print axioms HeightSwitch.Weyl.E_ne
#print axioms HeightSwitch.Weyl.E_conj
#print axioms HeightSwitch.Weyl.E_geom
#print axioms HeightSwitch.Weyl.E_sin
#print axioms HeightSwitch.Weyl.E_dist
#print axioms HeightSwitch.Weyl.geom_control
#print axioms HeightSwitch.Weyl.energy
#print axioms HeightSwitch.Weyl.period_sum
#print axioms HeightSwitch.Weyl.shift_energy
#print axioms HeightSwitch.Weyl.shift_reindex
#print axioms HeightSwitch.Weyl.gauss_bound
#print axioms HeightSwitch.Weyl.fejer_bound
#print axioms HeightSwitch.Weyl.square_target
#print axioms HeightSwitch.Weyl.in_farey
#print axioms HeightSwitch.Weyl.separated
#print axioms HeightSwitch.Weyl.short_arc
#print axioms HeightSwitch.Periods.offset_of_square
#print axioms HeightSwitch.Periods.offset_period
#print axioms HeightSwitch.Periods.irrational_offset
#print axioms HeightSwitch.Periods.find_offset
#print axioms HeightSwitch.Periods.offset_shift
#print axioms HeightSwitch.Periods.fine_gap
#print axioms HeightSwitch.Periods.strict_lower
#print axioms HeightSwitch.Periods.lock_parity
#print axioms HeightSwitch.Periods.same_cross
#print axioms HeightSwitch.Periods.pattern_of_shift
#print axioms HeightSwitch.Periods.pattern_of_correct
#print axioms HeightSwitch.Periods.long_patterns
#print axioms HeightSwitch.Periods.long_parity
#print axioms HeightSwitch.Descent.frac_range
#print axioms HeightSwitch.Descent.frac_eq
#print axioms HeightSwitch.Descent.same_rem
#print axioms HeightSwitch.Descent.small_table
#print axioms HeightSwitch.Descent.small
#print axioms HeightSwitch.Descent.level_grid
#print axioms HeightSwitch.Descent.inherit_late
#print axioms HeightSwitch.Descent.inherit_rem
#print axioms HeightSwitch.Descent.prefix_level
#print axioms HeightSwitch.Descent.h2_iff_minima
#print axioms HeightSwitch.Descent.half_period
#print axioms HeightSwitch.Descent.finite_rational
#print axioms HeightSwitch.Rapid.S_pos
#print axioms HeightSwitch.Rapid.Fits.whole
#print axioms HeightSwitch.Rapid.Fits.add
#print axioms HeightSwitch.Rapid.Fits.neg
#print axioms HeightSwitch.Rapid.Fits.sub
#print axioms HeightSwitch.Rapid.down_le
#print axioms HeightSwitch.Rapid.le_up
#print axioms HeightSwitch.Rapid.Fits.div
#print axioms HeightSwitch.Rapid.mul_corners
#print axioms HeightSwitch.Rapid.Fits.mul
#print axioms HeightSwitch.Rapid.powers_ok
#print axioms HeightSwitch.Rapid.series_ok
#print axioms HeightSwitch.Rapid.ladder_ok
#print axioms HeightSwitch.Rapid.series_accuracy
#print axioms HeightSwitch.Rapid.ev_ok
#print axioms HeightSwitch.Rapid.ev_power
#print axioms HeightSwitch.Rapid.baseB_ok
#print axioms HeightSwitch.Rapid.testB_ok
#print axioms HeightSwitch.Rapid.first_ok
#print axioms HeightSwitch.Rapid.far_terms
#print axioms HeightSwitch.Rapid.far_fit
#print axioms HeightSwitch.Rapid.base_eval
#print axioms HeightSwitch.Rapid.test_eval
#print axioms HeightSwitch.Rapid.neg_of_cert
#print axioms HeightSwitch.Rapid.pos_of_cert
#print axioms HeightSwitch.Rapid.val_ok
#print axioms HeightSwitch.Rapid.val_s
#print axioms HeightSwitch.Rapid.val_q
#print axioms HeightSwitch.Rapid.fine_bounds
#print axioms HeightSwitch.Rapid.High.valid
#print axioms HeightSwitch.Rapid.Fast.square_bit
#print axioms HeightSwitch.Rapid.Fast.square_masks
#print axioms HeightSwitch.Rapid.Fast.clearRun_spec
#print axioms HeightSwitch.Rapid.Fast.excluded
#print axioms HeightSwitch.Rapid.Fast.band_impossible
#print axioms HeightSwitch.Rapid.Fast.threat_impossible
#print axioms HeightSwitch.Rapid.Fast.scan_safe
#print axioms HeightSwitch.Rapid.Fast.start
#print axioms HeightSwitch.Rapid.Fast.more
#print axioms HeightSwitch.Rapid.Fast.grid_prefix
#print axioms HeightSwitch.Rapid.Fast.known_prefix
#print axioms HeightSwitch.Rapid.Fast.long_prefix
#print axioms HeightSwitch.Rapid.Fast.certify
#print axioms HeightSwitch.Rapid.Fast.far
#print axioms HeightSwitch.Rapid.Fast.pass1000
#print axioms HeightSwitch.Rapid.Fast.pass2000
#print axioms HeightSwitch.Rapid.Fast.pass3000
#print axioms HeightSwitch.Rapid.Fast.pass4000
#print axioms HeightSwitch.Rapid.Fast.pass5000
#print axioms HeightSwitch.Rapid.Fast.pass6000
#print axioms HeightSwitch.Rapid.Fast.pass7000
#print axioms HeightSwitch.Rapid.Fast.pass8000
#print axioms HeightSwitch.Rapid.Fast.pass9000
#print axioms HeightSwitch.Rapid.Fast.pass10000
#print axioms HeightSwitch.Rapid.Fast.pass11000
#print axioms HeightSwitch.Rapid.Fast.pass12000
#print axioms HeightSwitch.Rapid.Fast.pass13000
#print axioms HeightSwitch.Rapid.Fast.pass14000
#print axioms HeightSwitch.Rapid.Fast.pass15000
#print axioms HeightSwitch.Rapid.Fast.pass16000
#print axioms HeightSwitch.Rapid.Fast.pass17000
#print axioms HeightSwitch.Rapid.Fast.pass18000
#print axioms HeightSwitch.Rapid.Fast.pass19295
#print axioms HeightSwitch.Rapid.Fast.certified_10000
#print axioms HeightSwitch.Rapid.Fast.h2_through_10000
#print axioms HeightSwitch.Tail.event_open
#print axioms HeightSwitch.Tail.reach
#print axioms HeightSwitch.Tail.arbitrarily_close
#print axioms HeightSwitch.Tail.shift_cont
#print axioms HeightSwitch.Tail.offset_cont
#print axioms HeightSwitch.Tail.offset_eq
#print axioms HeightSwitch.Tail.tiny_dense
#print axioms HeightSwitch.Tail.smooth_G
#print axioms HeightSwitch.Tail.smooth_f
#print axioms HeightSwitch.Tail.cell_width
#print axioms HeightSwitch.Tail.cell_volume
#print axioms HeightSwitch.Tail.block_volume
#print axioms HeightSwitch.Tail.square_tends
#print axioms HeightSwitch.Tail.few_blocks
#print axioms HeightSwitch.Tail.witness
#print axioms HeightSwitch.Tail.almost_all
#print axioms HeightSwitch.Last.certificate
#print axioms HeightSwitch.Last.den_error
#print axioms HeightSwitch.Last.lower
#print axioms HeightSwitch.Last.monotone_class
#print axioms HeightSwitch.Last.restricted
#print axioms HeightSwitch.Last.criterion
#print axioms HeightSwitch.Last.final_test
#print axioms HeightSwitch.Root.compare
#print axioms HeightSwitch.Root.tiny_table
#print axioms HeightSwitch.Root.tiny_safe
#print axioms HeightSwitch.Root.previous_mul
#print axioms HeightSwitch.Root.lower_rad
#print axioms HeightSwitch.Root.cutoff_pos
#print axioms HeightSwitch.Root.upper_rad
#print axioms HeightSwitch.Root.U_ge
#print axioms HeightSwitch.Root.sandwich
#print axioms HeightSwitch.Root.U_eq
#print axioms HeightSwitch.Root.U_width
#print axioms HeightSwitch.Root.radical_gap
#print axioms HeightSwitch.Root.near_formula
#print axioms HeightSwitch.Root.uniform_bracket
#print axioms HeightSwitch.Root.reference_error
#print axioms HeightSwitch.Root.center_bounds
#print axioms HeightSwitch.Root.refine_test
#print axioms HeightSwitch.Root.low_bounds
#print axioms HeightSwitch.Root.high_bounds
#print axioms HeightSwitch.Root.big_X
#print axioms HeightSwitch.Root.lower_tight
#print axioms HeightSwitch.Root.upper_tight
#print axioms HeightSwitch.Root.tight_sandwich
#print axioms HeightSwitch.Root.tight_gap
#print axioms HeightSwitch.Root.first_spacing
#print axioms HeightSwitch.Root.first_spaced
#print axioms HeightSwitch.Root.survivor_pass
#print axioms HeightSwitch.Root.root_test
#print axioms HeightSwitch.Secant.slope_cast
#print axioms HeightSwitch.Secant.below_iff
#print axioms HeightSwitch.Secant.recover
#print axioms HeightSwitch.Secant.upper_iff_h2
#print axioms HeightSwitch.Secant.near
#print axioms HeightSwitch.Secant.chain
#print axioms HeightSwitch.Secant.h2_iff_extend
#print axioms HeightSwitch.Rapid.Fast.band0
#print axioms HeightSwitch.Rapid.Fast.band18
