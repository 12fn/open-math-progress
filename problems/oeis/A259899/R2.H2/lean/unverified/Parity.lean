import Echo
import Dyadic
namespace HeightSwitch.Periods
open Filter Topology OMA.S_oeis_a259899 Discrete Endpoints
noncomputable section

lemma uniform_square (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, ∀ v : ℝ, ∃ q : ℕ, N ≤ q ∧ q ≤ B ∧ ∃ z : ℤ, |(q:ℝ)^2*v-z| < δ := by
  by_contra! hf
  choose v hv using hf
  have hr (n : ℕ) : Int.fract (v n) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq hr
  obtain ⟨q,hq,z,hz⟩ := tiny_square x N hd
  have ht := ((hx.const_mul ((q:ℝ)^2)).sub_const (z:ℝ)).abs
  obtain ⟨i,hi,hi'⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop q)).and
    (ht.eventually (gt_mem_nhds hz))).exists
  apply (hv (φ i) q hq hi (z+(q:ℤ)^2*⌊v (φ i)⌋)).not_gt
  change |(q:ℝ)^2*Int.fract (v (φ i))-z| < δ at hi'
  unfold Int.fract at hi'
  push_cast
  convert! hi' using 2
  ring

lemma uniform_return (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, ∀ u v : ℝ, ∃ j : ℕ, N ≤ j ∧ j ≤ B ∧
      ∃ z : ℤ, |u*j+v*(j:ℝ)^2-z| < δ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2/δ)
  have hM' : (0:ℝ) < M := lt_trans (by positivity) hM
  obtain ⟨B,hB⟩ := uniform_square N (show 0 < δ/2/(M:ℝ)^2 by positivity)
  refine ⟨M*B,?_⟩
  intro u v
  obtain ⟨q,hq,hq',z,hz⟩ := hB v
  obtain ⟨k,hk,hk',he⟩ := Real.exists_nat_abs_mul_sub_round_le (u*q)
    (show 0 < M by exact_mod_cast hM')
  refine ⟨k*q,hq.trans (Nat.le_mul_of_pos_left q hk),Nat.mul_le_mul hk' hq',
    round (k*(u*q))+(k:ℤ)^2*z,?_⟩
  have hg : 1/((M:ℝ)+1) < δ/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hd).mp hM,hd]
  have hj : |(k:ℝ)^2*((q:ℝ)^2*v-z)| < δ/2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (by positivity : 0 < (M:ℝ)^2)).mp hz)
    rw [mul_comm]
    gcongr
  push_cast
  rw [show u*((k:ℝ)*q)+v*(k*q:ℝ)^2-((round ((k:ℝ)*(u*q)):ℝ)+k^2*(z:ℝ)) =
      ((k:ℝ)*(u*q)-round ((k:ℝ)*(u*q)))+(k:ℝ)^2*((q:ℝ)^2*v-z) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith only [he,hg,hj])

def ParityRecurrence : Prop :=
  ∀ h n : ℕ, 1000 ≤ h → Cross h n → ∀ B : ℕ, ∃ t : ℕ, 1 ≤ t ∧
    ∀ j m : ℕ, j ≤ B → Cross (h+j*t) m → m%2 = n%2

theorem parity_of_repeats (hr : Repeats) : ParityRecurrence := by
  intro h n hh hc B
  obtain ⟨t,ht,a,b,he⟩ := hr (h+2*B) 1
  refine ⟨2*t,by omega,?_⟩
  intro j m hj hm
  rw [show j*(2*t) = 2*j*t by ring] at hm
  have hf := he h (2*j) n m (by omega) (by omega) (by omega) hc hm
  unfold step at hf
  push_cast at hf
  have heq : (m:ℤ) = n + 2*(2*(h+2)*j*a+2*j^2*b) := by rw [hf]; ring
  omega

variable {K : ℝ} {h n : ℕ}

lemma upper_gap (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) :
    (x (K^2) h - ((n:ℝ)+1))*X h ≤ 0.18 := by
  rcases le_or_gt (x (K^2) h) ((n:ℝ)+1) with he|he
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (Xpos h).le).trans (by norm_num)
  exact (le_div_iff₀ (Xpos _)).mp (close_range hk hm hh (early_close hk hm hh hc he)).2

lemma parity_upper (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : ParityRecurrence) (hh : 1000 ≤ h) (hc : Cross h n) :
    x (K^2) h ≤ (n:ℝ)+1 := by
  by_contra! hf
  let δ := x (K^2) h - ((n:ℝ)+1)
  have hd : 0 < δ := sub_pos.mpr hf
  have hd' : δ ≤ 0.18 := by
    have hx : 1 ≤ X h := by unfold X; nlinarith [Nat.cast_nonneg (α := ℝ) h]
    exact (le_mul_of_one_le_right hd.le hx).trans (upper_gap hk hm hh hc)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  obtain ⟨B,hB⟩ := uniform_return N (show 0 < δ/8 by positivity)
  obtain ⟨t,ht,he⟩ := hr h n hh hc B
  obtain ⟨j,hj,hj',z,hz⟩ := hB (((h:ℝ)+2)*t/(K^2)) ((t:ℝ)^2/(2*K^2))
  obtain ⟨m,hc'⟩ := cross_exists hk hm (show 100 < h+j*t by omega)
  have hpar := he j m hj' hc'
  have hx : (N:ℝ) ≤ X (h+j*t) := by
    have hj'' : (N:ℝ) ≤ (h+j*t:ℕ) := by
      exact_mod_cast (hj.trans ((Nat.le_mul_of_pos_right j ht).trans (by omega)))
    unfold X
    nlinarith
  have hδ : 1 < X (h+j*t)*δ := (div_lt_iff₀ hd).mp (hN.trans_le hx)
  have hp : x (K^2) (h+j*t)-((m:ℝ)+1) < δ/2 := by
    apply lt_of_mul_lt_mul_right _ (Xpos (h+j*t)).le
    linarith only [hδ,upper_gap hk hm (by omega) hc']
  have hq := (abs_le.mp (cross_coarse hk hm (by omega) hc')).1
  have hu : |x (K^2) (h+j*t)-x (K^2) h-2*z| < δ/4 := by
    rw [show x (K^2) (h+j*t)-x (K^2) h-2*z =
      2*((((h:ℝ)+2)*t/K^2)*j+((t:ℝ)^2/(2*K^2))*(j:ℝ)^2-z) by
        unfold x X; push_cast; field_simp; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hz]
  rw [abs_lt] at hu
  have hi : (n:ℤ)+2*z < m := by
    have hi' : (n:ℝ)+2*z < m := by unfold δ at *; linarith only [hp,hu.1,hd]
    exact_mod_cast hi'
  have hl : (m:ℤ) < (n:ℤ)+2*z+2 := by
    have hl' : (m:ℝ) < (n:ℝ)+2*z+2 := by unfold δ at *; linarith only [hq,hu.2,hd']
    exact_mod_cast hl'
  omega

theorem h2_iff_parity : OMA.R_oeis_a259899_R2.H2 ↔ ParityRecurrence := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  rw [← law_iff_h2]
  constructor
  · exact fun hl => parity_of_repeats (repeats_of_law hk hm hl)
  · intro hr
    apply (law_iff_late hk hm).mpr
    intro h hh
    rcases le_or_gt 1000 h with hh'|hh'
    · obtain ⟨n,hc⟩ := cross_exists hk hm hh
      have hb := (upper_iff hk h n).mp (parity_upper hk hm hr hh' hc)
      have hv := (before_boundary hk hm hh).2
      have he := cross_region hk hm hh hc
      have hprev : previous (K^2) h = n := by unfold SwitchRow at he; omega
      unfold lateTest
      rw [hprev]
      exact hc.2.1
    · apply (late_bounds hk hm hh).2
      exact Lattice.grid_prefix hk hm h hh ((by omega : h+2 ≤ 18*10^99).trans_lt Lattice.covered)

theorem h2_iff_repeats : OMA.R_oeis_a259899_R2.H2 ↔ Repeats := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  exact ⟨fun h => repeats_of_law hk hm (law_iff_h2.mpr h),
    fun h => h2_iff_parity.mpr (parity_of_repeats h)⟩

end
end HeightSwitch.Periods
