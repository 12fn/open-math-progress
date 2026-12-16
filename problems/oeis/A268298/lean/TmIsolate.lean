import TmCluster
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_y_bound {ι : Type} [Fintype ι] (s : TmSystem ι) {j : ι}
    (ha : 0<s.a j) {u : ℝ} (hu : 0<u) :
    ∀ᶠ i in atTop, ∀ ℓ : ℕ, (s.q i:ℝ)/u<ℓ → s.y j i<ℓ^2 := by
  have hi := tm_y s ha
  unfold TmLim at hi
  filter_upwards [hi.eventually (gt_mem_nhds (show 1/s.a j<1/s.a j+1 by linarith)),
    s.top.eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((1/s.a j+1)*u^2)))] with i h1 h2 ℓ hl
  have hq := s.pos i
  have hq' : (0:ℝ)<s.q i := by positivity
  have h3 : (s.y j i:ℝ)<((s.q i:ℝ)/u)^2 := by
    rw [div_lt_iff₀ hq'] at h1
    rw [div_pow,lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hu),mul_lt_mul_of_pos_right h2 hq']
  exact_mod_cast h3.trans (pow_lt_pow_left₀ hl (by positivity) (by decide : (2:ℕ)≠0))

lemma tm_cluster_ratio {ι : Type} [Fintype ι] (s : TmSystem ι) {j : ι}
    (ha : 0<s.a j) (hb : s.a j<1) (R : Finset ι)
    (hR : ∀ k ∈ R, s.a k=s.a j) :
    TmRatio s.q (fun i => ∑ k ∈ R, s.W k i)
      (fun i => ((s.y j i).choose (s.x j i-1):ℤ)) := by
  apply tm_ratio_sum s.top
  intro k hk
  have hke := hR k hk
  have hu : 0<s.a k := by rw [hke];exact ha
  have h1 := tm_y s hu
  have h2 := tm_k s k
  rw [hke] at h1 h2
  refine tm_ratio_trans (tm_ratio_sign (tm_coef s hu (by rw [hke];exact hb))) ?_
  apply tm_ratio_choose s.top ha (tm_gap_real ha hb) h1 h2 (tm_y s ha) (tm_k s j)
  filter_upwards with i
  exact ⟨(Nat.sub_le _ _).trans (s.xy k i),(Nat.sub_le _ _).trans (s.xy j i)⟩

lemma tm_cluster_zero {ι : Type} [Fintype ι] [DecidableEq ι] (s : TmSystem ι)
    (S : Finset ι) {j : ι} (hj : j∈S)
    (ha : 0<s.a j) (hb : ∀ k ∈ S, s.a j≤ s.a k ∧ s.a k<1)
    (hz : ∀ᶠ i in atTop, ∑ k ∈ S, s.W k i=0) :
    ∀ᶠ i in atTop, ∑ k ∈ S.filter (fun k => s.a k=s.a j), s.W k i=0 := by
  let R := S.filter (fun k => s.a k=s.a j)
  have hs : R ⊆ S := filter_subset _ _
  have hr : ∀ k ∈ S, k∈R ↔ s.a k=s.a j := by intro k hk;simp [R,hk]
  have hj' := (hb j hj).2
  have hR := tm_cluster_ratio s ha hj' R (fun k hk => (mem_filter.mp hk).2)
  obtain ⟨u,δ,hu,hd,he⟩ := tm_split s S R ha hj' hb hr
  have hw : ∀ᶠ i in atTop, ∀ k ∈ S, |s.W k i| = ((s.y k i).choose (s.x k i-1):ℤ) :=
    (eventually_all_finset S).mpr fun k hk => tm_coef s (ha.trans_le (hb k hk).1) (hb k hk).2
  filter_upwards [tm_ratio_primes s.top hR hu hd,tm_y_bound s ha hu,he,hw,hz]
    with i h0 h1 h2 h3 h4
  apply h0
  intro ℓ hl hx hy
  have he' := h2 ℓ hl hx hy
  constructor
  · have h5 : (∑ k ∈ R, s.W k i) + ∑ k ∈ S \ R, s.W k i=0 := by
      rw [add_comm,sum_sdiff hs,h4]
    rw [eq_neg_of_add_eq_zero_left h5,dvd_neg]
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hk1,hk2⟩ := mem_sdiff.mp hk
    rw [←dvd_abs,h3 k hk1]
    have h6 := he' k hk1
    rw [if_neg hk2] at h6
    exact_mod_cast ta_lucas hl h6
  · have h6 := he' j hj
    rw [if_pos ((hr j hj).mpr rfl)] at h6
    exact tm_avoid hl (h1 ℓ hx) ((Nat.sub_le _ _).trans (s.xy j i)) h6

theorem tm_impossible {ι : Type} [Fintype ι] (s : TmSystem ι)
    (mate : ∀ j, s.a j=1 → ∃ k, 0<s.a k ∧ s.a k≤1/3) : False := by
  classical
  let S := Finset.univ.filter (fun j => 0<s.a j ∧ s.a j<1)
  have ha : ∀ j, j∈S ↔ 0<s.a j ∧ s.a j<1 := by simp [S]
  obtain ⟨hz,k,hk⟩ := tm_inside_zero s S ha
  obtain ⟨l,hl,hl'⟩ := mate k hk
  have hl0 := (ha l).mpr ⟨hl,by linarith⟩
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image s.a ⟨l,hl0⟩
  have hj' := (hmin l hl0).trans hl'
  have hb := tm_cluster_zero s S hj ((ha j).mp hj).1
    (fun k hk => ⟨hmin k hk,((ha k).mp hk).2⟩) hz
  have hn := tm_sparse_sum s (S.filter (fun k => s.a k=s.a j))
    ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩ (fun k hk => (mem_filter.mp hk).2.le.trans hj')
  obtain ⟨i,h1,h2⟩ := (hb.and hn).exists
  exact h2 h1
