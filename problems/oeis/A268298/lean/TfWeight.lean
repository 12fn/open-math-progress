import TfThin
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tf_weight (n k : ℕ) {r : ℕ} (hr : 0<r) :
    (n.choose k:ℝ) ≤ Real.exp (n*Real.log (r+1:ℝ) - k*Real.log r) := by
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity),
    Real.exp_log (by positivity),le_div_iff₀ (by positivity)]
  by_cases hk : k≤n
  · have h := wt_upper r 1 hk
    rw [one_pow,mul_one] at h
    exact_mod_cast h
  rw [Nat.choose_eq_zero_of_lt (by omega : n<k),Nat.cast_zero,zero_mul];positivity

lemma tf_weight_small {u ε : ℝ} (hu : 0<u) (hε : 0<ε) :
    ∃ r : ℕ, 0<r ∧ u*Real.log (r+1:ℝ)-u*Real.log r < ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (u/ε)
  have hr0 : 0<(r:ℝ) := lt_trans (by positivity) hr
  refine ⟨r,by exact_mod_cast hr0,?_⟩
  rw [← mul_sub,←Real.log_div (by positivity) hr0.ne']
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0<((r:ℝ)+1)/r)
  rw [add_div,div_self hr0.ne',add_sub_cancel_left] at h1
  rw [add_div,div_self hr0.ne']
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hu.le)
  rw [←mul_div_assoc,mul_one,div_lt_iff₀ hr0,mul_comm ε]
  exact (div_lt_iff₀ hε).mp hr

lemma tf_seq_pred {q k : ℕ → ℕ} {u : ℝ} (hq : Tendsto q atTop atTop)
    (hk : Tendsto k atTop atTop) (hu : Tendsto (fun i => (k i:ℝ)/q i) atTop (𝓝 u)) :
    Tendsto (fun i => ((k i-1:ℕ):ℝ)/q i) atTop (𝓝 u) := by
  have h1 := hu.sub ((tendsto_natCast_atTop_atTop.comp hq : Tendsto (fun i => (q i:ℝ))
    atTop atTop).inv_tendsto_atTop)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with i hi
  simp [Nat.cast_sub hi,sub_div]

lemma tf_thin_F {q n k : ℕ → ℕ} {u : ℝ} (hq : Tendsto q atTop atTop)
    (hk : Tendsto k atTop atTop) (hu : 0<u)
    (hn : Tendsto (fun i => (n i:ℝ)/q i) atTop (𝓝 u))
    (hk' : Tendsto (fun i => (k i:ℝ)/q i) atTop (𝓝 u)) :
    TfThin q (fun i => F (n i) (k i)) := by
  intro ε hε
  obtain ⟨r,hr,h1⟩ := tf_weight_small hu hε
  have h2 := (hn.mul_const (Real.log (r+1:ℝ))).sub ((tf_seq_pred hq hk hk').mul_const (Real.log r))
  filter_upwards [h2.eventually (gt_mem_nhds h1),hq.eventually (eventually_gt_atTop 0)] with i hi hq'
  rw [←Int.cast_abs,tf_abs_F,Int.cast_natCast]
  refine (tf_weight _ _ hr).trans (Real.exp_le_exp.mpr ?_)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,div_lt_iff₀ (by positivity : 0<(q i:ℝ))] at hi
  exact hi.le

lemma tf_thin_G {t q : ℕ → ℕ} {c : ℝ} (s : TfSeq t q c) {L : ℕ}
    {w : ℕ × ℕ} (hw : w∈L.divisorsAntidiagonal) (he : c*w.2=w.1) :
    TfThin q (fun i => G (t i*w.2) (q i*w.1)) := by
  obtain ⟨hf,hg,_⟩ := tf_div_info hw
  have h1 := tf_seq_left s w.2
  rw [he] at h1
  have h2 := tf_seq_right s w.1
  have ht : Tendsto (fun i => t i*w.2) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ hg) s.tt
  have hq : Tendsto (fun i => q i*w.1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ hf) s.tq
  have h3 := tf_thin_F s.tq hq (by positivity) h1 h2
  have h4 := tf_thin_F s.tq ht (by positivity) h2 h1
  have h5 : TfThin q (fun i => -F (q i*w.1) (t i*w.2)) := by
    intro ε hε
    simpa only [Int.cast_neg,abs_neg] using h4 ε hε
  apply tf_thin_congr (tf_thin_add s.tq h3 h5)
  filter_upwards [ht.eventually (eventually_gt_atTop 1),hq.eventually (eventually_gt_atTop 1)]
    with i hi hj
  simp [G,B,hi.ne',hj.ne',sub_eq_add_neg]
