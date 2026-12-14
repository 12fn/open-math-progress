import TfBetween
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

structure TfSeq (t q : ℕ → ℕ) (c : ℝ) : Prop where
  tt : Tendsto t atTop atTop
  tq : Tendsto q atTop atTop
  tc : Tendsto (fun i => (t i:ℝ)/q i) atTop (𝓝 c)
  pc : 0<c

lemma tf_seq_left {t q : ℕ → ℕ} {c : ℝ} (s : TfSeq t q c) (g : ℕ) :
    Tendsto (fun i => ((t i*g:ℕ):ℝ)/q i) atTop (𝓝 (c*g)) := by
  simpa only [Nat.cast_mul,mul_div_right_comm] using s.tc.mul_const (g:ℝ)

lemma tf_seq_right {t q : ℕ → ℕ} {c : ℝ} (s : TfSeq t q c) (f : ℕ) :
    Tendsto (fun i => ((q i*f:ℕ):ℝ)/q i) atTop (𝓝 (f:ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [s.tq.eventually (eventually_gt_atTop 0)] with i hi
  push_cast;field_simp

lemma tf_base_ne {t q : ℕ → ℕ} {c : ℝ} (s : TfSeq t q c) {L : ℕ} (hL : 1<L) :
    ∀ᶠ i in atTop, tfBase L (t i*q i) ≠ 0 := by
  have h := tf_base_limit hL
  have h1 := h.eventually_ne (by simp [(Nat.factorial_ne_zero _)] :
    (-1:ℝ)^(L-1)/(L-1).factorial ≠ 0)
  filter_upwards [(s.tt.atTop_mul_atTop₀ s.tq).eventually h1] with i hi he
  simp [he] at hi

lemma tf_base_ne_pair {t q : ℕ → ℕ} {c : ℝ} (s : TfSeq t q c) {L : ℕ} (hL : 2<L)
    {w : ℕ × ℕ} (hw : w∈L.divisorsAntidiagonal) (he : c*w.2=w.1) :
    ∀ᶠ i in atTop, tfBase L (t i*q i)+G (t i*w.2) (q i*w.1) ≠ 0 := by
  obtain ⟨hf,hg,_,_,hfg⟩ := tf_div_info hw
  let n := fun i => max (t i*w.2) (q i*w.1)
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_right (q i) hf).trans (le_max_right _ _)) s.tq
  have hn' : Tendsto (fun i => (n i:ℝ)/q i) atTop (𝓝 (w.1:ℝ)) := by
    have hh := (tf_seq_left s w.2).max (tf_seq_right s w.1)
    rw [he,max_self] at hh
    refine hh.congr' ?_
    filter_upwards [s.tq.eventually (eventually_gt_atTop 0)] with i hi
    unfold n
    rw [Nat.cast_max,max_div_div_right (by positivity)]
  have h2 : (w.1:ℝ)^2=(((L-1:ℕ):ℝ)+1)*c := by
    rw [Nat.cast_sub (by omega : 1≤L),Nat.cast_one,sub_add_cancel,←hfg,Nat.cast_mul]
    linarith only [congrArg (fun z : ℝ => z*(w.1:ℝ)) he]
  have hr : 2≤L-1 := by omega
  have hh := tf_between (by omega : 0<2*(L-1)) hn s.tq hn' (by positivity)
    (tf_base_scale (by omega : 1<L) s.tt s.tq s.tc) (tf_factor hr s.pc h2)
  filter_upwards [hh,s.tt.eventually (eventually_ge_atTop (2*(L-1)+2)),
    s.tq.eventually (eventually_ge_atTop (2*(L-1)+2))] with i hi ht hq hz
  have hh' := tf_hole_max (by omega : 2≤2*(L-1))
    (le_min (ht.trans (Nat.le_mul_of_pos_right _ hg)) (hq.trans (Nat.le_mul_of_pos_right _ hf)))
  rw [eq_neg_of_add_eq_zero_left hz,abs_neg] at hi
  exact hh'.elim (fun h => (not_le.mpr hi.1) h) (fun h => (not_le.mpr hi.2) h)
