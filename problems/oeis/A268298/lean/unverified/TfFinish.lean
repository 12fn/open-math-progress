import TfPoint
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tf_interval {t q : ℕ → ℕ} {c : ℝ} (s : TfSeq t q c) (L : ℕ) :
    ∃ u δ : ℝ, 0<u ∧ 0<δ ∧ ∀ᶠ i in atTop, ∀ ℓ : ℕ, ℓ.Prime →
      (q i:ℝ)/u<ℓ → (ℓ:ℝ)<(1+δ)*((q i:ℝ)/u) →
      ∀ w ∈ tfOther L c, (ℓ:ℤ) ∣ G (t i*w.2) (q i*w.1) := by
  obtain ⟨u,δ,hu,hδ,h⟩ := tf_window s L
  refine ⟨u,δ/u,hu,by positivity,?_⟩
  filter_upwards [h,s.tt.eventually (eventually_gt_atTop 1),s.tq.eventually (eventually_gt_atTop 1)]
    with i hi ht hq ℓ hl hp hp' w hw
  have hq' : 0<(q i:ℝ) := by exact_mod_cast (show 0<q i by omega)
  have h0 := hi _ (tf_dist hu hδ hq' hp hp') w hw
  obtain ⟨hf,hg,_⟩ := tf_div_info (mem_filter.mp hw).1
  apply tf_good_dvd hl (ht.trans_le (Nat.le_mul_of_pos_right _ hg))
    (hq.trans_le (Nat.le_mul_of_pos_right _ hf))
  rw [div_mul_div_cancel₀ hq'.ne',div_mul_div_cancel₀ hq'.ne',
    ←one_div,div_mul_div_cancel₀ hq'.ne'] at h0
  exact h0

lemma tf_thin_exclude {q : ℕ → ℕ} {v : ℕ → ℤ} (hq : Tendsto q atTop atTop)
    (hv : TfThin q v) (hne : ∀ᶠ i in atTop, v i≠0)
    {u δ : ℝ} (hu : 0<u) (hd : 0<δ) :
    ∀ᶠ i in atTop, ¬ (∀ ℓ : ℕ, ℓ.Prime → (q i:ℝ)/u<ℓ →
      (ℓ:ℝ)<(1+δ)*((q i:ℝ)/u) → ℓ ∣ (v i).natAbs) := by
  obtain ⟨C,hc,hf⟩ := ta_rel_interval hd
  have hh : Tendsto (fun i => (q i:ℝ)/u) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hq).atTop_div_const hu
  filter_upwards [hh.eventually hf,hne,hv (1/(2*C*u)) (by positivity),
    hq.eventually (eventually_gt_atTop 0)] with i hi hi' hm hq' he
  have h0 : 0<(v i).natAbs := Int.natAbs_pos.mpr hi'
  have h1 := hi _ h0 he
  have h2 : ((v i).natAbs:ℝ) ≤ Real.exp (1/(2*C*u)*q i) := by simpa using hm
  have h3 := Real.log_le_log (Nat.cast_pos.mpr h0) h2
  rw [Real.log_exp] at h3
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 hc.le)
  field_simp at h4
  linarith [show 0<(q i:ℝ) by positivity]

lemma tf_seq_exclude {t q : ℕ → ℕ} {c : ℝ} (s : TfSeq t q c) {L : ℕ} (hL : 2<L) :
    ∀ᶠ i in atTop, (q i).Prime → ¬3 ∣ L*q i →
      ∀ k : ℕ, t i=3^(k+1) → a (3^k*(L*q i)) ≠ 1 := by
  obtain ⟨u,δ,hu,hδ,h⟩ := tf_interval s L
  obtain ⟨hb,hz⟩ := tf_part_props s hL
  filter_upwards [h,tf_thin_exclude s.tq hb hz hu hδ,s.tq.eventually (eventually_gt_atTop L)]
    with i hi hf hq hp h3 k hk he
  have hc : L.Coprime (q i) := (hp.coprime_iff_not_dvd.mpr
    (fun hd => (not_le.mpr hq) (Nat.le_of_dvd (by omega) hd))).symm
  exact hf fun ℓ hl ha hb => tf_part_dvd hp hc h3 (by omega) hk he (hi ℓ hl ha hb)
