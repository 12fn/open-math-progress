import TfShift
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tf_point (L : ℕ) {c : ℝ} (hc : 0<c) :
    ∃ u : ℝ, 0<u ∧ ∀ w ∈ tfOther L c, tfGood (c*w.2*u) (w.1*u) 0 := by
  have hh : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ w ∈ tfOther L c, c*w.2*h<1 ∧ w.1*h<1 := by
    rw [eventually_all_finset]
    intro w _
    have hh' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact ((hh'.const_mul (c*w.2)).eventually (gt_mem_nhds (by simp))).and
      ((hh'.const_mul (w.1:ℝ)).eventually (gt_mem_nhds (by simp)))
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] 0, 0<h ∧ h<1 :=
    Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num)))
  obtain ⟨h,⟨hp,h1⟩,h2⟩ := (h0.and hh).exists
  have hx : ∀ᶠ r : ℝ in 𝓝 0, ∀ w ∈ tfOther L c,
      tfOffset (c*w.2) w.1 (w.2*r-c*w.2*h) (-(w.1:ℝ)*h) := by
    rw [eventually_all_finset]
    intro w hw
    have hi := h2 w hw
    obtain ⟨ha,hb⟩ := mem_filter.mp hw
    obtain ⟨hf,hg,_⟩ := tf_div_info ha
    exact tf_offset_event (by positivity) (by positivity) hb hp hi.1 hi.2
  obtain ⟨k,m,hk,he⟩ := tf_repeat hx c
  have hu : 0<(k:ℝ)-h := sub_pos.mpr (h1.trans_le (by exact_mod_cast (show 1≤k by omega)))
  refine ⟨_,hu,?_⟩
  intro w hw
  apply tf_offset_good (he w hw) hu (m:=m*w.2) (n:=(k:ℤ)*w.1) <;> push_cast <;> ring

lemma tf_window {t q : ℕ → ℕ} {c : ℝ} (s : TfSeq t q c) (L : ℕ) :
    ∃ u δ : ℝ, 0<u ∧ 0<δ ∧ ∀ᶠ i in atTop, ∀ r : ℝ, dist r u < δ →
      ∀ w ∈ tfOther L c, tfGood ((((t i*w.2:ℕ):ℝ)/q i)*r)
        ((((q i*w.1:ℕ):ℝ)/q i)*r) (((q i:ℝ)⁻¹)*r) := by
  obtain ⟨u,hu,hh⟩ := tf_point L s.pc
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 u
  have hf : Tendsto Prod.fst l atTop := tendsto_fst
  have hg : Tendsto Prod.snd l (𝓝 u) := tendsto_snd
  have hz : Tendsto (fun i => (q i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp s.tq).inv_tendsto_atTop
  have h : ∀ᶠ z in l, ∀ w ∈ tfOther L c,
      tfGood ((((t z.1*w.2:ℕ):ℝ)/q z.1)*z.2) ((((q z.1*w.1:ℕ):ℝ)/q z.1)*z.2)
        (((q z.1:ℝ)⁻¹)*z.2) := by
    rw [eventually_all_finset]
    intro w hw
    have h0 := (hz.comp hf).mul hg
    rw [zero_mul] at h0
    exact tf_good_open (((tf_seq_left s w.2).comp hf).mul hg)
      (((tf_seq_right s w.1).comp hf).mul hg) h0 (hh w hw)
  obtain ⟨_,ha,_,hb,he⟩ := eventually_prod_iff.mp h
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨u,δ,hu,hδ,?_⟩
  filter_upwards [ha] with i hi r hr
  exact he hi (hd hr)

lemma tf_dist {u δ Q P : ℝ} (hu : 0<u) (hd : 0<δ) (hq : 0<Q)
    (hp : Q/u<P) (hp' : P<(1+δ/u)*(Q/u)) : dist (Q/P) u < δ := by
  have hp0 := (div_pos hq hu).trans hp
  have h1 : Q/P<u := (div_lt_iff₀ hp0).mpr (by rw [mul_comm];exact (div_lt_iff₀ hu).mp hp)
  have h2 : u < (1+δ/u)*(Q/P) := by
    rw [←mul_div_assoc,lt_div_iff₀ hp0,mul_comm u]
    rw [←mul_div_assoc,lt_div_iff₀ hu] at hp'
    exact hp'
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr h1)]
  have h3 := mul_lt_mul_of_pos_left h1 (div_pos hd hu)
  rw [div_mul_cancel₀ _ hu.ne'] at h3
  linarith
