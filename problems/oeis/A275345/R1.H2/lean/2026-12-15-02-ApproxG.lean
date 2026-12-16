import ModelG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {p m : ℕ} [Fact p.Prime] {l : Filter ℕ} [l.NeBot]
  {r v a b c d z : ℝ} {F : ℕ → ℝ → ℝ} {u x : ℕ → ℝ}

lemma Model.initial (h : Model p m l r v F a b)
    (hl : l ≤ atTop) (hz : 0 < z) (hzr : z < r) (hr : r < 1)
    (hu : Tendsto u l (𝓝 v)) (he : ScLim l z (fun n => F n (u n)) c) :
    a = 0 := by
  have ht := (h.val 1 hr.le le_rfl _ (Fast.reg hu)).lim
  exact tendsto_nhds_unique ht (he.weaken hl hz (hzr.trans hr)).one

lemma Model.initial_fast (h : Model p m l r v F 0 b) (hb : b ≠ 0)
    (hl : l ≤ atTop) (hz : 0 < z) (hzr : z < r) (hr : r < 1)
    (hu : Tendsto u l (𝓝 v)) (he : ScLim l z (fun n => F n (u n)) c) :
    Fast l r u v := by
  have hf := (h.val r le_rfl hr.le _ (Fast.const _ _ v)).err
  simp only [sub_zero] at hf
  obtain ⟨D,hD,hsec⟩ := h.sec 1 hr.le le_rfl _ _ (Fast.reg hu) (Fast.const _ _ v)
  have h0 := (he.weaken hl hz hzr).sub hf
  unfold ScLim at h0
  have hh := h0.div hD.lim hb
  rw [sub_zero,zero_div] at hh
  refine ⟨hu,hh.congr' ?_⟩
  filter_upwards [hD.lim.eventually_ne hb] with n hn
  change (F n (u n) - F n v)/r^n/D n = (u n-v)/r^n
  rw [hsec n,div_right_comm,mul_div_cancel_right₀ _ hn]

lemma Model.correct (h : Model p m l r v F 0 b) (hb : b ≠ 0)
    (hl : l ≤ atTop) (hz : 0 < z) (hr : r < 1) (hp : 0 < r)
    (hu : Fast l r u v) (he : ScLim l z (fun n => F n (u n)) c)
    (k : ℕ) (hk : z < r^k) :
    ∃ x : ℕ → ℝ, ExpSum p m x ∧ Fast l r x v ∧
      ScLim l (r^k) (fun n => u n-x n) 0 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨_,ExpSum.const p m v,Fast.const l r v,hu.err.zero_mono hl hp hr.le⟩
  | succ k ih =>
    have hkr : r^(k+1) ≤ r^k := pow_le_pow_of_le_one hp.le hr.le (by omega)
    obtain ⟨x,hx,hf,herr⟩ := ih (hk.trans_le hkr)
    obtain ⟨D,hD,hsec⟩ := h.sec r le_rfl hr.le _ _ hu hf
    have hval := h.val r le_rfl hr.le _ hf
    refine ⟨fun n => x n - F n (x n)*b⁻¹,
      hx.sub ((h.exp x hx).mul (ExpSum.const p m b⁻¹)),?_,?_⟩
    · simpa only [zero_mul,sub_zero] using hf.sub (hval.mul (Fast.const _ _ b⁻¹))
    have ht := herr.product hD.err
    rw [← pow_succ,zero_mul] at ht
    have hh := ((he.weaken hl hz hk).sub ht).times (tendsto_const_nhds (x := b⁻¹))
    rw [sub_zero,zero_mul] at hh
    refine hh.congr fun n => ?_
    field_simp
    linear_combination hsec n

lemma Model.adjusted (h : Model p m l r v F 0 b)
    (hl : l ≤ atTop) (hr : r < 1) (hp : 0 < r)
    (hu : Fast l r u v) (he : ScLim l z (fun n => F n (u n)) c)
    {k : ℕ} (hk : r^(k+1) ≤ z) (hx : Fast l r x v)
    (herr : ScLim l (r^k) (fun n => u n-x n) 0) :
    ScLim l z (fun n => F n (x n)+(u n-x n)*b) c := by
  obtain ⟨D,hD,hsec⟩ := h.sec r le_rfl hr.le _ _ hu hx
  have ht := herr.product hD.err
  rw [← pow_succ,zero_mul] at ht
  have hh := he.sub (ht.zero_mono hl (by positivity) hk)
  rw [sub_zero] at hh
  exact hh.congr fun n => by linear_combination hsec n

end
end Granvik
