import Rays
import Leading

/-! First correction and exact plateaus for a finite chart.
Uses the two grouped identities as input. -/
noncomputable section
namespace HyperPeak
open Filter Topology Finset
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] (a b d : ι → ℂ) (c : ℂ)

/-- The value of the maximum modulus on the disk of radius 1/n. -/
def localNorm (n : ℕ) : ℝ :=
  Real.sqrt (score (chart a b d c n) n (Classical.choose (chartMax a b d n c)))

private theorem localEstimate {ρ : ℝ} (hc : 0 < ‖c‖) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (ha : ∀ i, ‖a i‖ ≤ ρ) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        |localNorm a b d c n ^ 2 - ‖chart a b d c n 0‖^2 - n*‖slope a b d n‖^2| ≤
          e n*(n*‖slope a b d n‖^2) := by
  let q := (1+ρ)/2
  have hq : 0 < q := by unfold q; linarith
  have hq' : q < 1 := by unfold q; linarith
  have hρ : 0 < q-ρ := by unfold q; linarith
  let D := (∑ i, ‖d i‖) * (q^2)⁻¹
  let E (n : ℕ) := D*q^n
  have he : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul D
  have hn : Tendsto (fun n => n*E n) atTop (𝓝 0) := by
    have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hq.le hq').const_mul D
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards with n
    unfold E
    ring
  have hA : Tendsto (fun n => chart a b d c n 0) atTop (𝓝 c) := by
    have ht := tendsto_finsetSum (f := fun i (n : ℕ) => d i * a i ^ n)
      (a := fun _ => (0:ℂ)) univ (fun i _ => by
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          ((ha i).trans_lt hr')).const_mul (d i))
    simpa [chart, tailSum] using ht.const_add c
  have hz := ((hn.mul ((he.const_mul 2).const_add ‖c‖)).const_mul 2).div
    (hA.norm.pow 2) (by positivity)
  simp only [zero_mul, mul_zero, zero_div] at hz
  refine ⟨_, hz, ?_⟩
  have hs : ∀ᶠ n in atTop, 64*n*E n ≤ ‖c‖ := by
    filter_upwards [hn.eventually_lt_const (show 0 < ‖c‖/64 by positivity)] with n h
    linarith
  filter_upwards [eventually_ge_atTop 2, hs,
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hρ] with n hn' hs' hrn
  have hq'' : ∀ i, ‖a i‖ + 1/(n:ℝ) ≤ q := fun i => by linarith [ha i]
  have hE : (∑ i, ‖d i‖)*q^(n-2) ≤ E n := by
    rw [pow_sub₀ q hq.ne' hn']
    unfold E D
    exact le_of_eq (by ring)
  obtain ⟨hy, hm⟩ := Classical.choose_spec (chartMax a b d n c)
  have hh := (chartPeak a b d hn' hc hq'' hb ⟨hq.le, hq'.le⟩ hE hs' hy hm).2
  rw [localNorm, Real.sq_sqrt (by unfold score; positivity)]
  simp only [Pi.div_apply]
  exact hh.trans (le_of_eq (by ring))

/-- With the center and slope expansions on a residue class, the true
maximum modulus has the predicted normalized limit. Take u or v nonzero
to obtain a nonzero equivalent. No lower bound on the slope is needed. -/
theorem chartLeading {ρ l u v : ℝ} {s : Finset ℝ} {g h : ℝ → ℝ} {F : Filter ℕ}
    (hF : F ≤ atTop) (hc : 0 < ‖c‖) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (ha : ∀ i, ‖a i‖ ≤ ρ) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hl : 0 < l) (hu : l < 1) (hs : ∀ x ∈ s, 0 ≤ x ∧ x < l)
    (hU : ∀ᶠ n in F, ‖chart a b d c n 0‖^2-‖c‖^2 = expansion l u s g n)
    (hV : ∀ᶠ n in F, ‖slope a b d n‖^2 = expansion l v s h n) :
    Tendsto (fun n => (localNorm a b d c n - ‖c‖)/extent l v n)
      F (𝓝 ((if v = 0 then u else v)/(2*‖c‖))) := by
  obtain ⟨e, he, hest⟩ := localEstimate a b d c hc hr hr' ha hb
  refine leading (a := g) (b := h) hF hc hl hu hs (he.mono_left hF)
    (.of_forall (fun n => Real.sqrt_nonneg _)) ?_
  filter_upwards [hest.filter_mono hF, hU, hV] with n hh hx hy
  rw [← hx, ← hy, sub_sub_sub_cancel_right]
  exact hh

/-- With two exact cancellations, the optimum modulus is eventually exact. -/
theorem chartPlateau {ρ : ℝ} {F : Filter ℕ}
    (hF : F ≤ atTop) (hc : 0 < ‖c‖) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (ha : ∀ i, ‖a i‖ ≤ ρ) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hU : ∀ᶠ n in F, ‖chart a b d c n 0‖^2 = ‖c‖^2)
    (hV : ∀ᶠ n in F, ‖slope a b d n‖^2 = 0) :
    ∀ᶠ n in F, localNorm a b d c n = ‖c‖ := by
  obtain ⟨e, _, h⟩ := localEstimate a b d c hc hr hr' ha hb
  filter_upwards [h.filter_mono hF, hU, hV] with n hh hx hy
  rw [hx, hy, mul_zero, mul_zero, sub_zero, abs_nonpos_iff, sub_eq_zero] at hh
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) hc.le).mp hh

end HyperPeak
