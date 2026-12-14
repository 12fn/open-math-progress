import TgTwin
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tz_poly {p : ℕ → ℕ} {C : ℕ} (hc : 0<C) (hp : Tendsto p atTop atTop) :
    TfThin (fun i => C*p i) (fun i => ↑(8*C*(p i)^2:ℕ)) := by
  have ht : Tendsto (fun i => C*p i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ hc) hp
  apply tf_thin_poly (r:=2) (B:=8/(C:ℝ)) ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with i hi
  push_cast
  rw [abs_of_nonneg (by positivity)]
  field_simp

lemma tz_small {C A : ℕ} (hc : 0<C) (ha : 0<A) :
    ∀ᶠ B : ℕ in atTop, ∀ p n m : ℕ, B≤p → 0 < n → 0 < m → n*m≤C*p^2 →
      B*m < p → (8*C*p^2*n.choose m)^A<2^p := by
  by_contra hf
  rw [not_eventually,frequently_atTop] at hf
  push Not at hf
  choose B hB p n m hp hn hm h0 h1 h2 using hf
  have hbt : Tendsto B atTop atTop := tendsto_atTop_mono hB tendsto_id
  have hpt : Tendsto p atTop atTop := tendsto_atTop_mono hp hbt
  have ht : Tendsto (fun i => C*p i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ hc) hpt
  have h3 : TmLim (fun i => C*p i) m 0 :=
    tw_vanish hbt fun i => (h1 i).trans_le (Nat.le_mul_of_pos_left _ hc)
  have h4 : TfThin (fun i => C*p i) (fun i => ((n i).choose (m i):ℤ)) := by
    apply tm_thin_small ht _ h3
    filter_upwards with i
    refine ⟨hn i,hm i,(h0 i).trans ?_⟩
    rw [mul_pow]
    nlinarith [Nat.mul_le_mul_right ((p i)^2) (show C≤C^2 by nlinarith)]
  have h5 := tm_thin_mul (tz_poly hc hpt) h4
  let ε := Real.log 2 / (2*A*C:ℝ)
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨i,hi,hp'⟩ := ((h5 ε (by unfold ε;positivity)).and
    (hpt.eventually (eventually_gt_atTop 0))).exists
  push_cast at hi
  rw [abs_of_nonneg (by positivity)] at hi
  have h6 := pow_le_pow_left₀ (by positivity) hi A
  rw [←Real.exp_nat_mul] at h6
  have h7 : (2:ℝ)^p i < 2^p i := by
    calc
      _ ≤ _ := (show (2:ℝ)^p i ≤ (8*C*(p i:ℝ)^2*↑((n i).choose (m i)))^A by exact_mod_cast h2 i).trans h6
      _ < Real.exp ((p i:ℝ)*Real.log 2) := by
        rw [Real.exp_lt_exp]
        unfold ε
        field_simp
        linarith
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  exact (lt_irrefl _ h7)
