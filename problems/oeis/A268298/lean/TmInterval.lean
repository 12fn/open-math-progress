import TmRepeat
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_carry_mod {d e ℓ : ℕ} (hl : 0<ℓ)
    (h : tmCarry ((d:ℝ)/ℓ) ((e:ℝ)/ℓ)) : e%ℓ<d%ℓ := by
  obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := h
  rw [←tf_mod hl h1 h2,←tf_mod hl h3 h4,div_lt_div_iff_of_pos_right (by positivity)] at h5
  exact_mod_cast h5

lemma tm_interval {ι : Type} [Fintype ι] (S : Finset ι) (a b : ι → ℝ)
    (d e : ι → ℕ → ℕ) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hd : ∀ j ∈ S, TmLim q (d j) (a j)) (he : ∀ j ∈ S, TmLim q (e j) (b j))
    {h : ℝ} (hh : -1<h) (h0 : ∀ j ∈ S, tmCarry (a j*h) (b j*h)) :
    ∃ u δ : ℝ, 0<u ∧ 0<δ ∧ ∀ᶠ i in atTop, ∀ ℓ : ℕ, ℓ.Prime →
      (q i:ℝ)/u<ℓ → (ℓ:ℝ)<(1+δ)*((q i:ℝ)/u) → ∀ j ∈ S, e j i%ℓ<d j i%ℓ := by
  obtain ⟨u,hu,hh⟩ := tm_shift S a b hh h0
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 u
  have hf : Tendsto Prod.fst l atTop := tendsto_fst
  have hg : Tendsto Prod.snd l (𝓝 u) := tendsto_snd
  have hw : ∀ᶠ z in l, ∀ j ∈ S,
      tmCarry (((d j z.1:ℝ)/q z.1)*z.2) (((e j z.1:ℝ)/q z.1)*z.2) := by
    rw [eventually_all_finset]
    intro j hj
    unfold TmLim at hd he
    exact tm_carry_open (((hd j hj).comp hf).mul hg)
      (((he j hj).comp hf).mul hg) (hh j hj)
  obtain ⟨_,ha,_,hb,hf'⟩ := eventually_prod_iff.mp hw
  obtain ⟨δ,hδ,hd'⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨u,δ/u,hu,by positivity,?_⟩
  filter_upwards [ha,hq.eventually (eventually_gt_atTop 0)] with i hi hi' ℓ hl hx hy j hj
  have hz : 0<(q i:ℝ) := by positivity
  have hk := hf' hi (hd' (tf_dist hu hδ hz hx hy)) j hj
  dsimp only at hk
  rw [div_mul_div_cancel₀ hz.ne',div_mul_div_cancel₀ hz.ne'] at hk
  exact tm_carry_mod hl.pos hk

lemma tm_not_dvd {n k ℓ : ℕ} (hl : ℓ.Prime) (hn : n<ℓ) (hk : k≤n) :
    ¬ℓ ∣ n.choose k := by
  intro hd
  have hx := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd k.factorial) (n-k).factorial
  rw [Nat.choose_mul_factorial_mul_factorial hk] at hx
  exact hl.coprime_iff_not_dvd.mp (hl.coprime_factorial_of_lt hn) hx

lemma tm_avoid {n k ℓ : ℕ} (hl : ℓ.Prime) (hn : n<ℓ^2)
    (hk : k≤n) (hr : k%ℓ<n%ℓ) : ¬(ℓ:ℤ) ∣ (n.choose k:ℤ) := by
  have : Fact ℓ.Prime := ⟨hl⟩
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n:=n) (k:=k) (p:=ℓ)
  have h1 := tm_not_dvd hl (Nat.mod_lt n hl.pos) hr.le
  have h2 := tm_not_dvd (n:=n/ℓ) (k:=k/ℓ) hl ((Nat.div_lt_iff_lt_mul hl.pos).mpr (by simpa [sq] using hn))
    (Nat.div_le_div_right hk)
  intro hd
  have h3 := hh.dvd
  exact (show ¬ (ℓ:ℤ) ∣ ((n%ℓ).choose (k%ℓ):ℤ)*((n/ℓ).choose (k/ℓ):ℤ) by
    exact_mod_cast hl.not_dvd_mul h1 h2) ((dvd_sub_left hd).mp h3)
