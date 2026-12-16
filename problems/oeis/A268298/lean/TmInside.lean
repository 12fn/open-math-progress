import TmEnd
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_inside_dvd {ι : Type} [Fintype ι] (s : TmSystem ι) (S : Finset ι)
    (ha : ∀ j ∈ S, 0<s.a j ∧ s.a j<1) :
    ∃ u δ : ℝ, 0<u ∧ 0<δ ∧ ∀ᶠ i in atTop, ∀ ℓ : ℕ, ℓ.Prime →
      (s.q i:ℝ)/u<ℓ → (ℓ:ℝ)<(1+δ)*((s.q i:ℝ)/u) → (ℓ:ℤ) ∣ ∑ j ∈ S, s.W j i := by
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] 0, 0<h ∧ h<1 :=
    Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num)))
  have h1 : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j ∈ S, h<s.a j := by
    rw [eventually_all_finset]
    exact fun j hj => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (ha j hj).1)
  obtain ⟨h,⟨hh,hb⟩,hc⟩ := (h0.and h1).exists
  obtain ⟨u,δ,hu,hd,he⟩ := tm_interval S s.a (fun j => 1/s.a j)
    (fun j i => s.x j i-1) s.y s.top (fun j _ => tm_k s j) (fun j hj => tm_y s (ha j hj).1)
    (by linarith : -1 < -h) (fun j hj => tm_carry_neg hh (hc j hj) (ha j hj).2)
  have hw : ∀ᶠ i in atTop, ∀ j ∈ S, |s.W j i| = ((s.y j i).choose (s.x j i-1):ℤ) :=
    (eventually_all_finset S).mpr fun j hj => tm_coef s (ha j hj).1 (ha j hj).2
  refine ⟨u,δ,hu,hd,?_⟩
  filter_upwards [he,hw] with i hi hwi ℓ hl hx hy
  apply Finset.dvd_sum
  intro j hj
  rw [←dvd_abs,hwi j hj]
  exact_mod_cast ta_lucas hl (hi ℓ hl hx hy j hj)

lemma tm_inside_zero {ι : Type} [Fintype ι] [DecidableEq ι] (s : TmSystem ι)
    (S : Finset ι) (ha : ∀ j, j∈S ↔ 0<s.a j ∧ s.a j<1) :
    (∀ᶠ i in atTop, ∑ j ∈ S, s.W j i=0) ∧ (∃ j, s.a j=1) := by
  obtain ⟨u,δ,hu,hd,he⟩ := tm_inside_dvd s S (fun j hj => (ha j).mp hj)
  let R := Finset.univ \ S
  have hr : ∀ j ∈ R, s.a j=0 ∨ s.a j=1 := by
    intro j hj
    have h := (mem_sdiff.mp hj).2
    rw [ha] at h
    have ha0 := (s.range_a j).1
    have ha1 := (s.range_a j).2
    by_cases h0 : 0<s.a j
    · exact .inr (le_antisymm ha1 (le_of_not_gt fun h1 => h ⟨h0,h1⟩))
    exact .inl (le_antisymm (le_of_not_gt h0) ha0)
  have hv := tm_thin_sum s.top R s.W (fun j hj => tm_end_thin s (hr j hj))
  have ht : TfThin s.q (fun i => ∑ j, s.W j i) := by
    rcases s.total with ⟨h,_⟩|⟨h,_⟩
    · exact tm_thin_le (tm_thin_one _) (by filter_upwards with i;rw [h];simp)
    exact h
  have hs : TfThin s.q (fun i => ∑ j ∈ S, s.W j i) := by
    have hn : TfThin s.q (fun i => -(∑ j ∈ R, s.W j i)) :=
      tm_thin_le hv (by filter_upwards with i;rw [abs_neg])
    apply tf_thin_congr (tf_thin_add s.top ht hn)
    filter_upwards with i
    have h : (∑ j ∈ R, s.W j i) + ∑ j ∈ S, s.W j i = ∑ j, s.W j i := sum_sdiff (subset_univ S)
    omega
  have hS : ∀ᶠ i in atTop, ∑ j ∈ S, s.W j i=0 := by
    filter_upwards [he,tm_thin_primes s.top hs hu hd] with i hi hh
    exact hh hi
  refine ⟨hS,?_⟩
  by_contra! hf
  rcases s.total with ⟨h,hj⟩|⟨_,h⟩
  · obtain ⟨j,hj⟩ := hj
    have hne : R.Nonempty := ⟨j,mem_sdiff.mpr ⟨mem_univ _,by simp [ha,hj]⟩⟩
    obtain ⟨i,h1,h2⟩ := (hS.and (tm_sparse_sum s R hne (fun j hj => by
      rw [(hr j hj).resolve_right (hf j)];norm_num))).exists
    have htot : ∑ j ∈ R, s.W j i + ∑ j ∈ S, s.W j i = 0 :=
      (sum_sdiff (subset_univ S)).trans (h i)
    exact h2 (by omega)
  obtain ⟨i,h1,h2⟩ := (hS.and (h S (fun j hj =>
    (hr j (mem_sdiff.mpr ⟨mem_univ _,hj⟩)).resolve_right (hf j)))).exists
  exact h2 h1
