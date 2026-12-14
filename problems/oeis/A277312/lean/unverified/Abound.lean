import Atight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sharp_block {M : ℕ}
    (hb : ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Independent S → HeavySet S R →
      mass (S.filter (fun p => scale p = R)) ≤ 1/(R:ℝ) := by
  filter_upwards [sharp_count,high_top,level_tendsto.eventually (eventually_ge_atTop M),
    log_size_top.eventually (eventually_ge_atTop 1)] with R hc hr hM hl S hi hh
  have hlog : 0 < Real.log (sizeR R) := by linarith
  have hR := hr.hr
  let s := S.filter fun p => scale p = R
  have h1 (p : ℕ) (hp : p ∈ s) : 0 < p ∧ p ≤ sizeR R ∧
      4*(R:ℝ)*Real.log (sizeR R)*((s.filter (· ≤ p)).card:ℝ) ≤ 2*p := by
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    have hpr := (hi p hm).1
    have h2 := scale_le p
    rw [he] at h2
    refine ⟨hpr.pos,by omega,?_⟩
    have hcnt := hc S hh (2*p) (scale_lt he (by omega)).le h2
    rw [Nat.cast_mul,Nat.cast_ofNat] at hcnt
    refine le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)) hcnt
    intro q hq
    obtain ⟨hmem,hqp⟩ := mem_filter.mp hq
    obtain ⟨hmq,heq⟩ := mem_filter.mp hmem
    obtain ⟨hprq,hav⟩ := hi q hmq
    have hvq := scale_prime heq (by omega)
    exact freeCover_mem hr heq hprq (by omega) (hav (hb q (by omega) hprq))
  have hbound := rank_mass (by positivity) h1
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*Real.log (sizeR R))
  unfold s at hbound
  linarith only [hbound,hl]

lemma barrier_step {T : ℕ} (h : 2 ≤ T) : barrier T + 1/((T+1:ℕ):ℝ) ≤ barrier (T+1) := by
  have hpos : (1:ℝ) < T := by exact_mod_cast h
  have hl := Real.log_pos hpos
  have h1 := Real.log_le_log hl (log_nat_step T)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (T:ℝ)/((T+1:ℕ):ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h2
  have h3 : (T:ℝ)/((T+1:ℕ):ℝ) - 1 = -(1/((T+1:ℕ):ℝ)) := by
    push_cast; field_simp; ring
  rw [h3] at h2
  unfold barrier
  linarith

theorem sharp_independent_bound
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ C : ℝ, ∀ T : ℕ, 3 ≤ T → ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ T) →
      mass S ≤ barrier T + C := by
  obtain ⟨_,hb⟩ := witness_if_finite hf
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp (sharp_block hb)
  let C := max (mass (Nat.primesLE (sizeR (R₀+3)))) (Real.log coeff + 5)
  refine ⟨C,?_⟩
  have hsmall (T : ℕ) (ht : 3 ≤ T) (S : Finset ℕ) (hi : Independent S)
      (h : ∀ p ∈ S, scale p ≤ T) (hle : T ≤ R₀+3) : mass S ≤ barrier T + C := by
    have hl : 1 ≤ Real.log T := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      linarith [Real.exp_one_lt_d9,show (3:ℝ) ≤ T by exact_mod_cast ht]
    have h0 : 0 ≤ barrier T := by unfold barrier; linarith [Real.log_nonneg hl]
    exact (mass_mono (hi.bounded (fun _ hp => (h _ hp).trans hle))).trans
      ((le_max_left ..).trans (le_add_of_nonneg_left h0))
  intro T ht
  induction T, ht using Nat.le_induction with
  | base => exact fun S hi h => hsmall _ (by decide) S hi h (by omega)
  | succ t ht ih =>
    intro S hi h
    by_cases hle : t+1 ≤ R₀+3
    · exact hsmall _ (by omega) S hi h hle
    by_cases hr : HeavySet S (t+1)
    · have h1 := hR (t+1) (by omega) S hi hr
      have h2 := ih _ (hi.subset (filter_subset (fun p => ¬ scale p = t+1) S)) (by
        intro p hp
        obtain ⟨hm,hn⟩ := mem_filter.mp hp
        have := h p hm
        omega)
      have h3 := sum_filter_add_sum_filter_not S (fun p => scale p = t+1) (fun p => 1 / (p:ℝ))
      have h4 := barrier_step (show 2 ≤ t by omega)
      unfold mass at *
      linarith only [h1,h2,h3,h4]
    · have hm := (mass_le_primeMass (P := (· ∈ S)) (hi.bounded h) (fun _ h => h)).trans
        (le_of_not_gt hr)
      have hC : Real.log coeff + 5 ≤ C := le_max_right ..
      linarith

theorem main_of_sharp
    (h : ∀ C : ℝ, ∃ T : ℕ, 3 ≤ T ∧ ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ T) ∧ barrier T + C < mass S) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨C,hC⟩ := sharp_independent_bound hf
  obtain ⟨T,ht,S,hi,hp,hm⟩ := h C
  exact hm.not_ge (hC T ht S hi hp)

#print axioms main_of_sharp
