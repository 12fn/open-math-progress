import Spacing
namespace A270706
open Finset Real
noncomputable section

lemma chi_abs (q : ℕ) : |(chi q:ℝ)| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

lemma coeff_le {P D X A Y q : ℕ} {C : ℝ} (hC : |mainWeight P (D/q)| ≤ C) (i : ℕ) :
    ‖coeff P D X A Y ⟨q,i⟩‖ ≤ (C/q)*‖quarticSum X A P q i‖ := by
  simp only [coeff,amp,norm_mul,Auxiliary.norm_e,Complex.norm_real,Real.norm_eq_abs,
    mul_one,abs_div, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ 1/(q:ℝ)*C := mul_le_mul
      (div_le_div_of_nonneg_right (chi_abs q) (by positivity)) hC (abs_nonneg _) (by positivity)
    _ = _ := by ring

def fall (q : ℕ) : ℝ := 1/(q:ℝ)^(11/10:ℝ)

lemma tenth {q : ℕ} (hq : 0 < q) :
    ∃ L : ℕ, 0 < L ∧ L^10 ≤ q ∧ 1/((q:ℝ)*L) ≤ 2*fall q := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  let r := (q:ℝ)^(1/10:ℝ)
  have hr : 1 ≤ r := one_le_rpow hq' (by norm_num)
  have hl := (Nat.one_le_floor_iff r).mpr hr
  refine ⟨⌊r⌋₊,hl,?_,?_⟩
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith : 0 ≤ r)) 10
    unfold r at hh
    rw [← Real.rpow_mul_natCast (by positivity), show (1/10:ℝ)*↑(10:ℕ) = 1 by norm_num,
      Real.rpow_one] at hh
    exact_mod_cast hh
  · have hl' : (1:ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast hl
    have hr' : r ≤ 2*⌊r⌋₊ := by linarith [Nat.lt_floor_add_one r]
    unfold fall
    rw [show (11/10:ℝ) = 1 + 1/10 by norm_num,Real.rpow_add (by positivity), Real.rpow_one]
    change 1/((q:ℝ)*⌊r⌋₊) ≤ 2*(1/((q:ℝ)*r))
    have hr0 : 0 < r := by linarith
    field_simp
    linarith

lemma coeff_row {P D X A Y q : ℕ} {C : ℝ} (hq : 0 < q) (hc : (4*P).Coprime q)
    (hC : |mainWeight P (D/q)| ≤ C) :
    ∑ i ∈ nums q, ‖coeff P D X A Y ⟨q,i⟩‖^2 ≤
      4*C^2*X*(1/(q:ℝ) + 2*X*fall q) := by
  obtain ⟨L,hL,hl,he⟩ := tenth hq
  have hq' : (0:ℝ) < q := by positivity
  have hL' : (0:ℝ) < L := by positivity
  have hh : ((X/L:ℕ):ℝ)/q ≤ 2*X*fall q := by
    calc
      _ ≤ ((X:ℝ)/L)/q := div_le_div_of_nonneg_right Nat.cast_div_le hq'.le
      _ = (X:ℝ)*(1/(q*L:ℝ)) := by ring
      _ ≤ (X:ℝ)*(2*fall q) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ nums q, (C/q)^2*‖quarticSum X A P q i‖^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (coeff_le hC i) 2
    _ ≤ (C/q)^2*((q:ℝ)*X*(4*((X/L:ℕ)+1:ℝ))) := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine le_trans ?_ (quartic_energy_bound hc hL hl X A)
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      exact fun i hi => mem_range.mpr (mem_num.mp hi).1.2
    _ = 4*C^2*X*(1/(q:ℝ) + ((X/L:ℕ):ℝ)/q) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hh _) (by positivity)


def TailSmall (B : ℕ) (ε : ℝ) := ∀ s : Finset ℕ, (∀ q ∈ s, B < q) → ∑ q ∈ s, fall q ≤ ε

lemma small_tail {ε : ℝ} (he : 0 < ε) : ∃ B : ℕ, TailSmall B ε := by
  have hc : Summable fall := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hc ε he
  refine ⟨s.sup id, fun t ht => ?_⟩
  have hd : Disjoint t s :=
    disjoint_left.mpr fun q hqt hqs => not_lt_of_ge (le_sup (f := id) hqs) (ht q hqt)
  have hh := hs t hd
  rw [Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh.le

lemma sum_recip {D : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 D) :
    ∑ q ∈ s, 1/(q:ℝ) ≤ 1+log D := by
  have h := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simp only [one_div]
  exact le_trans (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)) h

def band (P B D : ℕ) := ((denoms P D).filter (B < ·)).sigma nums

lemma mem_band {P B D : ℕ} {w : Fr} :
    w ∈ band P B D ↔ w ∈ freqs P D ∧ B < w.1 := by
  simp [band,freqs,and_assoc,and_comm]

lemma band_energy {P B D K X A Y : ℕ} {C ε : ℝ} (hp : 4 ∣ P) (ht : TailSmall B ε)
    (hc : ∀ q ∈ denoms P K, B < q → |mainWeight P (D/q)| ≤ C) :
    ∑ w ∈ band P B K, ‖coeff P D X A Y w‖^2 ≤
      4*C^2*X*(1+log K + 2*X*ε) := by
  let s := (denoms P K).filter (B < ·)
  have h1 : s ⊆ Icc 1 K := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have h2 := ht s (fun q hq => (mem_filter.mp hq).2)
  rw [band,sum_sigma]
  calc
    _ ≤ ∑ q ∈ s, 4*C^2*X*(1/(q:ℝ)+2*X*fall q) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hqd,hqb⟩ := mem_filter.mp hq
      obtain ⟨⟨h,_⟩,hcop⟩ := mem_den.mp hqd
      exact coeff_row h ((hcop.symm.of_dvd_left hp).mul_left hcop.symm) (hc q hqd hqb)
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,←mul_sum]
      gcongr
      exact sum_recip h1


lemma freq_band {P B D : ℕ} (hp : ∀ q, 1 ≤ q → q ≤ B → q ∣ P) :
    freqs P D = band P B D := by
  ext w
  rw [mem_band,iff_comm,and_iff_left_iff_imp]
  intro h
  have ⟨⟨⟨hq,_⟩,hc⟩,⟨ha,haq⟩,_⟩ := freq_mem h
  by_contra! hb
  have h1 := hc.eq_one_of_dvd (hp _ hq hb)
  omega

def oscillation (P D X A Y : ℕ) (J : Finset Fr) (E : Finset ℕ) : ℂ :=
  ∑ w ∈ J, coeff P D X A Y w * ∑ j ∈ E, wave (phase P w * j)

lemma osc_energy {P D X A Y B K N : ℕ} {C ε : ℝ} {J : Finset Fr} {E : Finset ℕ}
    (hN : 0 < N) (hK : K^2 ≤ N) (hE : E ⊆ Icc 1 N)
    (hJ : J ⊆ band P B K) (hp : 4 ∣ P) (ht : TailSmall B ε)
    (hc : ∀ q ∈ denoms P K, B < q → |mainWeight P (D/q)| ≤ C) :
    ‖oscillation P D X A Y J E‖^2 ≤
      4*C^2*X*(1+log K + 2*X*ε) * (8*(N:ℝ)*E.card) := by
  have hs : J ⊆ freqs P K := fun w hw => (mem_band.mp (hJ hw)).1
  apply (spectral_bound hN hK hE hs (coeff P D X A Y)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)).trans
  exact band_energy (D := D) (K := K) (X := X) (A := A) (Y := Y) hp ht hc

end
end A270706
