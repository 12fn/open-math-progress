import LeaderNear
open Finset OMA.S_oeis_a268298
namespace A268298

lemma extreme_cost {α : Type*} (S : Finset α) (w : α → ℤ) (he : ∑ i ∈ S,w i = 0)
    {j : α} (hj : j ∈ S) {c : ℤ} (hc : ∀ i ∈ S, w i ≤ c) :
    -w j ≤ (S.card:ℤ)*c := by
  classical
  have hh := sum_le_sum (s:=S) hc
  rw [he,sum_const,nsmul_eq_mul] at hh
  have hs : (0:ℤ) < S.card := by exact_mod_cast card_pos.mpr ⟨j,hj⟩
  have hpos : 0 ≤ c := by nlinarith
  have hh' := sum_le_sum (s:=S.erase j) (f:=w) (g:=fun _ => c)
    (fun i hi => hc i (mem_of_mem_erase hi))
  rw [sum_const,nsmul_eq_mul,sum_erase_eq_sub hj,he,zero_sub] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card (erase_subset j S)) hpos)

lemma balanced_extremes {α : Type*} (S : Finset α) (w : α → ℤ)
    (he : ∑ i ∈ S,w i = 0) (hne : S.Nonempty) (hn : ∀ i ∈ S, w i ≠ 0) :
    ∃ i ∈ S, ∃ j ∈ S, w i < 0 ∧ 0 < w j ∧
      -w i ≤ S.card*w j ∧ w j ≤ S.card*(-w i) := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image S w hne
  obtain ⟨j,hj,hmax⟩ := exists_max_image S w hne
  have h1 := extreme_cost S w he hi hmax
  have h2 := extreme_cost S (fun x => -w x) (by rw [sum_neg_distrib,he,neg_zero]) hj
    (c:=-w i) (fun x hx => neg_le_neg (hmin x hx))
  rw [neg_neg] at h2
  have h3 : 0 < w j := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℤ) S.card) h
    have := hmin j hj
    have := hn j hj
    omega
  have h4 : w i < 0 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℤ) S.card)
      (neg_nonpos.mpr h)
    omega
  exact ⟨i,hi,j,hj,h4,h3,h1,h2⟩

lemma card_anti_le (L : ℕ) : L.divisorsAntidiagonal.card ≤ L := by
  have h : L.divisorsAntidiagonal.card = L.divisors.card := by
    simpa using (Nat.sum_divisorsAntidiagonal (n:=L) (fun _ _ => (1:ℕ)))
  rw [h]
  have hs : L.divisors ⊆ Icc 1 L := by
    intro i hi
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2) (Nat.mem_divisors.mp hi).1⟩
  simpa using card_le_card hs
#print axioms balanced_extremes
#print axioms card_anti_le
