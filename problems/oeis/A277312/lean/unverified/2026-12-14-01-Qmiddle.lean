import Qsplit
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def shortlist (p : ℕ) :=
  (Icc 1 (2*p)).filter fun u => u^5 ≤ (2*p)^3

lemma short_of_fifth {p k u : ℕ} (hk : k ≤ 2*p) (hu : u ∣ k)
    (hk0 : 0 < k) (hb : u^5 ≤ k^3) : u ∈ shortlist p :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hu hk0,
    (Nat.le_of_dvd hk0 hu).trans hk⟩,hb.trans (Nat.pow_le_pow_left hk _)⟩

lemma other_fifth {k d u : ℕ} (hk : 0 < k) (he : k = d*u) (hd : k^2 ≤ d^5) :
    u^5 ≤ k^3 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hk 2)
  refine (Nat.mul_le_mul_right _ hd).trans ?_
  rw [← mul_pow,← he,← pow_add]

lemma in_middle {p k d : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p)
    (hd : d ∣ k) (hl : k^2 ≤ d^5) (hu : d^5 ≤ k^3) :
    ∃ u ∈ shortlist p, u * partner p u = k := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2.ne' hk he
  have ht := two_lam_lt (by omega) ho hs hn
  have hk0 : 0 < k := by omega
  obtain ⟨v,hv⟩ := hd
  have ht' := other_fifth hk0 hv hl
  have aux (a b : ℕ) (hab : k = a*b) (ha : a^5 ≤ k^3) (hba : b ≤ a) :
      ∃ u ∈ shortlist p, u * partner p u = k := by
    have hb : 1 < b := by
      by_contra! hh
      have hb : b = 1 := by
        by_contra h0
        rw [show b = 0 by omega,mul_zero] at hab
        omega
      rw [hb,mul_one] at hab
      rw [← hab] at ha
      exact (Nat.pow_lt_pow_right (by omega : 1 < k) (show 3 < 5 by decide)).not_ge ha
    have hmem := short_of_fifth (by omega : k ≤ 2*p)
      (show a ∣ k by rw [hab]; exact dvd_mul_right ..) hk0 ha
    have h := (success_complete hp hp2 hb hba (by rwa [← hab]) (by rwa [← hab])).2
    exact ⟨a,hmem,by rw [h,← hab]⟩
  rcases le_total v d with h|h
  · exact aux d v hv hu h
  · exact aux v d (by rw [mul_comm,← hv]) ht' h
#print axioms in_middle
end OMA.A277312
