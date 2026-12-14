import Cut
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
theorem cut_charge {R k H N u : ℕ} (hr : R*sieveD (smallSet H) ≤ k*sieveA (smallSet H)) :
    R*N + k ≤ k*(survivors (smallSet H) u 5 N).card + k*2^(smallSet H).card := by
  have hd : 0 < sieveD (smallSet H) :=
    prod_pos fun i hi => ((smallSet_data _ i hi).1.pos)
  have h1 := Nat.mul_le_mul_right N hr
  have h2 := Nat.mul_le_mul_left k (sieve_accuracy _ u _ N (smallSet_data H)).2
  apply Nat.le_of_mul_le_mul_left _ hd
  linarith only [h1,h2]


def cutPay (u H k j : ℕ) :=
  if ∀ p ∈ smallSet H, ¬p ∣ u+5*j then k else 0

theorem cut_sum (u H k N : ℕ) : ∑ j ∈ range N, cutPay u H k j =
    k * (survivors (smallSet H) u 5 N).card := by
  unfold cutPay survivors
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]

theorem small_dvd_level {b j r H : ℕ} (hr : 1 < r) (hc : r.Coprime 10)
    (hd : r ∣ crossLevel b j) (hle : r ≤ H) (k : ℕ) : cutPay (6*X b+5) H k j = 0 := by
  unfold cutPay
  apply if_neg
  intro hf
  have hd' := Nat.minFac_dvd r
  have hp := Nat.minFac_prime hr.ne'
  have hm := (Nat.minFac_le (by omega : 0 < r)).trans hle
  apply hf _ (smallSet_mem.mpr ⟨hm,hp,hc.of_dvd_left hd'⟩)
  rw [show 6*X b+5+5*j = crossLevel b j by unfold crossLevel;omega]
  exact hd'.trans hd

theorem cut_bound (u H k j : ℕ) : cutPay u H k j ≤ k := by
  unfold cutPay
  split <;> omega

theorem two_cuts (b N : ℕ) : Charges b (range N)
    (fun j => cutPay (6*X b+5) 343 343 j + cutPay (6*X b+5) 1200 857 j) := by
  intro j _ r hr hc hd
  dsimp only
  have := cut_bound (6*X b+5) 343 343 j
  have := cut_bound (6*X b+5) 1200 857 j
  by_cases h1 : r ≤ 1200
  · rw [small_dvd_level hr hc hd h1 857]
    by_cases h2 : r ≤ 343
    · rw [small_dvd_level hr hc hd h2 343]
      omega
    · omega
  · omega


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem time_cut (hc : ¬(X n).Prime) :
    503*T b n+1200 ≤ 252*X b + 251*B b + 343*2^66 + 857*2^194 := by
  have hv := h.crossing_cost hc (Subset.refl _) (two_cuts b (excessTime b n))
  rw [sum_add_distrib,cut_sum,cut_sum] at hv
  have h1 := cut_charge (u:=6*X b+5) (N:=excessTime b n) cut_small.1
  have h2 := cut_charge (u:=6*X b+5) (N:=excessTime b n) cut_large.1
  rw [cut_small.2] at h1
  rw [cut_large.2] at h2
  unfold excessTime at *
  omega

theorem time501 (hc : ¬(X n).Prime) : 1000*T b n < 501*X b := by
  have hv := h.time_cut hc
  have hp := h.starts_after hc
  unfold N₂ at hp
  have hs := sieve_sqrt_bound (b:=b) (R:=251000) (by unfold X;omega)
  unfold X at *
  omega

theorem output601 (hc : ¬(X n).Prime) : 100*X n < 601*X b := by
  have hv := h.time_cut hc
  have hp := h.starts_after hc
  unfold N₂ at hp
  have hs := sieve_sqrt_bound (b:=b) (R:=251000) (by unfold X;omega)
  unfold T at hv
  unfold X at *
  omega

end Cycle
end ZeroSpacing

