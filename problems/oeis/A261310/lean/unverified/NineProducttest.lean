import NineCuts
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {k M : ℕ}

theorem cut_product (hz : 0 < spare b n E) (hs : S ⊆ largeCuts b n E) (hn : S.Nonempty)
    (hk : 0 < k) (hm : 0 < M) (hf : ∀ i ∈ S, g i ∣ M) :
    spare b n E^(S.card*(2*k)) <
      (2^20*E.card)^(S.card*(2*k))*(M^(k*(k+1))*overlapProduct S) := by
  have hh := prod_lt_prod_of_nonempty (fun _ _ => hz)
    (fun i hi => (mem_filter.mp (hs hi)).2) hn
  rw [prod_const,prod_mul_distrib,prod_const] at hh
  have hv := Nat.pow_lt_pow_left hh (by omega : 2*k ≠ 0)
  rw [←pow_mul,mul_pow,←pow_mul] at hv
  exact hv.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Nat.mul_pos (pow_pos hm _) (overlap_pos _)) (overlap_divides k hm hf)))

theorem cut_nine_factors (hz : 0 < spare b n E) (hs : S ⊆ largeCuts b n E)
    (hn : S.card=9) (hm : 0 < M) (hf : ∀ i ∈ S, g i ∣ M) :
    spare b n E^72 < (2^20*E.card)^72*(M^20*overlapProduct S) := by
  have hh := cut_product hz hs (card_pos.mp (by omega)) (by decide : 0 < 4) hm hf
  rw [hn] at hh
  exact hh

theorem Cycle.cut_nine_time (h : Cycle b n) (hz : 0 < spare b n E)
    (hs : S ⊆ largeCuts b n E) (hn : S.card=9) (hm : 0 < M) (hf : ∀ i ∈ S, g i ∣ M) :
    spare b n E^72 < (2^20*E.card)^72*(M^20*(T b n)^72) := by
  have hh := h.overlap_time (S:=S) (fun _ hi => (mem_inter.mp (mem_filter.mp (hs hi)).1).1)
  rw [hn] at hh
  exact (cut_nine_factors hz hs hn hm hf).trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh))

def nineTest (b n : ℕ) (E : Finset ℕ) : Prop :=
    0 < spare b n E ∧
    (∀ S ⊆ largeCuts b n E, S.card = 9 →
      ∃ M : ℕ, 0 < M ∧ (∀ i ∈ S, g i ∣ M) ∧
        (2^20*E.card)^72*(M^20*overlapProduct S) ≤ spare b n E^72)

theorem Cycle.nine_prime (h : Cycle b n) (ht : nineTest b n E) : (X n).Prime := by
  by_contra hc
  obtain ⟨S,hS,hcS⟩ := exists_subset_card_eq (h.nine_cuts hc ht.1)
  obtain ⟨M,hm,hf,hv⟩ := ht.2 S hS hcS
  exact (cut_nine_factors ht.1 hS hcS hm hf).not_ge hv

end ZeroSpacing

