import masks
import digitmask

namespace OMA.DecimalRace
open Finset S_oeis_a245626

def primeMask (N : ℕ) := sieve N N.sqrt

theorem primeMask_bit (N i : ℕ) : (primeMask N).testBit i = true ↔ i < N ∧ i.Prime := by
  rw [primeMask, sieve_bit]
  constructor
  · rintro ⟨hi, hN, hp | hf⟩
    · exact ⟨hN, hp⟩
    · by_contra h
      have hnp : ¬i.Prime := fun hp => h ⟨hN,hp⟩
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      have hle : i.minFac ≤ N.sqrt := Nat.le_sqrt.mpr (by nlinarith)
      omega
  · exact fun h => ⟨h.2.two_le, h.1, Or.inl h.2⟩

def computed (N k s : ℕ) (sign : ℤ) : ℕ :=
  popCount (primeMask N &&& digitMask sign k 0) s (N/s+1)

theorem computed_eq (N k s : ℕ) (sign : ℤ) (hN : N ≤ 10^k)
    (hs : 0 < s) (hm : N/s+1 < 2^s-1) :
    computed N k s sign = ((range N).filter fun x => x.Prime ∧ 0 < sign * score x).card := by
  rw [computed, popCount_spec _ _ _ hs hm]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range, Nat.testBit_and, Bool.and_eq_true, primeMask_bit,
    digitMask_bit, zero_add]
  have hlim := Nat.lt_mul_div_succ N hs
  rw [Nat.mul_comm s] at hlim
  constructor
  · rintro ⟨_, ⟨hi, hp⟩, _, h⟩
    exact ⟨hi, hp, h⟩
  · rintro ⟨hi, hp, h⟩
    exact ⟨hi.trans hlim, ⟨hi, hp⟩, hi.trans_le hN, h⟩

theorem computed_race (n k s : ℕ) (hk : 2^n < 10^k)
    (hs : 0 < s) (hm : (2^n+1)/s+1 < 2^s-1) :
    (computed (2^n+1) k s 1 = race 1 3 n) ∧
    (computed (2^n+1) k s (-1) = race 3 1 n) := by
  simp only [computed_eq _ k s _ hk hs hm, one_mul, neg_one_mul, Left.neg_pos_iff,
    score, sub_pos, sub_neg, Nat.cast_lt, race, and_self]

end OMA.DecimalRace
