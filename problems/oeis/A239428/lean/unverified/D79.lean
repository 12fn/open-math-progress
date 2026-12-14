import D78
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


variable {A L r : ℕ}

theorem cross_spec (hr : r ≤ 4100) (hl : L+4101 ≤ 2^21) (hk : k < L) :
    (cross A L r).testBit k = true ↔ ∃ d ≤ r+1, d.Prime ∧ d ∣ A+k := by
  induction r with
  | zero =>
    rw [cross,show (0:ℕ).testBit k=false by simp,Bool.false_eq_true,false_iff]
    rintro ⟨d,hd,hp,_⟩
    have := hp.two_le
    omega
  | succ r ih =>
    have hu : (cross A L (r+1)).testBit k = true ↔
        (cross A L r).testBit k = true ∨ (r+2).Prime ∧ r+2 ∣ A+k := by
      rw [cross]
      split
      · rename_i h
        rw [testBit_or,Bool.or_eq_true,multiples_mod (by omega) (by omega) hk,
          and_iff_right ((p0_spec (by omega : r+2 < 5000)).mp h)]
      · rename_i h
        rw [← p0_spec (by omega : r+2 < 5000)]
        simp [h]
    rw [hu,ih (by omega)]
    constructor
    · rintro (⟨d,hd,hp⟩|h)
      · exact ⟨d,by omega,hp⟩
      · exact ⟨_,le_rfl,h⟩
    · rintro ⟨d,hd,hp⟩
      rcases eq_or_lt_of_le hd with rfl|h
      · exact Or.inr hp
      · exact Or.inl ⟨d,by omega,hp⟩

theorem chunk_spec (ha : 5000 ≤ A) (hl : L+4101 ≤ 2^21) (hu : A+L ≤ 4102^2)
    (hk : k < L) :
    (chunk A L).testBit k = true ↔ (A+k).Prime := by
  have he : (cross A L 4100).testBit k = true ↔ ¬(A+k).Prime := by
    rw [cross_spec le_rfl hl hk]
    constructor
    · rintro ⟨d,hd,hp,h⟩
      exact not_prime_of_dvd_of_lt h hp.two_le (by omega)
    · intro h
      have hn := minFac_sq_le_self (show 0 < A+k by omega) h
      have hs : (A+k).minFac ≤ 4101 := by nlinarith
      exact ⟨_,hs,Nat.minFac_prime (by omega),minFac_dvd _⟩
  rw [chunk,testBit_xor,testBit_and,testBit_two_pow_sub_one,decide_eq_true hk]
  cases h : (cross A L 4100).testBit k <;> simp [h] at he ⊢ <;> tauto

theorem outside (hk : ¬k < L) (v : ℕ) :
    ¬ ((2^L-1) ^^^ (v &&& (2^L-1))).testBit k = true := by
  simp [hk]

theorem p1_sound : SoundPrime p1 := by
  intro k h
  rw [p1,testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · by_cases hk : k < 5000
    · exact (p0_spec hk).mp h
    · exact (outside hk (composites 5000 13 70) h).elim
  · rw [testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hk : k-5000 < 530000
    · have hh := (chunk_spec (by decide : 5000 ≤ 5000) (by decide) (by decide) hk).mp h.2
      rwa [Nat.add_sub_of_le h.1] at hh
    · obtain ⟨_,hs⟩ := h
      exact (outside hk (cross 5000 530000 4100) hs).elim

end A239428.Batch
