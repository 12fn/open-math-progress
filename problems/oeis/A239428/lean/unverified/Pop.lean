import Million
namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset

def pop : ℕ → ℕ → ℕ
  | 0, p => p &&& 1
  | j+1, p => pop j (p &&& (2^(2^j)-1)) + pop j (p >>> (2^j))

theorem pop_spec (j p : ℕ) :
    pop j p = ((range (2^j)).filter (fun i => p.testBit i)).card := by
  induction j generalizing p with
  | zero =>
    rw [pop, pow_zero, range_one]
    rw [card_eq_sum_ones, sum_filter, sum_singleton]
    by_cases hp : p.testBit 0 = true
    · simp [hp]
      have h' := congrArg Bool.toNat hp
      simpa [Nat.testBit] using h'
    · simp [hp]
      have h' := congrArg Bool.toNat (Bool.eq_false_iff.mpr hp)
      simpa [Nat.testBit] using h'
  | succ j ih =>
    rw [pop,ih,ih,show 2^(j+1) = 2^j+2^j by rw [pow_succ,mul_two]]
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_range_add]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i hi
      simp [mem_range.mp hi]
    · apply sum_congr rfl
      intro i _
      simp [testBit_shiftRight]

set_option maxRecDepth 180000 in
set_option maxHeartbeats 5000000 in
theorem mask_count : pop 17 (fullMask &&& (2^100002-1)) = 12168 := by decide +kernel

theorem prime_count : pop 14 (sieve 8393 14 91) = 1051 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 700000 in
theorem index_count : intervalCount 100001 = 8392 := by
  have hv : Seg.Verified 50001 4459 :=
    ⟨by decide,midpoint,fun _ h l => through_100000 h (by omega)⟩
  have h₁ : intervalCount 95001 = 8013 :=
    (Seg.extend hv (by decide) Seg.cert50001).2.1
  have hp : ∀ i < 200003, (sieve 200003 18 446).testBit i = true ↔ i.Prime :=
    fun _ hi => sieve_spec hi (by decide) (by decide)
  have hh := scanC_correct (j := 5000) hp (by decide : 1 ≤ 95001) (by decide)
  rw [h₁, show 95001+5000 = 100001 by decide] at hh
  exact hh.symm.trans (by decide +kernel)
end A239428.Scale
