import V7
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}

def core (n H : ℕ) := (range H).filter fun i => ∀ p ∈ (8*n+1).primeFactors, ¬p ∣ point n i

theorem small_tau (hm : 8*n+1 ≤ r^49) (ht : Mesh.tax 50 ≤ r) :
    2^(8*n+1).primeFactors.card ≤ r := by
  have hd : 2^(8*n+1).primeFactors.card ≤ (8*n+1).divisors.card := by
    rw [Nat.card_divisors (by omega : 8*n+1 ≠ 0),← prod_const]
    refine prod_le_prod' fun p hp => ?_
    obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
    have := (hp.pow_dvd_iff_le_factorization hn).mp (by simpa : p^1 ∣ 8*n+1)
    omega
  apply hd.trans
  apply le_of_not_gt
  intro hf
  have hl := (Mesh.tau_bound (by decide : 0 < 50) (8*n+1)).trans (Nat.mul_le_mul ht hm)
  rw [← pow_succ'] at hl
  exact (Nat.pow_lt_pow_left hf (by decide : 50 ≠ 0)).not_ge hl

theorem core_card (n H : ℕ) :
    (↑(core n H).card:ℝ) = left (8*n+1).primeFactors (phase n) 2 H := by
  simp [left,avoid,core,point]

theorem core_big (hm : 8*n+1 ≤ r^49) (ht : Mesh.tax 50 ≤ r) (hr : 4 ≤ r) :
    r^10 ≤ (core n (r^12)).card := by
  let S := (8*n+1).primeFactors
  have hs : ∀ q ∈ S, q.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have hc : ∀ q ∈ S, q.Coprime 2 := by
    intro q hq
    apply Nat.coprime_two_right.mpr
    exact (hs q hq).odd_of_ne_two (by
      rintro rfl
      have hd := (Nat.mem_primeFactors.mp hq).2.1
      omega)
  have he := (abs_le.mp (left_error hs hc (phase n) (r^12))).1
  have hb : (2:ℝ)^S.card ≤ r := by exact_mod_cast small_tau hm ht
  have h₀ := (ratio_bounds hs).1
  have hn := nonneg_of_mul_nonneg_right (zero_le_one.trans h₀) (by positivity)
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right hb hn)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg (Nat.cast_nonneg (α:=ℝ) r) 11)
  have h₃ : 4*(r:ℝ)^10 ≤ (r:ℝ)^11 := by
    rw [pow_succ' (r:ℝ) 10]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
  have h₄ : (r:ℝ) ≤ (r:ℝ)^10 := by exact_mod_cast Nat.le_self_pow (by decide) _
  rw [Nat.cast_pow] at he
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [core_card,Nat.cast_pow]
  change (r:ℝ)^10 ≤ left S _ _
    _
  linarith only [he,hb,h₂,h₃,h₄,Nat.cast_nonneg (α:=ℝ) r]

end
end A262954.Shorten
