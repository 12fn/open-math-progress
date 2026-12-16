import Rindex
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma round_distance {p A d t s : ℕ} (ha : 0 < A) (hd : 0 < d)
    (he : p = A*t + d*s) :
    t/d ≤ p/A/d ∧ A*(p/A/d - t/d) ≤ s + A := by
  have h : t ≤ p/A := (Nat.le_div_iff_mul_le ha).mpr (by rw [he,mul_comm]; omega)
  have hl := Nat.div_le_div_right h (c:=d)
  refine ⟨hl,?_⟩
  have h1 : A*(d*(p/A/d)) ≤ p := (Nat.mul_le_mul_left A (Nat.mul_div_le ..)).trans (Nat.mul_div_le ..)
  have h2 : t ≤ d*(t/d) + d := by
    have := Nat.mod_add_div t d
    have := Nat.mod_lt t hd
    omega
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [Nat.mul_sub,Nat.mul_sub]
  have h3 := Nat.mul_le_mul_left A h2
  have h4 : d*(A*(p/A/d)) ≤ d*(A*(t/d)) + d*(s+A) := by
    linarith only [h1,he,h3]
  omega

lemma round_index {p d b j t : ℕ} (hd : 2 < d) (hj : 2 ≤ j)
    (hj' : j*t = b.totient) (he : p + carmichael d*t = d*b) :
    t/d ≤ p/(j*d-carmichael d)/d ∧
    d*j*(p/(j*d-carmichael d)/d - t/d + 1) ≤ 2*((b-b.totient)+d*j) := by
  have hl := lam_le_self (by omega : 0 < d)
  have hi := Nat.mul_le_mul_right d hj
  let A := j*d-carmichael d
  have ha : 0 < A := by unfold A; omega
  have hp : p = A*t + d*(b-b.totient) := by
    have h1 := Nat.sub_add_cancel (Nat.totient_le b)
    have h2 : A + carmichael d = j*d := by unfold A; omega
    linarith only [he,congrArg (d * ·) h1,congrArg (· * t) h2,congrArg (d * ·) hj']
  obtain ⟨h1,h2⟩ := round_distance ha (by omega) hp
  refine ⟨h1,?_⟩
  have h3 : d*j ≤ 2*A := by rw [mul_comm]; unfold A; omega
  rw [mul_add,mul_one]
  change d*j*(p/A/d - t/d) + d*j ≤ _
  -- With the factor two, use jd = A + L to bound the rounding cost.
  have h6 : d*j*(p/A/d - t/d) ≤ 2*(b-b.totient)+d*j := by
    by_cases h : p/A/d - t/d = 0
    · rw [h,mul_zero]; omega
    have hh := Nat.mul_le_mul_right (p/A/d - t/d - 1) h3
    rw [Nat.mul_sub _ _ 1,Nat.mul_sub _ _ 1,mul_one,mul_one,mul_assoc 2 A] at hh
    omega
  omega
#print axioms round_distance
#print axioms round_index
end OMA.A277312
