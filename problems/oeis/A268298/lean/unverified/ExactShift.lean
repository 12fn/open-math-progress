import ExactTwo
open Finset OMA.S_oeis_a268298
namespace A268298


lemma exactTwo_mul {s t : ℕ} {x y : ℤ} (hx : exactTwo x s) (hy : exactTwo y t) :
    exactTwo (x*y) (s+t) := by
  rw [exactTwo_iff,pow_add]
  have h := ((exactTwo_iff.mp hy).scale ((2:ℤ)^s))
  rw [mul_comm y,mul_comm ((2:ℤ)^t)] at h
  exact ((exactTwo_iff.mp hx).scale y).trans Nat.prime_two h

lemma exactTwo_div {s t : ℕ} {x y : ℤ} (hx : exactTwo x s) (hxy : exactTwo (x*y) (s+t)) :
    exactTwo y t := by
  rw [exactTwo_iff,pow_add] at hxy
  have h := ((exactTwo_iff.mp hx).symm.scale y).trans Nat.prime_two hxy
  rw [mul_comm ((2:ℤ)^s),mul_comm ((2:ℤ)^s)] at h
  exact exactTwo_iff.mpr (.cancel h (by positivity))

lemma exactTwo_rel {s : ℕ} {x y : ℤ} (hr : RelUnit 2 1 x y) (hy : exactTwo y s) :
    exactTwo x s := exactTwo_iff.mpr (hr.trans Nat.prime_two (exactTwo_iff.mp hy))

lemma exactTwo_pow (s : ℕ) : exactTwo ((2:ℤ)^s) s :=
  exactTwo_iff.mpr (.refl Nat.prime_two _)

lemma exactTwo_unit {x : ℤ} (hx : ¬2 ∣ x) : exactTwo x 0 := by simpa [exactTwo] using hx

lemma exactTwo_scale {x : ℤ} {s t : ℕ} (he : exactTwo x s) (i : ℕ) (h : s+i=t) :
    exactTwo ((2:ℤ)^i*x) t := by
  rw [← h,add_comm]
  exact exactTwo_mul (exactTwo_pow _) he

lemma exactTwo_bump {x y : ℤ} {s : ℕ} (hx : exactTwo x s) (hy : (2:ℤ)^(s+1) ∣ x+y) :
    exactTwo y s := by
  apply exactTwo_move (exactTwo_neg.mpr hx)
  rw [Int.modEq_iff_dvd,sub_neg_eq_add,add_comm y]
  exact hy

