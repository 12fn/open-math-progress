import Mathlib
namespace OMA.A274721.Quality
open UniqueFactorizationMonoid

theorem block_power {a b : ℕ} (h : 17*a^1000 < b^1000) :
    17^121*a^121000 < b^121000 := by
  have e : 17^121*a^(1000*121) < b^(1000*121) := by
    rw [pow_mul a,pow_mul b,← mul_pow]
    exact Nat.pow_lt_pow_left h (by decide)
  exact e

theorem quality_base {n : ℕ} (hn : 121000 ≤ n) :
    17^121 * (5^213)^n < ((17:ℕ)^121)^n := by
  induction n, hn using Nat.le_induction with
  | base => exact block_power (by decide +kernel)
  | succ n _ ih =>
    rw [pow_succ (5^213), pow_succ (17^121), ← mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_le ih (by decide) (by positivity)

theorem rad_bound {n x M : ℕ} (eq : x^2+1 = 17^n*M) :
    radical (x^2 * (x^2+1)) ∣ x * (17*M) := by
  rw [eq]
  exact radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
    (radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
      radical_dvd_self)))

theorem high {n x : ℕ} (hn : 121000 ≤ n) (hx : x < 5^n) (dx : 17^n ∣ x^2+1) :
    radical (x^2 * (x^2+1)) ^ 121 < (x^2+1)^75 := by
  obtain ⟨M,eq⟩ := dx
  have xp : 0 < x := by
    by_contra! h
    have le := Nat.le_of_dvd (by positivity : 0 < x^2+1) (show 17^n ∣ _ from ⟨M,eq⟩)
    rw [show x=0 by omega] at le
    exact (one_lt_pow₀ (by decide : 1 < (17:ℕ)) (by omega : n≠0)).not_ge (by simpa using le)
  have mp : 0 < M := Nat.pos_of_mul_pos_left (by rw [← eq]; positivity)
  let C := x^2+1
  let R := radical (x^2*C)
  have cl : C ≤ (5^n)^2 := Nat.pow_lt_pow_left hx (by decide)
  have bd : 17^n * R ≤ 17*x*C := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) (rad_bound eq)))
    unfold C; rw [eq]; exact le_of_eq (by ring)
  apply Nat.lt_of_mul_lt_mul_left (a:=(17^n)^121)
  calc
    (17^n)^121 * R^121 = (17^n*R)^121 := (mul_pow _ _ _).symm
    _ ≤ (17*x*C)^121 := Nat.pow_le_pow_left bd _
    _ = 17^121*(x^121*C^46)*C^75 := by ring
    _ ≤ 17^121*((5^n)^121*((5^n)^2)^46)*C^75 := by gcongr
    _ = 17^121*(5^213)^n*C^75 := by
      rw [← pow_mul (5^n), ← pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm n]
    _ < (17^121)^n*C^75 := Nat.mul_lt_mul_of_pos_right (quality_base hn)
      (by unfold C; positivity)
    _ = (17^n)^121*C^75 := by rw [← pow_mul,← pow_mul, Nat.mul_comm 121 n]


#print axioms OMA.A274721.Quality.high
