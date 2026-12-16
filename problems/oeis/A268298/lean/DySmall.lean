import DyRates
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_six_calc {p : ℕ} (hp : p=79 ∨ p=127 ∨ p=175) :
    let P := 3*(p*2^6)
    1+(fastMag P p:ℤ)-fastSum P 1 6 + fastSum P 3 6 - 2*fastMag P 3 ≠ 0 := by
  rcases hp with rfl|rfl|rfl <;> decide +kernel

lemma dy_six {p : ℕ} (hp : p.Prime) (hh : p=79 ∨ p=127 ∨ p=175) :
    a (p*2^6) ≠ 1 := by
  have h := dy_six_calc hh
  simp only [fastSum_eq,fastMag_eq] at h
  rw [← dy_value hp (by decide : 2^6=4*16) (by decide) (by omega) rfl] at h
  exact sub_ne_zero.mp h

lemma dy_nine {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (he : p+1 = 9*a^2) :
    False := by
  let x := 3*a-1
  have hx : x+1=3*a := by unfold x;omega
  have h : p=x*(x+2) := by nlinarith
  have hd : x ∣ p := by rw [h];exact dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hd with hh|hh
  · omega
  · nlinarith

