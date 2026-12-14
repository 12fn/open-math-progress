import DivBase5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma component {a b : ℤ} (hn : 0<n) (h : allowed a b n)
    (ha : (n:ℤ) ∣ a*x) (hb : (n:ℤ) ∣ b*x) (he : (n:ℤ)^2 ∣ x^2+y^2) :
    (n:ℤ) ∣ x := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases h₁ : n=1
    · simp [h₁]
    obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd h₁
    have hd := Int.natCast_dvd_natCast.mpr hqn
    obtain ⟨⟨X,rfl⟩,⟨Y,rfl⟩⟩ := first_component hq (h q hq hqn)
      (hd.trans ha) (hd.trans hb) ((pow_dvd_pow_of_dvd hd 2).trans he)
    obtain ⟨k,rfl⟩ := hqn
    have hk := Nat.pos_of_mul_pos_left hn
    have hk' : k<q*k := by nlinarith [hq.two_le]
    have h₀ : (q:ℤ)≠0 := by exact_mod_cast hq.ne_zero
    rw [Nat.cast_mul,mul_dvd_mul_iff_left h₀]
    apply ih k hk' hk (fun d hp hd => h d hp (dvd_mul_of_dvd_right hd _)) (y:=Y)
    · rwa [Nat.cast_mul,mul_left_comm a,mul_dvd_mul_iff_left h₀] at ha
    · rwa [Nat.cast_mul,mul_left_comm b,mul_dvd_mul_iff_left h₀] at hb
    rwa [Nat.cast_mul,mul_pow,mul_pow,mul_pow,← mul_add,
      mul_dvd_mul_iff_left (pow_ne_zero 2 h₀)] at he

end FourSquareRefinement.Sector
