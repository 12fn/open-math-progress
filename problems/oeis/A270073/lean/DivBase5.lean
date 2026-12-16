import Congruence5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

def allowed (a b : ℤ) (n : ℕ) :=
  ∀ q : ℕ, q.Prime → q ∣ n → (q:ℤ) ∣ a → (q:ℤ) ∣ b → q%4≠1

lemma prime_component {q : ℕ} (hq : q.Prime) (hq' : q%4≠1)
    (hd : (q:ℤ)^2 ∣ x^2+y^2) : (q:ℤ) ∣ x := by
  rcases hq.eq_two_or_odd with rfl|ho
  · norm_num at hd ⊢
    have := powers x
    have := powers y
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hh : (q:ℤ) ∣ x^2+y^2 := (dvd_pow_self _ (by decide : 2≠0)).trans hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hh ⊢
  push_cast at hh
  have h₃ : q%4=3 := by omega
  exact (Circle.anis h₃ hh).1

lemma first_component {q : ℕ} {a b : ℤ} (hq : q.Prime)
    (h : (q:ℤ) ∣ a → (q:ℤ) ∣ b → q%4≠1)
    (ha : (q:ℤ) ∣ a*x) (hb : (q:ℤ) ∣ b*x) (he : (q:ℤ)^2 ∣ x^2+y^2) :
    (q:ℤ) ∣ x ∧ (q:ℤ) ∣ y := by
  have hp := Nat.prime_iff_prime_int.mp hq
  have hx : (q:ℤ) ∣ x := by
    by_contra he'
    exact he' (prime_component hq (h ((hp.dvd_mul.mp ha).resolve_right he')
      ((hp.dvd_mul.mp hb).resolve_right he')) he)
  have hq' : (q:ℤ)^2 ∣ y^2 := (dvd_add_right (pow_dvd_pow_of_dvd hx 2)).mp he
  exact ⟨hx,(Int.pow_dvd_pow_iff (by decide : 2≠0)).mp hq'⟩

end FourSquareRefinement.Sector
