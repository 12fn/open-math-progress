import Check7
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

open OMA.S_oeis_a274721

def InWindow (n x : ℕ) : Prop :=
  (42/10:ℝ)^n < x ∧ x < limit5 n ∧ 17^n ∣ x^2+1 ∧ ¬17^(n+1) ∣ x^2+1

theorem window_iff : Exception n ↔ 105000000 < n ∧ ∃! x, InWindow n x := by
  constructor
  · intro he
    have hl := exception_large he
    obtain ⟨x,hx,dx,ex⟩ := (exception_iff_short he.1).mp he
    refine ⟨hl,x,⟨root_size hl dx,hx,dx,ex⟩,?_⟩
    rintro y ⟨_,hy,dy,_⟩
    have b := (limit_spec he.1).1
    have p : 2*5^n < (17:ℕ)^n := by
      have w : 2 < (3:ℕ)^n := lt_of_lt_of_le (by decide : 2 < (3:ℕ)^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        _ < 3^n * 5^n := Nat.mul_lt_mul_of_pos_right w (by positivity)
        _ ≤ 17^n := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) n
    by_contra ne
    have := root_sum (by decide) (by decide) (by omega) dy dx ne (by omega) (by omega)
    omega
  · rintro ⟨hl,x,⟨_,hx,dx,ex⟩,_⟩
    exact (exception_iff_short (by omega)).mpr ⟨x,hx,dx,ex⟩

theorem small_limit (hn : 1 < n) (h : (limit5 n : ℝ) ≤ (42/10:ℝ)^n) :
    a n = A034939 n ∨ a n = 5^n - A034939 n := by
  by_contra bad
  obtain ⟨_,x,⟨l,u,_⟩,_⟩ := window_iff.mp ⟨hn,bad⟩
  exact l.not_ge ((show (x:ℝ) < limit5 n by exact_mod_cast u).le.trans h)

theorem from_window (cover : ∀ n x : ℕ, 105000000 < n → ¬ InWindow n x) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  obtain ⟨l,x,hx,_⟩ := window_iff.mp ⟨hn,bad⟩
  exact cover n x l hx

end
end OMA.A274721.Bands
