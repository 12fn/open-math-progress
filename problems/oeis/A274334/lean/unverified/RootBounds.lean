import Scratch

namespace FourPositiveCubes

private theorem pair_cube_strict (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    a^3+b^3 < (a+b)^3 := by
  nlinarith [mul_pos (mul_pos ha hb) (add_pos ha hb)]

private theorem pair_cube_bound (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (a+b)^3 ≤ 4*(a^3+b^3) := by
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (add_nonneg ha hb)]

theorem roots_total_bounds (n w x y z : ℕ)
    (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : n^3=w^3+x^3+y^3+z^3) :
    n<w+x+y+z ∧ w+x+y+z<3*n := by
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  have hy' : (0:ℝ)<y := by exact_mod_cast hy
  have hz' : (0:ℝ)<z := by exact_mod_cast hz
  have hc' : (n:ℝ)^3=(w:ℝ)^3+(x:ℝ)^3+(y:ℝ)^3+(z:ℝ)^3 := by exact_mod_cast hc
  have h1 := pair_cube_strict w x hw' hx'
  have h2 := pair_cube_strict y z hy' hz'
  have h3 := pair_cube_strict ((w:ℝ)+x) ((y:ℝ)+z) (by positivity) (by positivity)
  have hlt : (n:ℝ)^3 < ((w:ℝ)+x+y+z)^3 := by nlinarith
  have hl : (n:ℝ) < (w:ℝ)+x+y+z := lt_of_pow_lt_pow_left₀ 3 (by positivity) hlt
  have h4 := pair_cube_bound w x (by positivity) (by positivity)
  have h5 := pair_cube_bound y z (by positivity) (by positivity)
  have h6 := pair_cube_bound ((w:ℝ)+x) ((y:ℝ)+z) (by positivity) (by positivity)
  have hu : ((w:ℝ)+x+y+z)^3 ≤ 16*(n:ℝ)^3 := by nlinarith
  have hn : 0<(n:ℝ)^3 := by rw [hc']; positivity
  have hup : (w:ℝ)+x+y+z < 3*(n:ℝ) := by
    by_contra h
    have hh : (3*(n:ℝ))^3 ≤ ((w:ℝ)+x+y+z)^3 := by gcongr; linarith
    nlinarith
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hup⟩

theorem cube_mod_three (n : ℕ) : n^3%3=n%3 := by
  have h : ∀ r : Fin 3, r.val^3%3=r.val := by decide
  rw [Nat.pow_mod]
  exact h ⟨n%3,Nat.mod_lt _ (by decide)⟩

theorem roots_total_mod_three (n w x y z : ℕ)
    (hc : n^3=w^3+x^3+y^3+z^3) :
    (w+x+y+z)%3=n%3 := by
  have h := congrArg (fun t : ℕ => t%3) hc
  simpa only [Nat.add_mod, cube_mod_three, Nat.mod_mod] using h.symm

theorem no_double_total_for_prime (p w x y z : ℕ) (hp : p.Prime) (hp3 : 3<p)
    (hc : p^3=w^3+x^3+y^3+z^3) : w+x+y+z ≠ 2*p := by
  intro hs
  have h := roots_total_mod_three p w x y z hc
  rw [hs] at h
  have hd : 3∣p := Nat.dvd_of_mod_eq_zero (by omega)
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega


theorem positive_sum_cube_strict (w x y z : ℝ)
    (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    w^3+x^3+y^3+z^3 < (w+x+y+z)^3 := by
  have h1 := pair_cube_strict w x hw hx
  have h2 := pair_cube_strict y z hy hz
  have h3 := pair_cube_strict (w+x) (y+z) (by positivity) (by positivity)
  nlinarith

theorem no_positive_decomposition_with_equal_total (n w x y z : ℝ)
    (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hs : w+x+y+z=n) : n^3 ≠ w^3+x^3+y^3+z^3 := by
  have h := positive_sum_cube_strict w x y z hw hx hy hz
  rw [hs] at h
  exact ne_of_gt h

end FourPositiveCubes
