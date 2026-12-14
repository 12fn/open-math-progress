import Mathlib

namespace Minicube

-- Representation count in A270469, copied from the statement.
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ × ℕ × ℤ | x.2.2 ≠ 0 ∧
    (x.1 : ℤ) ^ 3 + (x.2.1 : ℤ) * ((x.2.1 : ℤ) + 1) + x.2.2 * (3 * x.2.2 + 2) = (n : ℤ)}

def shift (t : ℤ) := 182*t^9 + 3402*t^3

lemma pair_expansion (t x y z : ℤ) :
    shift t + (18*t)^3 * (x^3 + y*(y+1) + z*(3*z+2)) =
    (18*t*x)^3 + (3*t^3 + 9*(2*y+1))^3 + (3*t^3 - 9*(2*y+1))^3 +
    (4*t^3 + 9*(3*z+1))^3 + (4*t^3 - 9*(3*z+1))^3 := by
  unfold shift
  ring

lemma no_zero_cube_mod (a b : ZMod 25) : a^2 + 3*b^2 ≠ 5 := by
  revert a b
  decide +kernel

lemma cube_pos (m : ℕ) (hm : (m : ZMod 25) = 4) (x y : ℕ) (z : ℤ)
    (h : (x : ℤ)^3 + y*((y : ℤ)+1) + z*(3*z+2) = (m : ℤ)) : 0 < (x : ℤ) := by
  by_contra! hx
  have h0 : (x : ℤ) = 0 := by omega
  rw [h0] at h
  have he : (6*z+2)^2 + 3*(2*(y:ℤ)+1)^2 = 12*(m : ℤ)+7 := by
    rw [← h]
    ring
  have hc := congrArg (Int.cast : ℤ → ZMod 25) he
  push_cast at hc
  rw [hm] at hc
  apply no_zero_cube_mod (6*(z : ZMod 25)+2) (2*(y : ZMod 25)+1)
  exact hc.trans (by decide)

lemma pair_pos {u v t : ℤ} (ht : 0 < t)
    (h : (3*t^3+u)^3 + (3*t^3-u)^3 + (4*t^3+v)^3 + (4*t^3-v)^3 ≤ 192*t^9) :
    0 < 3*t^3+u ∧ 0 < 3*t^3-u ∧ 0 < 4*t^3+v ∧ 0 < 4*t^3-v := by
  have hu : 0 ≤ t^3*u^2 := by positivity
  have hv : 0 ≤ t^3*v^2 := by positivity
  have h9 : 0 < t^9 := by positivity
  have hu' : u^2 < (3*t^3)^2 := by
    by_contra! h'
    linarith only [h, h9, hv, mul_le_mul_of_nonneg_left h' (show 0 ≤ t^3 by positivity)]
  have hv' : v^2 < (4*t^3)^2 := by
    by_contra! h'
    linarith only [h, h9, hu, mul_le_mul_of_nonneg_left h' (show 0 ≤ t^3 by positivity)]
  have h1 := (sq_lt_sq₀ (abs_nonneg u) (show 0 ≤ 3*t^3 by positivity)).mp
    (by rwa [sq_abs])
  have h2 := (sq_lt_sq₀ (abs_nonneg v) (show 0 ≤ 4*t^3 by positivity)).mp
    (by rwa [sq_abs])
  rw [abs_lt] at h1 h2
  omega


lemma choose_index {N t r s : ℤ} (ht : 0 < t) (hr : 0 < r) (hr' : r < 2*t^3)
    (hN : 191*t^9 ≤ N) (hs : 3402*t^3 + s^3 < t^9)
    (h : N-r^3-s^3 ≡ shift t + 4*(18*t)^3 [ZMOD 25*(18*t)^3]) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ZMod 25) = 4 ∧
      N - r^3 - s^3 = shift t + (18*t)^3*(m:ℤ) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have he : N - r^3 - s^3 = shift t + (18*t)^3*(4 + 25*k) := by
    linarith only [hk]
  have hp : 0 < (18*t)^3*(4+25*k) := by
    unfold shift at he
    linarith only [he, hs, hN, pow_lt_pow_left₀ hr' hr.le (show 3 ≠ 0 by decide)]
  have hk' : 0 < 4 + 25*k := pos_of_mul_pos_right hp (by positivity)
  refine ⟨(4 + 25*k).toNat, by omega, ?_, by rwa [Int.toNat_of_nonneg hk'.le]⟩
  have hc : (((4 + 25*k).toNat : ℕ) : ℤ) = 4 + 25*k := Int.toNat_of_nonneg hk'.le
  have hc' := congrArg (Int.cast : ℤ → ZMod 25) hc
  push_cast at hc'
  simpa [show (25 : ZMod 25) = 0 by decide] using hc'

def SixPositiveCubes (n : ℤ) : Prop :=
  ∃ x₁ x₂ x₃ x₄ x₅ x₆ : ℤ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧ 0 < x₄ ∧
    0 < x₅ ∧ 0 < x₆ ∧ n = x₁^3+x₂^3+x₃^3+x₄^3+x₅^3+x₆^3

theorem minicube_of_parameters (sun : ∀ m : ℕ, 1 ≤ m → 0 < a m)
    {N t r s : ℤ} (ht : 0 < t) (hr : 0 < r) (hr' : r < 2*t^3)
    (hN : 191*t^9 ≤ N) (hN' : N ≤ 192*t^9) (hs : 3402*t^3 + s^3 < t^9)
    (hs' : 0 < s)
    (h : N-r^3-s^3 ≡ shift t + 4*(18*t)^3 [ZMOD 25*(18*t)^3]) :
    SixPositiveCubes (N-s^3) := by
  obtain ⟨m, hm, h4, he⟩ := choose_index ht hr hr' hN hs h
  have ha := sun m hm
  unfold a at ha
  obtain ⟨⟨x,y,z⟩, _, hxyz⟩ := Set.nonempty_of_ncard_ne_zero ha.ne'
  simp only at hxyz
  have hx := cube_pos m h4 x y z hxyz
  rw [← hxyz, pair_expansion] at he
  have hp := pair_pos (u := 9*(2*(y:ℤ)+1)) (v := 9*(3*z+1)) ht
    (by linarith only [he, hN', show 0 < (18*t*(x:ℤ))^3 by positivity,
       show 0 < r^3 by positivity, show 0 < s^3 by positivity])
  exact ⟨r, 18*t*(x:ℤ), _, _, _, _, hr, by positivity, hp.1, hp.2.1, hp.2.2.1,
    hp.2.2.2, by linarith only [he]⟩


lemma mod_nine_cover (n : ZMod 9) :
    ∃ c : ZMod 9, (c = 1 ∨ c = 2) ∧ ∃ r w : ZMod 9,
      r^3 + w^9 + 182*(-c)^9 + 3402*(-c)^3 = n ∧ r^3 ≠ 0 := by
  revert n
  decide +kernel

lemma mod_twenty_five_cover (n : ZMod 25) :
    ∃ r w : ZMod 25, r^3 + w^9 = n := by
  revert n
  decide +kernel

lemma net_error :
    (1 : ℚ)/2^21 + 20/10000^2 < 1/(2 * 25 * 18^3) := by norm_num

theorem ninth_power_of_parameters (sun : ∀ m : ℕ, 1 ≤ m → 0 < a m)
    {N t r w : ℤ} (ht : 0 < t) (hr : 0 < r) (hr' : r < 2*t^3)
    (hN : 191*t^9 ≤ N) (hN' : N ≤ 192*t^9) (hw : 3402*t^3 + w^9 < t^9)
    (hw' : 0 < w)
    (h : N-r^3-w^9 ≡ shift t + 4*(18*t)^3 [ZMOD 25*(18*t)^3]) :
    SixPositiveCubes (N-w^9) := by
  have hpow : w^9 = (w^3)^3 := by ring
  rw [hpow] at hw h ⊢
  exact minicube_of_parameters sun ht hr hr' hN hN' hw (by positivity) h

#print axioms ninth_power_of_parameters
#print axioms mod_nine_cover
#print axioms mod_twenty_five_cover
#print axioms net_error
end Minicube
