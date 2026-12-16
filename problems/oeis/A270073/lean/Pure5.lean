import Auto5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

variable {a b c d x y : ZMod q} [Fact q.Prime]

lemma polar_one (h₂ : (2:ZMod q)≠0) (h₀ : d^2*y-b^2*x=0)
    (h₁ : (c-d)^2*y-(a-b)^2*x=0)
    (h₂' : (2*c-d)^2*y-(2*a-b)^2*x=0) :
    c^2*y-a^2*x=0 ∧ c*d*y-a*b*x=0 := by
  have he : c^2*y-a^2*x=0 := by
    apply mul_left_cancel₀ h₂
    linear_combination h₂'-2*h₁+h₀
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ h₂
  linear_combination he+h₀-h₁

lemma polar_two (h₂ : (2:ZMod q)≠0) (hz : c*b-a*d≠0) (h₀ : d^2*y-b^2*x=0)
    (h₁ : (c-d)^2*y-(a-b)^2*x=0)
    (h₂' : (2*c-d)^2*y-(2*a-b)^2*x=0) : x=0 ∧ y=0 := by
  obtain ⟨he,hh⟩ := polar_one h₂ h₀ h₁ h₂'
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    linear_combination -c^2*h₀+2*c*d*hh-d^2*he
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  linear_combination a^2*h₀-2*a*b*hh+b^2*he

lemma unit_z (hn : v.N=n) (hs : Squarefree n)
    (hx : (v.x:ZMod q)=0) (hy : (v.y:ZMod q)=0) (h : (v.N:ZMod q)=0) :
    (v.z:ZMod q)≠0 := by
  intro hz
  have hw : (v.w:ZMod q)=0 := by
    rw [N] at h
    push_cast at h
    simpa [hx,hy,hz] using h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy hz hw
  have hd : (q:ℤ)^2 ∣ (n:ℤ) := by
    rw [← hn,N]
    exact dvd_add (dvd_add (dvd_add (pow_dvd_pow_of_dvd hx 2)
      (pow_dvd_pow_of_dvd hy 2)) (pow_dvd_pow_of_dvd hz 2)) (pow_dvd_pow_of_dvd hw 2)
  have hd' : q^2 ∣ n := by exact_mod_cast hd
  exact (Fact.out : q.Prime).not_isUnit (hs q (by rwa [← sq]))

end FourSquareRefinement.Avoid
