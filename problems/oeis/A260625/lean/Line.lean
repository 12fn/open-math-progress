import Mathlib
namespace FourSquares13

lemma simple_root {a b c d e f g h : ℕ} (ha : 0 < a)
    (hs : ∀ t : ℕ, IsSquare ((a*t+b)*((c*t+d)*(e*t+f)*(g*t+h)))) :
    a*d = c*b ∨ a*f = e*b ∨ a*h = g*b := by
  by_contra! bad
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (a+a*d+c*b+a*f+e*b+a*h+g*b+1)
  have : Fact p.Prime := ⟨hpr⟩
  have hap : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt ha (by omega)
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne,ZMod.natCast_eq_zero_iff]
  let t := (-(b : ZMod p) / a).val
  have ht : p ∣ a*t+b := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [t,mul_div_cancel₀ _ ha0]
  have avoid {s u v : ℕ} (hsu : p ∣ a*s+b)
      (hv : a*v < p) (hu : u*b < p) (hne : a*v ≠ u*b) :
      Nat.Coprime p (u*s+v) := by
    rw [hpr.coprime_iff_not_dvd]
    intro hd
    apply hne
    apply Nat.ModEq.eq_of_lt_of_lt _ hv hu
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [← ZMod.natCast_eq_zero_iff] at hsu hd
    push_cast at *
    linear_combination (a : ZMod p)*hd - (u : ZMod p)*hsu
  have hit (s : ℕ) (hsu : p ∣ a*s+b) : p^2 ∣ a*s+b := by
    have hc := avoid hsu (by omega) (by omega) bad.1
    have he := avoid hsu (by omega) (by omega) bad.2.1
    have hg := avoid hsu (by omega) (by omega) bad.2.2
    obtain ⟨r,hr⟩ := hs s
    have hpr' : p ∣ r := hpr.dvd_of_dvd_pow (n:=2)
      (by rw [sq, ← hr]; exact hsu.mul_right _)
    apply (((hc.mul_right he).mul_right hg).pow_left 2).dvd_of_dvd_mul_right
    rw [hr, ← sq]
    exact pow_dvd_pow_of_dvd hpr' _
  have hs' := hit (t+p) (by rw [show a*(t+p)+b = a*t+b+p*a by ring]
                            exact dvd_add ht (dvd_mul_right p a))
  rw [show a*(t+p)+b = a*t+b+p*a by ring] at hs'
  have hd := (Nat.dvd_add_iff_right (hit t ht)).mpr hs'
  rw [sq] at hd
  exact hap (Nat.dvd_of_mul_dvd_mul_left hpr.pos hd)

lemma affine_pair {a b c d e f i j k : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hi : 0 < i) (hj : 0 < j)
    (hs : ∀ t : ℕ, IsSquare ((a*t+b)*(c*t+d)*(e*t+f)*
      ((i*a+j*c+k*e)*t+(i*b+j*d+k*f)))) :
    a*d = c*b := by
  have hX := simple_root (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
    (g:=i*a+j*c+k*e) (h:=i*b+j*d+k*f) ha (fun t => by
      simpa only [mul_assoc] using hs t)
  have hY := simple_root (b:=d) (c:=a) (d:=b) (e:=e) (f:=f)
    (g:=i*a+j*c+k*e) (h:=i*b+j*d+k*f) hc (fun t => by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hs t)
  rcases hX with h|h|h
  · exact h
  · rcases hY with g|g|g
    · exact g.symm
    · apply Nat.eq_of_mul_eq_mul_left he
      linear_combination c*h - a*g
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < i*a + k*e by positivity)
      linear_combination c*k*h - a*g
  · rcases hY with g|g|g
    · exact g.symm
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < j*c+k*e by positivity)
      linear_combination c*h - a*k*g
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < i*a+j*c+k*e by positivity)
      linear_combination c*h - a*g

theorem affine_rigidity {a b c d e f : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hs : ∀ t : ℕ, IsSquare (((a*t+b)+3*(c*t+d)+13*(e*t+f))*
      (a*t+b)*(c*t+d)*(e*t+f))) :
    a*d = c*b ∧ a*f = e*b := by
  constructor
  · apply affine_pair (e:=e) (f:=f) (k:=13) ha hc he
      (by decide : 0 < 1) (by decide : 0 < 3)
    intro t
    convert hs t using 1
    ring
  · apply affine_pair (e:=c) (f:=d) (k:=3) ha he hc
      (by decide : 0 < 1) (by decide : 0 < 13)
    intro t
    convert hs t using 1
    ring


lemma normalize_ray {a c e x y z : ℕ} (ha : 0 < a)
    (h1 : a*y=c*x) (h2 : a*z=e*x) :
    ∃ D v : ℕ, D ≤ a^2+c^2+e^2 ∧ x^2+y^2+z^2 = D*v^2 := by
  obtain ⟨g,r,v,hg,hc,hra,hvx⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left x ha)
  have hr : 0 < r := Nat.pos_of_ne_zero (fun he => by simp [he] at hra; omega)
  have h1' : r*y=c*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hra,hvx] at h1
    linear_combination h1
  have h2' : r*z=e*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hra,hvx] at h2
    linear_combination h2
  obtain ⟨C,hC⟩ := hc.dvd_of_dvd_mul_right (show r ∣ c*v from ⟨y,h1'.symm⟩)
  obtain ⟨E,hE⟩ := hc.dvd_of_dvd_mul_right (show r ∣ e*v from ⟨z,h2'.symm⟩)
  rw [hC,mul_assoc] at h1'
  rw [hE,mul_assoc] at h2'
  have hy := Nat.eq_of_mul_eq_mul_left hr h1'
  have hz := Nat.eq_of_mul_eq_mul_left hr h2'
  refine ⟨g^2+C^2+E^2,v,?_,by rw [hvx,hy,hz]; ring⟩
  rw [hra,hC,hE]
  have bound (b : ℕ) : b^2 ≤ (r*b)^2 :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hr) _
  exact Nat.add_le_add (Nat.add_le_add (bound g) (bound C)) (bound E)

end FourSquares13
