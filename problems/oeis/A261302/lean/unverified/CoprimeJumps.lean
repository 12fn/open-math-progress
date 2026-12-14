import Advanced
open OMA.S_oeis_a261302
namespace Investigation

theorem jump_coprime_candidate (x C d : ℕ) (hd : d < x)
    (hodd : Odd (3*x+C)) :
    Nat.Coprime (Nat.gcd (x-d) (3*x+C))
      (3*(x-d-Nat.gcd (x-d) (3*x+C))+C+3*d+Nat.gcd (x-d) (3*x+C)+2) := by
  let g := Nat.gcd (x-d) (3*x+C)
  let A := x-d-g
  have hgd : g ∣ A := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_refl g)
  have hgC : g ∣ C+3*d := by
    have hm := dvd_mul_of_dvd_right (Nat.gcd_dvd_left (x-d) (3*x+C)) 3
    have hs := Nat.dvd_sub (Nat.gcd_dvd_right (x-d) (3*x+C)) hm
    simpa only [show (3*x+C)-3*(x-d) = C+3*d by omega] using hs
  have hgD : g ∣ 3*A+C+3*d+g := by
    have hm := dvd_mul_of_dvd_right hgd 3
    have he : 3*A+C+3*d+g = (3*A+(C+3*d))+g := by omega
    rw [he]
    exact dvd_add (dvd_add hm hgC) (dvd_refl g)
  have hgo : Odd g := Odd.of_dvd_nat hodd (Nat.gcd_dvd_right _ _)
  exact (Nat.coprime_add_iff_right hgD).mpr hgo.coprime_two_right

theorem consecutive_jump_gcds_coprime (x C d e : ℕ) (hd : d < x)
    (hodd : Odd (3*x+C)) :
    let g := Nat.gcd (x-d) (3*x+C)
    Nat.Coprime g (Nat.gcd (x-d-g-e) (3*(x-d-g)+C+3*d+g+2)) := by
  dsimp only
  exact (jump_coprime_candidate x C d hd hodd).of_dvd_right (Nat.gcd_dvd_right _ _)
end Investigation
#print axioms Investigation.consecutive_jump_gcds_coprime
