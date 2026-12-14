import Advanced
open OMA.S_oeis_a261302
namespace Investigation
theorem chain_lower_neighbor_composite {p j x C : ℕ} (hp : 3 ≤ p)
    (hc : JumpChain p j x C) : ¬ (3*x+C-2).Prime := by
  cases hc with
  | start =>
    intro hprime
    have hdiv : 3 ∣ 3*p+2-2 := ⟨p, by omega⟩
    rcases hprime.eq_one_or_self_of_dvd 3 hdiv with he | he <;> omega
  | @jump j x C prev d hd hprev hg =>
    obtain ⟨hC,_,_⟩ := jump_chain_basic prev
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
    have hge : 1 < g := hg
    intro hprime
    change Nat.Prime (3*A+(C+3*d+g+2)-2) at hprime
    have he : 3*A+(C+3*d+g+2)-2 = 3*A+C+3*d+g := by omega
    rw [he] at hprime
    rcases hprime.eq_one_or_self_of_dvd g hgD with he | he <;> omega

theorem candidate_lower_neighbor_composite (n : ℕ) (hn : 3 ≤ n) :
    ¬ (2*a n+2*n-1).Prime := by
  obtain ⟨s,j,x,C,d,hs,hzero,hchain,hd,hprev,hx,hindex⟩ := phase_decomposition n hn
  have hc := chain_lower_neighbor_composite (by omega : 3 ≤ 2*s+1) hchain
  have he : 2*a n+2*n-1 = 3*x+C-2 := by omega
  rwa [he]

theorem zero_lower_neighbor_composite (n : ℕ) (hn : 3 ≤ n) (hz : a n = 0) :
    ¬ (2*n-1).Prime := by
  simpa only [hz, Nat.mul_zero, Nat.zero_add] using candidate_lower_neighbor_composite n hn
end Investigation
#print axioms Investigation.zero_lower_neighbor_composite
