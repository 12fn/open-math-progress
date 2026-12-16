import Second
open Finset OMA.S_oeis_a268298
namespace A268298

lemma sum_four_primes {x y z : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (ha : Nat.Coprime 4 x) (hb : (4*x).Coprime y) (hc : (4*x*y).Coprime z)
    (H : ℕ → ℕ → ℤ) :
    (∑ w ∈ (4*x*y*z).divisorsAntidiagonal, H w.1 w.2) =
      ∑ a ∈ range 3, ∑ b ∈ range 2, ∑ c ∈ range 2, ∑ d ∈ range 2,
        H (2^a*x^b*y^c*z^d) (2^(2-a)*x^(1-b)*y^(1-c)*z^(1-d)) := by
  have h1 : (∑ w ∈ (4*x*y*z).divisorsAntidiagonal, H w.1 w.2) =
      ∑ w ∈ (4*x*y).divisorsAntidiagonal, ∑ j ∈ range 2, H (w.1*z^j) (w.2*z^(1-j)) :=
    by simpa only [pow_one] using sum_prime_factor hz hc 1 H
  rw [h1]
  have h2 (A : ℕ → ℕ → ℤ) : (∑ w ∈ (4*x*y).divisorsAntidiagonal, A w.1 w.2) =
      ∑ w ∈ (4*x).divisorsAntidiagonal, ∑ j ∈ range 2, A (w.1*y^j) (w.2*y^(1-j)) :=
    by simpa only [pow_one] using sum_prime_factor hy hb 1 A
  have h3 (A : ℕ → ℕ → ℤ) : (∑ w ∈ (4*x).divisorsAntidiagonal, A w.1 w.2) =
      ∑ w ∈ Nat.divisorsAntidiagonal 4, ∑ j ∈ range 2, A (w.1*x^j) (w.2*x^(1-j)) :=
    by simpa only [pow_one] using sum_prime_factor hx ha 1 A
  have h4 (A : ℕ → ℕ → ℤ) : (∑ w ∈ Nat.divisorsAntidiagonal 4, A w.1 w.2) =
      ∑ j ∈ range 3, A (2^j) (2^(2-j)) := by
    simpa only [one_mul,show (2:ℕ)^2=4 by decide,show (2:ℕ)+1=3 by decide,Nat.divisorsAntidiagonal_one, sum_singleton] using
      sum_prime_factor Nat.prime_two (by decide : Nat.Coprime 1 2) 2 A
  rw [h2 (fun f g => ∑ j ∈ range 2,H (f*z^j) (g*z^(1-j))),
    h3 (fun f g => ∑ i ∈ range 2,∑ j ∈ range 2,H (f*y^i*z^j) (g*y^(1-i)*z^(1-j))),
    h4 (fun f g => ∑ b ∈ range 2,∑ c ∈ range 2,∑ d ∈ range 2,
      H (f*x^b*y^c*z^d) (g*x^(1-b)*y^(1-c)*z^(1-d)))]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma first_residue : combined 281 3 (4*5*7*67) ≡ 9273 [ZMOD (281:ℤ)^2] := by
  rw [combined,sum_four_primes (by decide : Nat.Prime 5) (by decide : Nat.Prime 7)
    (by decide : Nat.Prime 67) (by decide) (by decide) (by decide)
    (fun f g => combinedG 281 (3*g) f - combinedG 281 f (3*g))]
  simp only [sum_range_succ,sum_range_zero,combinedG,G,B,J,← exactF_eq]
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma second_residue : combined 67 9 (4*7*29*31) ≡ 1005 [ZMOD (67:ℤ)^2] := by
  rw [combined,sum_four_primes (by decide : Nat.Prime 7) (by decide : Nat.Prime 29)
    (by decide : Nat.Prime 31) (by decide) (by decide) (by decide)
    (fun f g => combinedG 67 (9*g) f - combinedG 67 f (9*g))]
  simp only [sum_range_succ,sum_range_zero,combinedG,G,B,J,← exactF_eq]
  decide +kernel

set_option maxRecDepth 5000 in
theorem first_example : a 2635780 - 1 ≡ 9273 [ZMOD (281:ℤ)^2] := by
  have h := combined_congruence (k := 0) (L := 4*5*7*67) (by decide : Nat.Prime 281)
    (by decide) (by decide) (by decide) (by decide)
  rw [show 3^0*(4*5*7*67*281)=2635780 by decide,show (3:ℕ)^(0+1)=3 by decide] at h
  exact h.trans first_residue

set_option maxRecDepth 5000 in
theorem second_example : a 5059572 - 1 ≡ 1005 [ZMOD (67:ℤ)^2] := by
  have h := combined_congruence (k := 1) (L := 4*7*29*31) (by decide : Nat.Prime 67)
    (by decide) (by decide) (by decide) (by decide)
  rw [show 3^1*(4*7*29*31*67)=5059572 by decide, show (3:ℕ)^(1+1)=9 by decide] at h
  exact h.trans second_residue
#print axioms first_example
#print axioms second_example
