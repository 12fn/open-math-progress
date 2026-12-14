import Mathlib
namespace A264946Proof
variable {K : Type*} [CommRing K]

set_option maxHeartbeats 2000000 in
theorem cube_recurrence (v r : K) (p : ℕ → K)
    (hp : ∀ n, p (n+3) = v*p (n+1)+2*r*p n) (n : ℕ) :
    (1) * p (n + 10) ^ 3 +
      (-2 * r) * p (n + 9) ^ 3 +
      (-2 * v^3) * p (n + 8) ^ 3 +
      (-24 * r^3) * p (n + 7) ^ 3 +
      (48 * r^4 - 8 * r^2 * v^3 + v^6) * p (n + 6) ^ 3 +
      (-40 * r^3 * v^3 + 2 * r * v^6) * p (n + 5) ^ 3 +
      (192 * r^6 + 32 * r^4 * v^3 - 4 * r^2 * v^6) * p (n + 4) ^ 3 +
      (-384 * r^7 + 160 * r^5 * v^3 - 8 * r^3 * v^6) * p (n + 3) ^ 3 +
      (64 * r^6 * v^3) * p (n + 2) ^ 3 +
      (-512 * r^9 + 128 * r^7 * v^3) * p (n + 1) ^ 3 +
      (1024 * r^10) * p (n + 0) ^ 3 = 0 := by
  have h3 := hp (n+0)
  have h4 := hp (n+1)
  have h5 := hp (n+2)
  have h6 := hp (n+3)
  have h7 := hp (n+4)
  have h8 := hp (n+5)
  have h9 := hp (n+6)
  have h10 := hp (n+7)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at h3 h4 h5 h6 h7 h8 h9 h10
  rw [h10, h9, h8, h7, h6, h5, h4, h3]
  ring
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section
variable {K : Type*} [CommRing K]

def doubledRow (u v : K) : ℕ → K
  | 0 => 3
  | 1 => 2*u
  | 2 => 4*v
  | n+3 => v*doubledRow u v (n+1)+2*doubledRow u v n

def cubeDenominator (v : K) : PowerSeries K :=
  C (1)*X^0 +
    C (-2)*X^1 +
    C (-2*v^3)*X^2 +
    C (-24)*X^3 +
    C (v^6 - 8*v^3 + 48)*X^4 +
    C (2*v^6 - 40*v^3)*X^5 +
    C (-4*v^6 + 32*v^3 + 192)*X^6 +
    C (-8*v^6 + 160*v^3 - 384)*X^7 +
    C (64*v^3)*X^8 +
    C (128*v^3 - 512)*X^9 +
    C (1024)*X^10

def cubeNumerator (u v : K) : PowerSeries K :=
  C (27)*X^0 +
    C (8*u^3 - 54)*X^1 +
    C (-16*u^3 + 10*v^3)*X^2 +
    C (-8*u^3*v^3 + 72*u^2*v^2 + 216*u*v - 128*v^3 - 432)*X^3 +
    C (-16*u^3*v^3 - 128*u^3 + 48*u^2*v^2 + 192*u*v^4 - 432*u*v - 37*v^6 - 216*v^3 + 864)*X^4 +
    C (-64*u^3*v^3 + 256*u^3 + 24*u^2*v^5 - 384*u^2*v^2 + 360*u*v^4 - 74*v^6 - 304*v^3)*X^5 +
    C (-128*u^3*v^3 + 48*u^2*v^5 + 576*u^2*v^2 - 48*u*v^4 - 1728*u*v - 44*v^6 + 176*v^3 + 1728)*X^6 +
    C (512*u^3 - 1536*u^2*v^2 + 672*u*v^4 + 3456*u*v - 88*v^6 - 864*v^3 - 3456)*X^7 +
    C (-1024*u^3 + 768*u^2*v^2 - 192*u*v^4 + 64*v^3)*X^8 +
    C (-128*v^3)*X^9

lemma cubeDenominator_factor (v : K) : cubeDenominator v =
    (1-2*X)*((1-2*X)^3-C (v^3)*X^2)*
      ((1+2*X+4*X^2)^3-C (v^3)*X^2*(1+2*X)^2) := by
  simp only [cubeDenominator, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  ring

set_option maxHeartbeats 4000000 in
lemma cube_generating_identity (u v : K) :
    cubeDenominator v * mk (fun n => doubledRow u v n ^ 3) = cubeNumerator u v := by
  ext n
  by_cases hn : n < 10
  · interval_cases n <;>
      simp only [cubeDenominator, cubeNumerator, add_mul, mul_assoc, map_add, coeff_C_mul,
        coeff_X_pow_mul', coeff_mk, coeff_X_pow] <;> norm_num [doubledRow] <;> ring
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+10 := ⟨n-10, by omega⟩
    have h := cube_recurrence v (1:K) (doubledRow u v) (fun _ => by simp only [doubledRow, mul_one]) m
    simp only [pow_one, one_pow, mul_one, Nat.add_zero, one_mul] at h
    simp only [cubeDenominator, cubeNumerator, add_mul, mul_assoc, map_add, coeff_C_mul,
      coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    simp only [show 0 ≤ m+10 by omega, show 1 ≤ m+10 by omega, show 2 ≤ m+10 by omega, show 3 ≤ m+10 by omega, show 4 ≤ m+10 by omega, show 5 ≤ m+10 by omega, show 6 ≤ m+10 by omega, show 7 ≤ m+10 by omega, show 8 ≤ m+10 by omega, show 9 ≤ m+10 by omega, show 10 ≤ m+10 by omega, if_true, show ¬m+10=0 by omega, show ¬m+10=1 by omega, show ¬m+10=2 by omega, show ¬m+10=3 by omega, show ¬m+10=4 by omega, show ¬m+10=5 by omega, show ¬m+10=6 by omega, show ¬m+10=7 by omega, show ¬m+10=8 by omega, show ¬m+10=9 by omega, if_false, mul_zero, add_zero, show m+10-0=m+10 by omega, show m+10-1=m+9 by omega, show m+10-2=m+8 by omega, show m+10-3=m+7 by omega, show m+10-4=m+6 by omega, show m+10-5=m+5 by omega, show m+10-6=m+4 by omega, show m+10-7=m+3 by omega, show m+10-8=m+2 by omega, show m+10-9=m+1 by omega, show m+10-10=m+0 by omega]
    convert h using 1 <;> ring
end
end A264946Proof
