import Residual
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma MatchAt.lift_dvd (h : MatchAt s t u) {A B J : ℤ[X]}
    (he : radix s * B - radix t * A = C (p : ℤ) * J) :
    minpoly ℤ u ∣ J := by
  apply minpoly.isIntegrallyClosed_dvd h.integral
  have hz := congrArg (aeval u) he
  rw [map_sub, map_mul, map_mul, map_mul, radix_eval h.hs h.sn h.hu h.hv h.es,
    radix_eval h.ht h.tn h.hu h.hv h.et, zero_mul, zero_mul, sub_zero, aeval_C] at hz
  apply (mul_eq_zero.mp hz.symm).resolve_left
  have hp := (Fact.out : p.Prime).pos
  simp [hp.ne']

lemma MatchAt.lift_test (h : MatchAt s t u) {A B J : ℤ[X]}
    (he : radix s * B - radix t * A = C (p : ℤ) * J)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p) (hd : s.sum < 2*p)
    (hp : p ≤ s.sum+1) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree ∨
      (1-X)^(s.sum+1-p) ∣ red p J := by
  by_cases hz : (red p (minpoly ℤ u)).eval 1 = 0
  · have hv := (red_one p _).mp hz
    have hpos : 0 < s.sum := by have := (Fact.out : p.Prime).two_le; omega
    have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
      rw [radix_chunk hs hp]
      exact dvd_mul_right _ _
    have hh := ramified_factor h.left_dvd (once_radix hpos hd) hv hf
    exact Or.inr (hh.trans (Polynomial.map_dvd _ (h.lift_dvd he)))
  exact Or.inl (h.residual_bound hs ht hp (avoid_one hz).symm)

end
end Granvik
