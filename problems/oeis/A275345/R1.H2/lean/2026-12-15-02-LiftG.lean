import CoreG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def blockLift (s : Multiset ℕ) (p : ℕ) : ℤ[X] :=
  (1-X)^(p-1) - X^2 * chunk s p

lemma blockLift_red (s : Multiset ℕ) (p : ℕ) :
    red p (blockLift s p) = residual s p := by
  simp [red, blockLift, residual]

lemma p_dvd_red {p : ℕ} {J : ℤ[X]} (h : red p J = 0) : C (p : ℤ) ∣ J := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  have hi := congrArg (fun f => coeff f i) h
  simpa [red, coeff_map, ZMod.intCast_zmod_eq_zero_iff_dvd] using hi

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma first_lift (he : s.sum = t.sum) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1) :
    ∃ J : ℤ[X], radix s * blockLift t p - radix t * blockLift s p = C (p : ℤ) * J := by
  apply p_dvd_red
  change (radix s * _ - radix t * _).map (Int.castRingHom (ZMod p)) = 0
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  change red p (radix s) * red p (blockLift t p) - red p (radix t) * red p (blockLift s p) = 0
  rw [radix_chunk hs hp, radix_chunk ht (by rwa [← he]), ← he,
    blockLift_red, blockLift_red]
  unfold residual
  ring


lemma MatchAt.lift_bound (h : MatchAt s t u) {A B J : ℤ[X]}
    (he : radix s * B - radix t * A = C (p : ℤ) * J) :
    (minpoly ℤ u).natDegree ≤
      (gcd (gcd (red p (radix s)) (red p (radix t))) (red p J)).natDegree := by
  have hn : red p (radix s) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp [red, radix] at this
  have hd := dvd_gcd (dvd_gcd (h.red_dvd p) (h.flip.red_dvd p))
    (show red p (minpoly ℤ u) ∣ red p J from Polynomial.map_dvd _ (h.lift_dvd he))
  have hle := natDegree_le_of_dvd hd
    (ne_zero_of_dvd_ne_zero (ne_zero_of_dvd_ne_zero hn (gcd_dvd_left _ _)) (gcd_dvd_left _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hle

lemma MatchAt.block_test (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) :
    ∃ J : ℤ[X], radix s * blockLift t p - radix t * blockLift s p = C (p : ℤ) * J ∧
      (minpoly ℤ u).natDegree ≤
        (gcd (gcd (red p (radix s)) (red p (radix t))) (red p J)).natDegree ∧
      ((minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree ∨
        (1-X)^(s.sum+1-p) ∣ red p J) := by
  obtain ⟨J,hJ⟩ := first_lift h.hd hs ht hp
  exact ⟨J,hJ,h.lift_bound hJ,h.lift_test hJ hs ht hd hp⟩

end
end Granvik
