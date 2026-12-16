import Constraints
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def residual (s : Multiset ℕ) (p : ℕ) : (ZMod p)[X] :=
  (1-X)^(p-1) - X^2 * red p (chunk s p)

lemma residual_ne (s : Multiset ℕ) (p : ℕ) [Fact p.Prime] : residual s p ≠ 0 := by
  intro h
  have h0 := congrArg (eval 0) h
  simp [residual] at h0

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma MatchAt.gcd_bound (h : MatchAt s t u) :
    (minpoly ℤ u).natDegree ≤ (gcd (red p (radix s)) (red p (radix t))).natDegree := by
  have hn : red p (radix s) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp [red, radix] at this
  have hd := natDegree_le_of_dvd (dvd_gcd (h.red_dvd p) (h.flip.red_dvd p))
    (ne_zero_of_dvd_ne_zero hn (gcd_dvd_left _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hd

lemma MatchAt.residual_bound (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1)
    (hc : IsCoprime (red p (minpoly ℤ u)) (1-X)) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree := by
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs hp] at l
  rw [radix_chunk ht (by rwa [← h.hd])] at r
  have hv : red p (minpoly ℤ u) ∣ gcd (residual s p) (residual t p) :=
    dvd_gcd (hc.pow_right.dvd_of_dvd_mul_left l) (hc.pow_right.dvd_of_dvd_mul_left r)
  have hd := natDegree_le_of_dvd hv
    (ne_zero_of_dvd_ne_zero (residual_ne s p) (gcd_dvd_left _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hd

lemma MatchAt.residual_test (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree ∨
    (weighted s p = weighted t p ∧ s.sum+1-p ≤ (minpoly ℤ u).natDegree) := by
  by_cases hc : IsCoprime (red p (minpoly ℤ u)) (1-X)
  · exact Or.inl (h.residual_bound hs ht hp hc)
  have hz : (red p (minpoly ℤ u)).eval 1 = 0 :=
    by_contra fun hn => hc (avoid_one hn).symm
  exact Or.inr ⟨h.weights hs ht hd hp ((red_one p _).mp hz),
    le_of_not_gt (fun hg => hc (h.small_avoid hs hd hg))⟩


lemma MatchAt.straddle (h : MatchAt s t u) {a : ℕ} (ha : a ∈ s) (ha' : p ≤ a)
    (ht : ∀ e ∈ t, e < p) (hd : s.sum < 2*p) :
    (minpoly ℤ u).natDegree ≤ (gcd (red p (radix s)) (residual t p)).natDegree := by
  have hp := (Fact.out : p.Prime)
  have hle := Multiset.le_sum_of_mem ha
  have hpos : 0 < s.sum := hp.pos.trans_le (ha'.trans hle)
  have hden : (p : ℤ) ∣ (denominator s : ℤ) := by
    obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
    have hv : p ∣ denominator (a ::ₘ r) := by
      rw [denominator, Multiset.map_cons, Multiset.prod_cons]
      exact dvd_mul_of_dvd_left (hp.dvd_factorial.mpr ha') _
    exact_mod_cast hv
  have hc : IsCoprime (red p (minpoly ℤ u)) (1-X) := by
    apply IsCoprime.symm
    apply avoid_one
    intro hz
    have hq := (red_one p _).mp hz
    obtain ⟨r,hr⟩ := h.left_dvd
    have hv : (p : ℤ) ∣ (radix s).eval 1 := by
      rw [hr, eval_mul]
      exact dvd_mul_of_dvd_left hq _
    have hbad := mul_dvd_mul hv hden
    rw [radix_at_one hpos, Int.dvd_neg, ← sq] at hbad
    exact large_prime_once hd (by exact_mod_cast hbad)
  have hr := h.flip.red_dvd p
  rw [radix_chunk ht (by rw [← h.hd]; omega)] at hr
  have hv : red p (minpoly ℤ u) ∣ gcd (red p (radix s)) (residual t p) :=
    dvd_gcd (h.red_dvd p) (hc.pow_right.dvd_of_dvd_mul_left hr)
  have hg := natDegree_le_of_dvd hv
    (ne_zero_of_dvd_ne_zero (residual_ne t p) (gcd_dvd_right _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hg

end
end Granvik
