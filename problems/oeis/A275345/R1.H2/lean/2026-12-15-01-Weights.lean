import Gap
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma red_value (p : ℕ) (q : ℤ[X]) : (red p q).eval 1 = ((q.eval 1 : ℤ) : ZMod p) := by
  simpa [red] using eval_map_apply (p := q) (Int.castRingHom (ZMod p)) 1

lemma red_split {Q R : ℤ[X]} {H : (ZMod p)[X]}
    (hp : ∀ e ∈ s, e < p) (hd : p ≤ s.sum+1)
    (hq : radix s = Q*R) (hH : red p Q = (1-X)^(s.sum+1-p) * H) :
    -(red p (chunk s p)).eval 1 = H.eval 1 * ((R.eval 1 : ℤ) : ZMod p) := by
  have h := radix_chunk hp hd
  rw [hq, show red p (Q*R) = red p Q * red p R from Polynomial.map_mul _,
    hH, mul_assoc] at h
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have he := congrArg (eval 1) (mul_left_cancel₀ (pow_ne_zero _ hx) h)
  have hp' : p-1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  rw [eval_mul, red_value, eval_sub, eval_pow, eval_sub, eval_one, eval_X, sub_self,
    zero_pow hp', eval_mul, eval_pow, eval_X, one_pow, one_mul, zero_sub] at he
  exact he.symm

def weighted (s : Multiset ℕ) (p : ℕ) : ZMod p :=
  (red p (chunk s p)).eval 1 * (denominator s : ZMod p)

lemma MatchAt.weights (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) (hv : (p : ℤ) ∣ (minpoly ℤ u).eval 1) :
    weighted s p = weighted t p := by
  have hpos : 0 < s.sum := by have := (Fact.out : p.Prime).two_le; omega
  have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
    rw [radix_chunk hs hp]
    exact dvd_mul_right _ _
  obtain ⟨H,hH⟩ := ramified_factor h.left_dvd (once_radix hpos hd) hv hf
  obtain ⟨R,hR⟩ := h.left_dvd
  obtain ⟨S,hS⟩ := h.flip.left_dvd
  have he := red_split hs hp hR hH
  rw [h.hd] at hH hp
  have he' := red_split ht hp hS hH
  have hr := radix_at_one hpos
  have ht' := radix_at_one (show 0 < t.sum by rwa [← h.hd])
  rw [hR, eval_mul, mul_assoc, h.hd] at hr
  rw [hS, eval_mul, mul_assoc] at ht'
  have hn : (minpoly ℤ u).eval 1 ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hr
    have : (0 : ℤ) < t.sum.factorial := by positivity
    omega
  have hev := mul_left_cancel₀ hn (hr.trans ht'.symm)
  have hc := congrArg (Int.castRingHom (ZMod p)) hev
  simp only [map_mul, Int.coe_castRingHom, Int.cast_natCast] at hc
  unfold weighted
  apply neg_injective
  rw [← neg_mul, ← neg_mul, he, he', mul_assoc, mul_assoc, hc]


lemma MatchAt.mismatch (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) (hw : weighted s p ≠ weighted t p) :
    red p (minpoly ℤ u) ∣ red p (chunk s p) - red p (chunk t p) := by
  have hc : IsCoprime (red p (minpoly ℤ u)) (1-X) := by
    apply IsCoprime.symm
    apply avoid_one
    exact fun hz => hw (h.weights hs ht hd hp ((red_one p _).mp hz))
  have hx : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs hp] at l
  rw [radix_chunk ht (by rwa [← h.hd]), ← h.hd] at r
  have hm := dvd_sub (hc.pow_right.dvd_of_dvd_mul_left r) (hc.pow_right.dvd_of_dvd_mul_left l)
  rw [sub_sub_sub_cancel_left, ← mul_sub] at hm
  exact hx.pow_right.dvd_of_dvd_mul_left hm

lemma MatchAt.mismatch_bound (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p) (hp : p ≤ s.sum+1)
    (hw : weighted s p ≠ weighted t p) (hne : red p (chunk s p) ≠ red p (chunk t p)) :
    (minpoly ℤ u).natDegree + min a b + 2 ≤ p := by
  have hdiv := h.mismatch (fun e he => lt_of_le_of_lt (hsa e he) hpa)
    (fun e he => lt_of_le_of_lt (htb e he) hpb) hd hp hw
  have hx : X ∣ red p (chunk s p) - red p (chunk t p) := by
    rw [X_dvd_iff, coeff_sub, chunk_coeff, chunk_coeff]
    simp [counts,sigPolyVal_one]
  have hc : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have hle := natDegree_le_of_dvd (hc.mul_dvd hdiv hx) (sub_ne_zero.mpr hne)
  have hm := minpoly.monic h.integral
  rw [natDegree_mul (show red p (minpoly ℤ u) ≠ 0 from (hm.map _).ne_zero) X_ne_zero,
    natDegree_X, red, hm.natDegree_map] at hle
  have hle' := hle.trans (natDegree_sub_le _ _)
  rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hle'
  omega

lemma MatchAt.near_prime (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p) (hp : p ≤ s.sum+1)
    (hnear : p ≤ min a b + 3) (hne : a ≠ b) : weighted s p = weighted t p := by
  by_contra hw
  have hdiff : red p (chunk s p) ≠ red p (chunk t p) := by
    intro he
    have hh := congrArg natDegree he
    rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hh
    omega
  have hg := h.mismatch_bound ha hb hsa htb hpa hpb hd hp hw hdiff
  have hm := min_degree h.hu h.hv h.integral
  omega

end
end Granvik
