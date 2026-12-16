import Lift2
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b c e : ℕ} {s t : Multiset ℕ} {u : ℝ} [Fact p.Prime]

lemma block_obstruction (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c) :
    ¬ (1-X)^(p-1) ∣
      red p (secondBlock (a ::ₘ b ::ₘ s) p) * red p (chunk (c ::ₘ e ::ₘ t) p) -
      red p (secondBlock (c ::ₘ e ::ₘ t) p) * red p (chunk (a ::ₘ b ::ₘ s) p) := by
  intro hd
  have hm := second_deg hs ha (by omega)
  have hn : red p (secondBlock (a ::ₘ b ::ₘ s) p) ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hm
    omega
  have hl : (red p (secondBlock (a ::ₘ b ::ₘ s) p) * red p (chunk (c ::ₘ e ::ₘ t) p)).natDegree =
      p-1-b + (p-1-c) := by
    rw [natDegree_mul hn (chunk_ne _ _),hm,topDegree ht hc hec]
  have hr : (red p (secondBlock (c ::ₘ e ::ₘ t) p) * red p (chunk (a ::ₘ b ::ₘ s) p)).natDegree <
      p-1-b + (p-1-c) := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [topDegree hs ha hba]
    have := second_le ht hc hec
    omega
  have hind := hr.trans_eq hl.symm
  have hh := natDegree_le_of_dvd hd (sub_ne_zero.mpr (fun h => hind.ne (congrArg natDegree h.symm)))
  rw [natDegree_sub_eq_left_of_natDegree_lt hind,hl,natDegree_pow,← neg_sub,
    natDegree_neg,← C_1, natDegree_X_sub_C, mul_one] at hh
  omega

omit [Fact p.Prime] in
lemma under_prime (hs : ∀ i ∈ s, i ≤ b) (hba : b ≤ a) (ha : a < p) :
    ∀ i ∈ a ::ₘ b ::ₘ s, i < p :=
  Multiset.forall_mem_cons.mpr ⟨ha, Multiset.forall_mem_cons.mpr ⟨by omega,
    fun i hi => by have := hs i hi; omega⟩⟩

lemma MatchAt.avoid_peak (h : MatchAt (a ::ₘ b ::ₘ s) (c ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c) (hd : (a ::ₘ b ::ₘ s).sum < 2*p)
    (hp : p ≤ (a ::ₘ b ::ₘ s).sum+1) :
    IsCoprime (red p (minpoly ℤ u)) (1-X) := by
  apply IsCoprime.symm
  apply avoid_one
  intro hz
  exact block_obstruction hs ht hba hec ha hc hgap hwide (h.second_test
    (under_prime hs hba ha) (under_prime ht hec hc) hd hp ((red_one p _).mp hz))


lemma MatchAt.avoid_bound (h : MatchAt s t u)
    (hs : ∀ i ∈ s, i < p) (ht : ∀ i ∈ t, i < p) (hp : p ≤ s.sum+1)
    (hcop : IsCoprime (red p (minpoly ℤ u)) (1-X))
    (hne : red p (chunk s p) ≠ red p (chunk t p)) :
    (minpoly ℤ u).natDegree + 1 ≤
      (red p (chunk s p) - red p (chunk t p)).natDegree := by
  have hx : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs hp] at l
  rw [radix_chunk ht (by rwa [← h.hd]), ← h.hd] at r
  have hm := dvd_sub (hcop.pow_right.dvd_of_dvd_mul_left r) (hcop.pow_right.dvd_of_dvd_mul_left l)
  rw [sub_sub_sub_cancel_left, ← mul_sub] at hm
  have hdiv := hx.pow_right.dvd_of_dvd_mul_left hm
  have hx' : X ∣ red p (chunk s p) - red p (chunk t p) := by
    rw [X_dvd_iff, coeff_sub, chunk_coeff, chunk_coeff]
    simp [counts,sigPolyVal_one]
  have hle := natDegree_le_of_dvd (hx.mul_dvd hdiv hx') (sub_ne_zero.mpr hne)
  have hn := minpoly.monic h.integral
  rw [natDegree_mul (show red p (minpoly ℤ u) ≠ 0 from (hn.map _).ne_zero) X_ne_zero,
    natDegree_X, red, hn.natDegree_map] at hle
  exact hle

lemma MatchAt.peak_bound (h : MatchAt (a ::ₘ b ::ₘ s) (c ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c) (hd : (a ::ₘ b ::ₘ s).sum < 2*p)
    (hp : p ≤ (a ::ₘ b ::ₘ s).sum+1) (hneq : a ≠ c) :
    (minpoly ℤ u).natDegree + min a c + 2 ≤ p := by
  have hcop := h.avoid_peak hs ht hba hec ha hc hgap hwide hd hp
  have hn : red p (chunk (a ::ₘ b ::ₘ s) p) ≠ red p (chunk (c ::ₘ e ::ₘ t) p) := by
    intro he
    have hh := congrArg natDegree he
    rw [topDegree hs ha hba,topDegree ht hc hec] at hh
    omega
  have hle := (h.avoid_bound (under_prime hs hba ha) (under_prime ht hec hc) hp hcop hn).trans
    (natDegree_sub_le _ _)
  rw [topDegree hs ha hba,topDegree ht hc hec] at hle
  omega

lemma MatchAt.peak_separation (h : MatchAt (a ::ₘ b ::ₘ s) (c ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c) (hd : (a ::ₘ b ::ₘ s).sum < 2*p)
    (hp : p ≤ (a ::ₘ b ::ₘ s).sum+1) (hneq : a ≠ c) :
    min a c + 4 ≤ p := by
  have := h.peak_bound hs ht hba hec ha hc hgap hwide hd hp hneq
  have := h.degree_bounds
  omega

end
end Granvik
