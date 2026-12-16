import Bridge
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

lemma offset_diff (s : Multiset ℕ) (r : ℕ) :
    (fwdDiff 1)^[s.sum+1] (fun i => counts s (r+i)) = 0 := by
  refine interp_diff (a := (r : ℚ)+1) fun i => ?_
  rw [show (r : ℚ) + 1 + i = ((r+i+1 : ℕ) : ℚ) by push_cast; ring,
      sigPoly_eval_nat s (by omega)]
  simp [counts]

def offsetGen (s : Multiset ℕ) (r : ℕ) := gen s.sum (fun i => counts s (r+i))

lemma offset_step (s : Multiset ℕ) (r : ℕ) :
    offsetGen s r = (1-X)^(s.sum+1) * C (counts s r) + X * offsetGen s (r+1) := by
  unfold offsetGen
  rw [gen_tail _ _ (offset_diff s r)]
  simp only [add_zero, add_assoc, add_comm 1]

lemma offset_zero (s : Multiset ℕ) (r : ℕ) :
    (offsetGen s r).eval 0 = counts s r := by
  rw [offset_step]
  simp

lemma offset_base (s : Multiset ℕ) : offsetGen s 0 = gen s.sum (counts s) := by
  simp [offsetGen]

lemma MatchAt.gen_ne (h : MatchAt s t u) : gen s.sum (counts s) ≠ gen t.sum (counts t) := by
  intro he
  have hall (r : ℕ) : offsetGen s r = offsetGen t r := by
    induction r with
    | zero => rwa [offset_base, offset_base]
    | succ r ih =>
      have hh := congrArg (eval 0) ih
      rw [offset_zero, offset_zero] at hh
      rw [offset_step s r, offset_step t r, h.hd, hh] at ih
      exact mul_left_cancel₀ X_ne_zero (add_left_cancel ih)
  apply h.ne
  apply signature_eq_of_sigPolyVal_eq h.hs h.ht
  rintro (_|r) hr
  · omega
  have hh := congrArg (eval 0) (hall r)
  rw [offset_zero, offset_zero] at hh
  simpa [counts] using hh

lemma offset_gap (hd : s.sum = t.sum) {r : ℕ}
    (hr : ∀ i < r, counts s i = counts t i) :
    gen s.sum (counts s) - gen t.sum (counts t) =
      X^r * (offsetGen s r - offsetGen t r) := by
  induction r with
  | zero => simp [offset_base]
  | succ r ih =>
    rw [ih (fun i hi => hr i (by omega)), offset_step s r, offset_step t r, hd,
      hr r (by omega), add_sub_add_left_eq_sub, ← mul_sub, pow_succ, mul_assoc]

lemma MatchAt.gen_eval (h : MatchAt s t u) :
    aeval u (gen s.sum (counts s)) = aeval u (gen t.sum (counts t)) := by
  have hs := radix_eval h.hs h.sn h.hu h.hv h.es
  have ht := radix_eval h.ht h.tn h.hu h.hv h.et
  unfold radix at hs ht
  rw [show (1-X : ℤ[X])^s.sum = (1-X)^t.sum by rw [h.hd]] at hs
  simp only [map_sub, sub_eq_zero, map_mul, map_pow, aeval_X] at hs ht
  exact mul_left_cancel₀ (pow_ne_zero _ h.hu.ne') (hs.symm.trans ht)

lemma MatchAt.upper (h : MatchAt s t u) {a b r : ℕ} (ha : a ∈ s) (hb : b ∈ t)
    (hr : ∀ i < r, counts s i = counts t i) :
    (minpoly ℤ u).natDegree + r + min a b ≤ s.sum := by
  have he := offset_gap h.hd hr
  have hn : offsetGen s r - offsetGen t r ≠ 0 := by
    intro hz
    exact h.gen_ne (sub_eq_zero.mp (he.trans (by rw [hz, mul_zero])))
  have hv := congrArg (aeval u) he
  rw [map_sub, h.gen_eval, sub_self, map_mul, map_pow, aeval_X] at hv
  have hz := (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ h.hu.ne')
  have hdeg := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd h.integral hz) hn
  have hd := natDegree_sub_le (gen s.sum (counts s)) (gen t.sum (counts t))
  rw [he, natDegree_mul (pow_ne_zero _ X_ne_zero) hn, natDegree_X_pow] at hd
  have h1 := gen_short ha
  have h2 := gen_short hb
  have ht := h.hd
  omega


lemma MatchAt.shorter (h : MatchAt s t u) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ t) :
    (minpoly ℤ u).natDegree + min a b < s.sum := by
  have h1 : ∀ i < 1, counts s i = counts t i := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [counts, sigPolyVal_one]
  have := h.upper ha hb h1
  omega

lemma MatchAt.reducible (h : MatchAt s t u) {a : ℕ} (ha : a ∈ s) (h3 : 3 ≤ a) :
    ¬ Irreducible (radix s) := by
  intro hi
  have hh := minpoly.isIntegrallyClosed_dvd h.integral (radix_eval h.hs h.sn h.hu h.hv h.es)
  have hm := min_degree h.hu h.hv h.integral
  have hne := minpoly.ne_zero h.integral
  have hdeg : (radix s).natDegree = s.sum := by
    have hy : ((1-X : ℤ[X]) ^ s.sum).natDegree = s.sum := by
      rw [natDegree_pow, ← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C, mul_one]
    have hl : (X^2 * gen s.sum (counts s)).natDegree < ((1-X : ℤ[X])^s.sum).natDegree := by
      rw [hy]
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_X_pow]
      have := gen_short ha
      omega
    rw [radix, natDegree_sub_eq_left_of_natDegree_lt hl, hy]
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero h.tn
  have hb' := h.shorter ha hb
  rcases hi.dvd_iff.mp hh with hunit | hassoc
  · have := natDegree_eq_zero_of_isUnit hunit
    omega
  · have := natDegree_le_of_dvd hassoc.dvd hne
    omega

end
end Granvik
