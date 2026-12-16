import ReductionTwo
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma prime_to_X {s : Multiset ℕ} {p : ℕ} {q : (ZMod p)[X]}
    (h : q ∣ (radix s).map (Int.castRingHom (ZMod p))) : IsCoprime q X := by
  obtain ⟨g,hg⟩ := h
  have hx : X ∣ (1 - q*g) := by
    rw [← hg, X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [radix]
  obtain ⟨r,hr⟩ := hx
  exact ⟨g, r, by rw [mul_comm, mul_comm r, ← hr]; ring⟩

lemma two_bound {s t : Multiset ℕ} {k : ℕ} (hd : s.sum = t.sum)
    (hk : bits s = bits t + 2^k) {q : (ZMod 2)[X]}
    (hs : q ∣ (radix s).map (Int.castRingHom (ZMod 2)))
    (ht : q ∣ (radix t).map (Int.castRingHom (ZMod 2))) :
    q ∣ (1-X)^(s.sum - bits s) := by
  have hc := prime_to_X hs
  have h1 := bits_le s
  have h2 := bits_le t
  rw [radix_mod_two, mul_sub, ← pow_add, Nat.sub_add_cancel h1] at hs
  rw [radix_mod_two, mul_sub, ← pow_add, Nat.sub_add_cancel h2,
    ← hd, show s.sum - bits t = s.sum - bits s + 2^k by omega, pow_add,
    sub_pow_char_pow (p := 2) _ _ k, one_pow] at ht
  apply (show IsCoprime q (X^(2+2^k)) from hc.pow_right).dvd_of_dvd_mul_right
  convert dvd_sub ht hs using 1
  rw [pow_add]
  ring

lemma exclude_two {s t : Multiset ℕ} {u : ℝ} {k : ℕ}
    (hd : s.sum = t.sum) (hk : bits s = bits t + 2^k) (hmax : s.sum ≤ bits s + 1)
    (hu : 0 < u) (hv : u < 1) (hi : IsIntegral ℤ u)
    (hs : aeval u (radix s) = 0) (ht : aeval u (radix t) = 0) : False := by
  obtain ⟨q, _, hq, h1, h2⟩ := common_mod hu hv hi hs ht 2
  have hx : (1-X : (ZMod 2)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have hb := natDegree_le_of_dvd (two_bound hd hk h1 h2) (pow_ne_zero _ hx)
  rw [natDegree_pow, ← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C, mul_one] at hb
  omega

end
end Granvik
