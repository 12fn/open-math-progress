import Difference
import Multinomial
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def red (p : ℕ) (q : ℤ[X]) := q.map (Int.castRingHom (ZMod p))

lemma red_one (p : ℕ) (q : ℤ[X]) : (red p q).eval 1 = 0 ↔ (p : ℤ) ∣ q.eval 1 := by
  have h := eval_map_apply (p := q) (Int.castRingHom (ZMod p)) 1
  rw [map_one, Int.coe_castRingHom] at h
  rw [red, h, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma avoid_one {q : (ZMod p)[X]} (h : q.eval 1 ≠ 0) : IsCoprime (1-X) q := by
  have hc := (irreducible_X_sub_C (1 : ZMod p)).coprime_iff_not_dvd.mpr
    (mt dvd_iff_isRoot.mp h)
  rw [C_1] at hc
  rw [← neg_sub]
  exact hc.neg_left

lemma ramified_factor {F Q : ℤ[X]} (hd : Q ∣ F) (hp : ¬ (p : ℤ)^2 ∣ F.eval 1)
    (hq : (p : ℤ) ∣ Q.eval 1) {k : ℕ} (hk : (1-X)^k ∣ red p F) :
    (1-X)^k ∣ red p Q := by
  obtain ⟨R,rfl⟩ := hd
  have hn : ¬ (p : ℤ) ∣ R.eval 1 := by
    intro hr
    apply hp
    rw [eval_mul, sq]
    exact mul_dvd_mul hq hr
  have hc := avoid_one (mt (red_one p R).mp hn)
  rw [show red p (Q*R) = red p Q * red p R from Polynomial.map_mul _] at hk
  exact hc.pow_left.dvd_of_dvd_mul_right hk

lemma vanishes_one {Q : ℤ[X]} (hm : Q.Monic) (hdeg : 0 < Q.natDegree) {k : ℕ}
    (hk : red p Q ∣ (1-X)^k) : (p : ℤ) ∣ Q.eval 1 := by
  by_contra h
  have hc := avoid_one (mt (red_one p Q).mp h)
  have hunit : IsUnit (red p Q) := by
    rw [isUnit_iff_dvd_one]
    exact hc.symm.pow_right.dvd_of_dvd_mul_left (by rw [mul_one]; exact hk)
  have hd := natDegree_eq_zero_of_isUnit hunit
  rw [red, hm.natDegree_map] at hd
  omega

lemma degree_at_one {F Q : ℤ[X]} (hd : Q ∣ F) (hm : Q.Monic) (hdeg : 0 < Q.natDegree)
    (hp : ¬ (p : ℤ)^2 ∣ F.eval 1) {k : ℕ}
    (hf : (1-X)^k ∣ red p F) (hq : red p Q ∣ (1-X)^k) : Q.natDegree = k := by
  have hv := vanishes_one hm hdeg hq
  have hr := ramified_factor hd hp hv hf
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have he := le_antisymm (natDegree_le_of_dvd hq (pow_ne_zero _ hx))
    (natDegree_le_of_dvd hr (hm.map _).ne_zero)
  rw [red, hm.natDegree_map, natDegree_pow, ← neg_sub, natDegree_neg, ← C_1,
    natDegree_X_sub_C, mul_one] at he
  exact he


variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.left_dvd (h : MatchAt s t u) : minpoly ℤ u ∣ radix s :=
  minpoly.isIntegrallyClosed_dvd h.integral (radix_eval h.hs h.sn h.hu h.hv h.es)

lemma MatchAt.red_dvd (h : MatchAt s t u) (p : ℕ) :
    red p (minpoly ℤ u) ∣ red p (radix s) :=
  Polynomial.map_dvd _ h.left_dvd

lemma MatchAt.bits_pow (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k) :
    red 2 (minpoly ℤ u) ∣ (1-X)^(s.sum - bits s) :=
  two_bound h.hd hk (h.red_dvd 2) (h.flip.red_dvd 2)

lemma MatchAt.two_degree (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k)
    (hv : ¬ (2:ℤ)^2 ∣ (radix s).eval 1) :
    (minpoly ℤ u).natDegree = s.sum - bits s := by
  refine degree_at_one h.left_dvd (minpoly.monic h.integral)
    (minpoly.natDegree_pos h.integral) (p := 2) (by simpa using hv) ?_ (h.bits_pow hk)
  rw [red, radix_mod_two]
  exact dvd_mul_right _ _

lemma MatchAt.four_dvd (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k) :
    (2:ℤ)^2 ∣ (radix t).eval 1 := by
  by_contra hn
  have hp := h.bits_pow hk
  have hl := bits_le s
  have hd := h.hd
  have hlt : bits t < bits s := by rw [hk]; exact Nat.lt_add_of_pos_right (by positivity)
  have hv := vanishes_one (minpoly.monic h.integral) (minpoly.natDegree_pos h.integral) hp
  have hf : (1-X)^(t.sum - bits t) ∣ red 2 (radix t) := by
    rw [red, radix_mod_two]
    exact dvd_mul_right _ _
  have hh := ramified_factor h.flip.left_dvd (by simpa using hn) hv hf
  have hx : (1-X : (ZMod 2)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have hle := natDegree_le_of_dvd (hh.trans hp) (pow_ne_zero _ hx)
  rw [natDegree_pow, natDegree_pow, ← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C,
    mul_one, mul_one] at hle
  have : 0 < 2^k := by positivity
  omega

end
end Granvik
