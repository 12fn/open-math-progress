import EFiveBound
open Finset OMA.S_oeis_a268298
namespace A268298


lemma cancel_short {p b r i : ℕ} {x y : ℤ} (hp : p.Prime) (hi : 0 < i) (hb : i < p^b)
    (h : (i:ℤ)*x ≡ (i:ℤ)*y [ZMOD (p:ℤ)^(b+r)]) :
    x ≡ y [ZMOD (p:ℤ)^(r+1)] := by
  rw [Int.modEq_iff_dvd,← mul_sub] at h
  rw [Int.modEq_iff_dvd,← Int.natAbs_dvd_natAbs]
  simp only [Int.natAbs_pow,Int.natAbs_natCast]
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
  exact prime_split_aux hp b r i _ (Nat.not_dvd_of_pos_of_lt hi hb) h

def reflD (x y i : ℕ) := F x (y-i+1)
def reflS (x y i : ℕ) := F x (i+1) + reflD x y i

lemma reflect_first {p b r i : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hi : 0 < i) (hb : i < p^b) :
    (i:ℤ)*F (p^(b+r)) (i+1) ≡ -((p:ℤ)^(b+r)) [ZMOD (p:ℤ)^(b+(r+2))] := by
  have hp0 := hp.pos
  have hx : 0 < p^(b+r) := by positivity
  have ha : F (p^(b+r)-1) i ≡ 1 [ZMOD (p:ℤ)^(r+1)] :=
    alt_many hp (b:=b) (by rw [Nat.sub_add_cancel hx]) (by omega)
  have he := F_shift_id hx hi
  rw [Nat.cast_pow] at he
  rw [← neg_eq_iff_eq_neg.mpr he]
  simpa only [mul_one,one_mul] using
    ((ha.of_dvd (pow_dvd_pow _ (by omega : 2 ≤ r+1))).mul_right' (c:=(p:ℤ)^(b+r))).neg.of_dvd
      (by rw [← pow_add];apply pow_dvd_pow;omega : (p:ℤ)^(b+(r+2)) ∣ (p:ℤ)^2*(p:ℤ)^(b+r))

