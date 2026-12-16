import Duniform
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def residueT (p u : ℕ) := (-(p : ZMod u) * (↑(carmichael u) : ZMod u)⁻¹).val
noncomputable def partner (p u : ℕ) := (p + carmichael u * residueT p u) / u
noncomputable def successful (p : ℕ) := (Ico 2 p).filter fun u =>
  u.Coprime (carmichael u) ∧ 1 < partner p u ∧ partner p u ≤ u ∧
  u.Coprime (partner p u) ∧
    Nat.gcd (carmichael u) (carmichael (partner p u)) * residueT p u = carmichael (partner p u)

lemma residueT_eq {p u t : ℕ} (hc : u.Coprime (carmichael u)) (ht : t < u)
    (hd : u ∣ p + carmichael u * t) : residueT p u = t := by
  have h := (ZMod.natCast_eq_zero_iff ..).mpr hd
  rw [Nat.cast_add,Nat.cast_mul,add_comm,← eq_neg_iff_add_eq_zero] at h
  unfold residueT
  rw [← h,mul_comm _ (t:ZMod u),mul_assoc,ZMod.coe_mul_inv_eq_one _ hc.symm,
    mul_one,ZMod.val_natCast_of_lt ht]

lemma partner_eq {p u : ℕ} (hu : 0 < u) (hc : u.Coprime (carmichael u)) :
    u * partner p u = p + carmichael u * residueT p u := by
  let : NeZero u := ⟨hu.ne'⟩
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,residueT,ZMod.natCast_zmod_val,
    mul_left_comm (↑(carmichael u) : ZMod u),ZMod.coe_mul_inv_eq_one _ hc.symm,mul_one,
    add_neg_cancel]

lemma gcd_times {u v t : ℕ} (hu : 0 < u) (_hv : 0 < v) (hc : u.Coprime v) :
    Nat.gcd (carmichael u) (carmichael v) * t = carmichael v ↔
      carmichael u * t = carmichael (u*v) := by
  have h0 := lam_pos hu
  have hg := Nat.gcd_pos_of_pos_left (carmichael v) h0
  rw [carmichael_mul hc]
  constructor
  · intro he
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm,mul_left_comm,he]
  · intro he
    apply Nat.eq_of_mul_eq_mul_left h0
    rw [mul_left_comm,he,Nat.gcd_mul_lcm]
#print axioms gcd_times
end OMA.A277312
