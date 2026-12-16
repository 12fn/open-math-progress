import Rcut
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma residue_mod {p d t : ℕ} (hd : 0 < d) (hc : d.Coprime (carmichael d))
    (ht : d ∣ p + carmichael d * t) :
    t = d*(t/d) + residueT p d := by
  have hh : d ∣ p + carmichael d * (t%d) := by
    rw [← Nat.mod_add_div t d,mul_add,← add_assoc,mul_left_comm (carmichael d) d] at ht
    exact (Nat.dvd_add_iff_left (dvd_mul_right ..)).mpr ht
  rw [residueT_eq hc (Nat.mod_lt _ hd) hh,add_comm,Nat.mod_add_div]

lemma divisor_index {p d b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : d*b < p^2) (he : d*b - carmichael (d*b) = p)
    (hd : 2 < d) (hb : 2 < b) :
    ∃ j t : ℕ, 2 ≤ j ∧ j*t = b.totient ∧ p + carmichael d*t = d*b ∧
      t = d*(t/d) + residueT p d := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2.ne' hk he
  have hdb := Nat.coprime_of_squarefree_mul hs
  have hv : d ∣ d*b := dvd_mul_right ..
  have hc := (coprime_witness hp hp2 hk he).of_dvd hv (carmichael_dvd hv)
  obtain ⟨t,ht⟩ := carmichael_dvd hv
  have hgt := (gcd_times (by omega) (by omega) hdb).mpr ht.symm
  have hle := lam_le_self (by omega : 0 < d*b)
  have hpt : p + carmichael d*t = d*b := by omega
  have h2 := Nat.dvd_gcd (lam_even hd) (lam_even hb)
  have h3 := h2.trans (dvd_mul_left (Nat.gcd (carmichael d) (carmichael b)) (layers b))
  have hh : 0 < layers b * Nat.gcd (carmichael d) (carmichael b) := by
    apply Nat.pos_of_dvd_of_pos (dvd_refl _)
    have h4 := Nat.totient_pos.mpr (by omega : 0 < b)
    rw [← layer_identity,← hgt,← mul_assoc] at h4
    exact Nat.pos_of_dvd_of_pos (dvd_mul_right ..) h4
  refine ⟨_,t,Nat.le_of_dvd hh h3,?_,hpt,residue_mod (by omega) hc (by rw [hpt]; exact hv)⟩
  rw [mul_assoc,hgt,layer_identity]
#print axioms divisor_index
end OMA.A277312
