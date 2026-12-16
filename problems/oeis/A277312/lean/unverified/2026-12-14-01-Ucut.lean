import Uwidth
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma spaced_cut {R p k : ℕ} (hr : 1 ≤ R) (hsp : Spaced R k) (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) :
    ∃ d b : ℕ, k = d*b ∧ 2 < d ∧ 2 < b ∧ d ≤ smallLimit R p ∧
      b-b.totient ≤ Nat.log 2 (2*p) * smallLimit R p := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2.ne' hk he
  have ht := two_lam_lt (by omega) ho hs hn
  have hkp : k ≤ 2*p := by omega
  have hh : (2*p).sqrt < p := Nat.sqrt_lt.mpr (by nlinarith)
  let S := k.divisors.filter fun d => d ≤ (2*p).sqrt
  have ho' : ¬ 2 ∣ k := by rw [Nat.odd_iff] at ho; omega
  have hd0 (u : ℕ) (hu : u ∣ k) (hu' : u ≤ k.sqrt) : u ∈ S :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hu,by omega⟩,hu'.trans (Nat.sqrt_le_sqrt hkp)⟩
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ S, 2 < v := by
    obtain ⟨m,q,hm,hq,hq2,hmq⟩ := factor_composite (by omega) ho hn
    rcases Nat.le_sqrt_of_eq_mul hmq with h|h
    · exact ⟨m,hd0 _ (hmq ▸ dvd_mul_right ..) h,hm⟩
    exact ⟨q,hd0 _ (hmq ▸ dvd_mul_left ..) h,lt_of_le_of_ne hq.two_le hq2.symm⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image S id ⟨v,hv⟩
  have hd2 : 2 < d := hv'.trans_le (hmax v hv)
  obtain ⟨hd',hdH⟩ := mem_filter.mp hd
  obtain ⟨b,hb⟩ := Nat.dvd_of_mem_divisors hd'
  have hbd : b ∣ k := by rw [hb]; exact dvd_mul_left ..
  have hb2 : 2 < b := by
    by_contra! h
    have : b ≠ 2 := by rintro rfl; contradiction
    have := Nat.mul_le_mul_left d (by omega : b ≤ 1)
    omega
  refine ⟨d,b,hb,hd2,hb2,spaced_limit hr hp.pos hpk hkp hsp (Nat.dvd_of_mem_divisors hd') hdH,?_⟩
  have hs' := hs.squarefree_of_dvd hbd
  have ha (q c : ℕ) (hq : q.Prime) (hc : b = q*c) : 1*c ≤ smallLimit R p := by
    rw [one_mul]
    have heq : k = d*q*c := by rw [hb,hc,mul_assoc]
    apply spaced_limit hr hp.pos hpk hkp hsp (by rw [heq]; exact dvd_mul_left ..)
    apply smaller_side (u:=d*q) (by omega)
    by_contra! h
    have hi : d*q ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_of_mul_right_eq _ heq.symm,by omega⟩,h⟩
    have hh' : d*q ≤ d := hmax _ hi
    nlinarith [hq.two_le]
  have hb' := totient_remainder hs' ha
  rw [one_mul] at hb'
  exact hb'.trans (Nat.mul_le_mul_right _ (Nat.log_mono_right
    ((Nat.le_of_dvd (by omega) hbd).trans hkp)))
#print axioms spaced_cut
end OMA.A277312
