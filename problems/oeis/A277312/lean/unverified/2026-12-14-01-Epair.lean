import Eresidue
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma success_sound {p u : ℕ} (h : u ∈ successful p) :
    1 < partner p u ∧ partner p u ≤ u ∧ u * partner p u < p^2 ∧
      u * partner p u - carmichael (u * partner p u) = p := by
  obtain ⟨hu,hc,hv,hvu,huv,he⟩ := mem_filter.mp h
  obtain ⟨hu,hup⟩ := mem_Ico.mp hu
  have hu0 : 0 < u := by omega
  have hx := (gcd_times hu0 (by omega) huv).mp he
  have hy := partner_eq (p:=p) hu0 hc
  rw [hx] at hy
  refine ⟨hv,hvu,?_,by omega⟩
  rw [sq]
  exact Nat.mul_lt_mul_of_lt_of_le hup (hvu.trans hup.le) (by omega)

lemma success_complete {p u v : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hv : 1 < v) (hvu : v ≤ u) (hk : u*v < p^2) (he : u*v - carmichael (u*v) = p) :
    u ∈ successful p ∧ partner p u = v := by
  have hu0 : 0 < u := by omega
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp (by omega) hk he
  have hh := two_lam_lt (by omega) ho hs hn
  have h2 : u * 2 ≤ u*v := Nat.mul_le_mul_left _ hv
  have hup : u < p := by omega
  have huv := Nat.coprime_of_squarefree_mul hs
  have hd : u ∣ u*v := dvd_mul_right ..
  have hc := (coprime_witness hp hp2 hk he).of_dvd hd (carmichael_dvd hd)
  obtain ⟨t,ht⟩ := carmichael_dvd hd
  have hg := (gcd_times hu0 (by omega) huv).mpr ht.symm
  have htu : t < u :=
    lt_of_le_of_lt (Nat.le_of_dvd (lam_pos (by omega : 0 < v))
      (show t ∣ carmichael v from hg ▸ dvd_mul_left ..)) ((lam_lt hv).trans_le hvu)
  have heq : p + carmichael u * t = u*v := by omega
  have hr := residueT_eq (p:=p) hc htu (heq.symm ▸ hd)
  have hv' : partner p u = v := by
    rw [partner,hr,heq,Nat.mul_div_cancel_left _ hu0]
  refine ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hup⟩,hc,?_⟩,hv'⟩
  rw [hv',hr]
  exact ⟨hv,hvu,huv,hg⟩

lemma unique_large_factor {p u v w : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hv : 1 < v) (hvu : v ≤ u) (hk : u*v < p^2) (he : u*v - carmichael (u*v) = p)
    (hw : 1 < w) (hwu : w ≤ u) (hl : u*w < p^2) (hf : u*w - carmichael (u*w) = p) : v = w :=
  (success_complete hp hp2 hv hvu hk he).2.symm.trans
    (success_complete hp hp2 hw hwu hl hf).2
#print axioms success_complete
#print axioms success_sound
end OMA.A277312
