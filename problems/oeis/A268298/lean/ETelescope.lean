import ECenter
open Finset OMA.S_oeis_a268298
namespace A268298


lemma even_precision {p t s d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd1 : 1 ≤ d) (hd6 : d ≤ 6) (hs : 2*d ≤ s+1) (ht : p^s < t) (hd : p^s ∣ t-1) :
    inner p (2*s-2) t 1 * (1-(p:ℤ)) ≡ (p:ℤ)^s [ZMOD (p:ℤ)^(s+d)] := by
  let W (i : ℕ) := (p:ℤ)^(2*s-min i s)
  rw [inner,sum_mul]
  apply Int.ModEq.trans (b:=∑ i ∈ range (2*s-2+1), (W (i+1)-W i))
  · apply Int.ModEq.sum
    intro i hi
    rw [mem_range] at hi
    rw [one_mul]
    have h := central_even_residue (a:=2*s-2-i+1) (b:=i+1) hp hp5 hd1 hd6 hs ht hd
      (by omega) (by omega) (by omega)
    apply (h.mul_right _).trans
    rw [Int.ModEq];congr 1
    unfold W
    split
    · rw [min_eq_left (by omega : i+1 ≤ s),min_eq_left (by omega : i ≤ s),
        show 2*s-i=2*s-2-i+1+1 by omega,show 2*s-(i+1)=2*s-2-i+1 by omega,pow_succ]
      ring
    rw [min_eq_right (by omega : s ≤ i+1),min_eq_right (by omega : s ≤ i),zero_mul,sub_self]
  rw [sum_range_sub,Int.modEq_iff_dvd]
  unfold W
  rw [min_eq_right (by omega : s ≤ 2*s-2+1),min_eq_left (Nat.zero_le _),Nat.sub_zero,
    show 2*s-s=s by omega,sub_sub_cancel]
  exact pow_dvd_pow _ (by omega)

