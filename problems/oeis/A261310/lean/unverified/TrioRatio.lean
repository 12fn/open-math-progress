import PairAnchor
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem ratio_small (hr : 36*q < r) (hp : p ≤ 2^23) : False := by
  obtain ⟨⟨hp1,hp2⟩,⟨hq1,hq2⟩,hr1,hr2⟩ := f.primes
  obtain ⟨hpq,_,hqr⟩ := f.coprimes
  have hm := f.max_lt
  have hq := f.order.2
  let A := higher p (6*q)
  have ha : 6*q < A := higher_gt hp1.one_lt _
  have ha' : A ≤ 2^68 := by
    exact (higher_le p (by omega : 0 < 6*q)).trans
      ((Nat.mul_le_mul (by omega : 6*q ≤ 2^45) hp).trans (by decide))
  have hv : A.Coprime 10 := hp2.pow_left _
  have hw : q.Coprime A := hpq.symm.pow_right _
  apply f.against_pair (M:=A*q*r) (F:=0) (G:=6) (N:=7) hr (by exact Nat.mul_pos (Nat.mul_pos (by omega) hq1.pos) hr1.pos)
    ((hv.mul_left hq2).mul_left hr2) (dvd_mul_left _ _) (by decide)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha'
      (show q ≤ 2^42 by omega)) hm.le) (show 7 ≤ 2^3 by decide)).trans (by decide)
  · exact .inl ⟨Nat.log p (6*q)+1,dvd_mul_of_dvd_left (dvd_mul_right A q) r,ha⟩
  exact .inr ⟨A*r,by ring,hw.mul_right hqr,hq,le_rfl⟩

theorem ratio_large (hr : 36*q < r) (hp : 2^23 < p) : False := by
  obtain ⟨⟨_,hp2⟩,⟨_,hq2⟩,_,hr2⟩ := f.primes
  obtain ⟨hpq,hpr,hqr⟩ := f.coprimes
  have hm := f.max_lt
  have hq := f.pq
  apply f.against_pair (M:=p*q*r) (F:=2^22) (G:=6) (N:=2^23) hr
    (by exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) f.primes.2.2.1.pos)
    ((hp2.mul_left hq2).mul_left hr2) (dvd_mul_left _ _) (by decide)
  · exact (Nat.mul_le_mul_right (2^23) (Nat.mul_le_mul (Nat.mul_le_mul
      (show p ≤ 2^42 by omega) (show q ≤ 2^42 by omega)) hm.le)).trans (by decide)
  · exact .inr ⟨q*r,by ring,hpq.mul_right hpr,hp.le,by omega⟩
  exact .inr ⟨p*r,by ring,hpq.symm.mul_right hqr,by omega,le_rfl⟩

theorem ratio : r ≤ 36*q := by
  by_contra! hr
  rcases le_or_gt p (2^23) with h|h
  · exact f.ratio_small hr h
  exact f.ratio_large hr h
end TrioCycle
end ZeroSpacing
