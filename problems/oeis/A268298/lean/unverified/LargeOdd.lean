import Middle
open Finset OMA.S_oeis_a268298
namespace A268298

lemma prime_cofactor_pair {p x y L : ℕ} (hp : p.Prime) (hxy : x*y=L*p) :
    (p ∣ x ∧ y ∣ L) ∨ (p ∣ y ∧ x ∣ L) := by
  rcases hp.dvd_or_dvd (show p ∣ x*y by rw [hxy];exact dvd_mul_left _ _) with hx|hy
  · refine Or.inl ⟨hx,?_⟩
    obtain ⟨v,hv⟩ := hx
    exact ⟨v,Nat.mul_right_cancel hp.pos (by rw [← hxy,hv];ring)⟩
  refine Or.inr ⟨hy,?_⟩
  obtain ⟨v,hv⟩ := hy
  exact ⟨v,Nat.mul_right_cancel hp.pos (by rw [← hxy,hv];ring)⟩

theorem larger_minFac {p L k : ℕ} (hp : p.Prime) (hL : 1 < L) (ho : Odd L)
    (h3 : ¬3 ∣ L) (hu : 3^(k+1)*L < p) (he : a (3^k*(L*p))=1) :
    3^(k+1) < L.minFac := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  change t*L < p at hu
  have hL0 : 0 < L := by omega
  have hl : L < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < t)) hu
  have h := large_odd_coprime hp hL ho h3 hl 1
  rw [pow_one] at h
  let q := L.minFac
  let g := L/q
  have hq : 3 ≤ q := by
    have hq2 : 2 ≤ q := (Nat.minFac_prime hL.ne').two_le
    by_contra! hn
    have hd : q ∣ L := Nat.minFac_dvd L
    rw [show q=2 by omega] at hd
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
  have hg : 0 < g := Nat.div_pos (Nat.minFac_le hL0) (Nat.minFac_pos L)
  have hlq : q*g=L := Nat.mul_div_cancel' (Nat.minFac_dvd L)
  have h9 : 9*(t*g) ≤ p*q := by
    calc
      _ ≤ q^2*(t*g) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = t*L*q := by rw [← hlq];ring
      _ ≤ p*q := Nat.mul_le_mul_right _ hu.le
  have hd : 3 ≤ t*g := ht.trans (Nat.le_mul_of_pos_right _ hg)
  have heq : p*q*g=L*p := by rw [mul_assoc,hlq,mul_comm]
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition (D:=t*g) h.2 he (by omega : 1 < p*q) hg heq
    (min_eq_left (by omega : t*g ≤ p*q)) (show t*(L*p)=t*g*(p*q) by rw [← heq];ring) hd (by omega)
  have h1 := cross_sign h.1 ((show Odd 3 by decide).pow) ht3 h.2 hx (by omega : 1 < p*q) hxy heq hn
  change (x < t*y ∧ t*g < p*q) ∨ (p*q < t*g ∧ t*y < x) at h1
  have hx' : x < t*y := by omega
  have hxl : x ≤ L := by
    rcases prime_cofactor_pair hp hxy with ⟨hp',hy'⟩|⟨_,hx'⟩
    · have := Nat.mul_le_mul_left t (Nat.le_of_dvd hL0 hy')
      have := Nat.le_of_dvd (by omega : 0 < x) hp'
      omega
    exact Nat.le_of_dvd hL0 hx'
  change cutoff (t*g) (p*q) < min (t*y) x at hb
  rw [cutoff,if_pos h9] at hb
  have htq : t ≤ q := (Nat.mul_le_mul_right_iff hg).mp (by rw [hlq];omega)
  change t < q
  exact lt_of_le_of_ne htq fun hh => h3 ((hh ▸ ht3 : 3 ∣ q).trans (Nat.minFac_dvd L))
#print axioms larger_minFac
