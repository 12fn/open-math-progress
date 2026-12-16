import Srow
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


theorem cofactor_unique {p m q r : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hr : r.Prime) (hk : m*q < p^2) (he : m*q - carmichael (m*q) = p)
    (hl : m*r < p^2) (hf : m*r - carmichael (m*r) = p) : q = r := by
  obtain ⟨_,_,_,h,_,h1⟩ := prime_row hp hp2 hq hk he
  obtain ⟨_,_,_,_,_,h2⟩ := prime_row hp hp2 hr hl hf
  have ht := Nat.eq_of_mul_eq_mul_left (by omega : 0 < rowSlope p m)
    (Nat.add_left_cancel (h1.trans h2.symm))
  have := hq.two_le
  have := hr.two_le
  omega

def lineChoices (m : ℕ) :=
  ((carmichael m).divisors.image (fun h => m-h)).filter (fun A => m < 2*A)

lemma row_in_lines {p m q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hk : m*q < p^2) (he : m*q - carmichael (m*q) = p) :
    0 < m ∧ m < p ∧ rowSlope p m ∈ lineChoices m ∧ m.Coprime (rowSlope p m) ∧
      m ≡ p [MOD rowSlope p m] := by
  obtain ⟨hm,hmp,hmh,ha,hc,hh⟩ := prime_row hp hp2 hq hk he
  refine ⟨by omega,hmp,mem_filter.mpr ⟨mem_image.mpr
    ⟨_,hmh,Nat.sub_sub_self (Nat.sub_le m _)⟩,ha⟩,hc,?_⟩
  exact (Nat.modEq_iff_dvd' hmp.le).mpr
    ⟨q-1,by rw [← Nat.add_sub_cancel_left m (rowSlope p m*(q-1)),hh]⟩

lemma lines_intersection {p a b g A B : ℕ} (ha : a ≡ p [MOD A])
    (hb : b ≡ p [MOD B]) (hab : a < b) (hca : a.Coprime A) (hg : g ∣ a) (hg' : g ∣ b) :
    ∃ w : ℕ, 0 < w ∧ b = a + g*Nat.gcd A B*w := by
  have h : a ≡ b [MOD A.gcd B] :=
    (ha.of_dvd (Nat.gcd_dvd_left ..)).trans (hb.symm.of_dvd (Nat.gcd_dvd_right ..))
  have h1 := (Nat.modEq_iff_dvd' hab.le).mp h
  obtain ⟨w,hw⟩ := (hca.of_dvd hg (Nat.gcd_dvd_left A B)).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub hg' hg) h1
  exact ⟨w,Nat.pos_of_dvd_of_pos (hw ▸ dvd_mul_left ..) (Nat.sub_pos_of_lt hab),by omega⟩

def meets (Y a b A B : ℕ) :=
  (range Y).filter fun p => a ≡ p [MOD A] ∧ b ≡ p [MOD B]

lemma meets_count {Y a b A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    ((meets Y a b A B).card : ℝ) ≤ 1 + (Y:ℝ) / Nat.lcm A B := by
  rcases (meets Y a b A B).eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hp
  have hs : meets Y a b A B ⊆ (range Y).filter (fun q => q ≡ p [MOD Nat.lcm A B]) := by
    intro q hq
    obtain ⟨h,h3,h4⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h,Nat.mod_lcm (h3.symm.trans h1) (h4.symm.trans h2)⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  exact sub_le_iff_le_add.mp (abs_le.mp
    (OMA.TotientPrimePairs.modEq_card_roundoff Y _ p (Nat.lcm_pos hA hB))).2
#print axioms meets_count
#print axioms row_in_lines
end OMA.A277312
