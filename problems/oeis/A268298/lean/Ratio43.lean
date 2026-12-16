import SplitPair
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma ratio_three_bins {z : ℕ} (hz : 43 ≤ z) :
    800*(44*z).choose (6*z-1) < (32*z).choose (8*z-1) ∧
    800*(46*z).choose (6*z-1) < (33*z).choose (8*z-1) ∧
    800*(48*z).choose (6*z-1) < (34*z).choose (8*z-1) := by
  by_cases h : z < 45
  · simp only [choose_short]
    interval_cases z <;> decide +kernel
  refine ⟨?_,?_,?_⟩
  · exact weighted_pair (l:=65314500) (u:=40853907) (d:=45) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact weighted_pair (l:=86644281) (u:=54394264) (d:=45) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact weighted_pair (l:=113829869) (u:=71482823) (d:=45) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

lemma ratio_three_mag {P z : ℕ} (hz : 43 ≤ z) (hl : 4*(8*z)^2 < P)
    (hu : P < 8*(6*z)^2) (hd : 8*z ∣ P) (he : 6*z ∣ P) :
    800*mag P (6*z) < mag P (8*z) := by
  obtain ⟨l,el⟩ := hd
  obtain ⟨m,em⟩ := he
  have h1 : 32*z ≤ l := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < 8*z)).mp
    rw [← el]
    nlinarith
  have h2 : m ≤ 48*z := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < 6*z)).mp
    rw [← em]
    nlinarith
  have h3 : 4*l=3*m := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*z)
    nlinarith
  rw [mag_prod (by omega : 0 < 6*z) em,mag_prod (by omega : 0 < 8*z) el]
  obtain ⟨ha,hb,hc⟩ := ratio_three_bins hz
  by_cases h : m ≤ 44*z
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h))
      (ha.trans_le (Nat.choose_le_choose _ h1))
  by_cases h' : m ≤ 46*z
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h'))
      (hb.trans_le (Nat.choose_le_choose _ (by omega)))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h2))
    (hc.trans_le (Nat.choose_le_choose _ (by omega)))

lemma leader_triple_ratio {P w a c : ℕ} {n m : ℤ}
    (ha : Leader P 1 w a n) (hc : Leader P 1 (3*w) c m) :
    ∃ z, a=8*z ∧ c=6*z := by
  obtain ⟨i,_,hi⟩ := ha.index
  obtain ⟨j,hj,hj'⟩ := hc.index
  have h1 := ha.prox hc
  have h2 := hc.prox ha
  have hil : j+2 ≤ i := by
    by_contra! h
    have h3 := Nat.mul_le_mul_left w
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ j+1))
    have h4 : 3*a ≤ 2*c := by rw [hi,hj'];rw [pow_succ] at h3;nlinarith
    nlinarith [Nat.pow_le_pow_left h4 2]
  have hiu : i < j+3 := by
    by_contra! h
    have h3 := Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    have h4 : 8*c ≤ 3*a := by rw [hi,hj'];rw [pow_add] at h3;nlinarith
    nlinarith [Nat.pow_le_pow_left h4 2]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨w*2^k,?_,?_⟩
  · rw [hi,show i=3+k by omega,pow_add];ring
  rw [hj',hk,pow_add];ring

lemma leader_triple {P w a c : ℕ} {n m : ℤ} (hsize : 524288 ≤ P)
    (ha : Leader P 1 w a n) (hc : Leader P 1 (3*w) c m) : m < n := by
  obtain ⟨z,rfl,rfl⟩ := leader_triple_ratio ha hc
  have hs := hc.size (b:=256) (by omega)
  have hh := ratio_three_mag (by omega : 43 ≤ z) ha.lo hc.hi ha.factor hc.factor
  have := ha.lower
  have := hc.upper
  omega
#print axioms leader_triple
