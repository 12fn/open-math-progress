import Slight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma in_boxOut {R Y p a b q r g : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hpY : p < Y) (hq : q.Prime) (hr : r.Prime)
    (hk : a*q < p^2) (he : a*q - carmichael (a*q) = p)
    (hl : b*r < p^2) (hf : b*r - carmichael (b*r) = p)
    (hab : a < b) (hg : g ∣ a) (hg' : g ∣ b)
    (hF : meetThreshold R Y ≤ g) (hF' : meetThreshold R Y*a*b ≤ (g:ℝ)*Y) :
    p ∈ boxOut R Y := by
  obtain ⟨ha,hap,hA,hca,hma⟩ := row_in_lines hp hp2 hq hk he
  obtain ⟨hb,hbp,hB,_,hmb⟩ := row_in_lines hp hp2 hr hl hf
  let A := rowSlope p a
  let B := rowSlope p b
  let G := A.gcd B
  obtain ⟨w,hw,h⟩ := lines_intersection hma hmb hab hca hg hg'
  have h0 : 0 < A := by
    have : a < 2*A := (mem_filter.mp hA).2
    omega
  have hw' : w ≤ Y := by
    have hg0 := Nat.pos_of_dvd_of_pos hg ha
    have hG0 := Nat.gcd_pos_of_pos_left B h0
    have h1 : w ≤ g*G*w := Nat.le_mul_of_pos_left _ (by positivity)
    change b = a+g*G*w at h
    omega
  refine mem_biUnion.mpr ⟨(a,w),mem_product.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,
    mem_Icc.mpr ⟨hw,hw'⟩⟩,mem_biUnion.mpr ⟨g,Nat.mem_divisors.mpr ⟨hg,ha.ne'⟩,
    mem_biUnion.mpr ⟨A,hA,mem_biUnion.mpr ⟨G,Nat.mem_divisors.mpr
      ⟨Nat.gcd_dvd_left ..,h0.ne'⟩,?_⟩⟩⟩⟩
  change p ∈ oneBox R Y a w g A G
  change b = a+g*G*w at h
  unfold oneBox
  dsimp only
  rw [← h,if_pos ⟨by omega,hF,hF'⟩]
  exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,rfl⟩,mem_filter.mpr
    ⟨mem_range.mpr hpY,hma,hmb⟩⟩

lemma outside_boxes {R Y p a b q r g : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hpY : p < Y) (hq : q.Prime) (hr : r.Prime)
    (hk : a*q < p^2) (he : a*q - carmichael (a*q) = p)
    (hl : b*r < p^2) (hf : b*r - carmichael (b*r) = p)
    (hne : a*q ≠ b*r) (hg : g ∣ a) (hg' : g ∣ b) (hout : p ∉ boxOut R Y) :
    (g:ℝ) < meetThreshold R Y ∨ (g:ℝ)*Y < meetThreshold R Y*a*b := by
  by_contra! h
  apply hout
  rcases lt_trichotomy a b with h1|h1|h1
  · exact in_boxOut hp hp2 hpY hq hr hk he hl hf h1 hg hg' h.1 h.2
  · subst b
    exact False.elim (hne (congrArg (a*·) (cofactor_unique hp hp2 hq hr hk he hl hf)))
  · exact in_boxOut hp hp2 hpY hr hq hl hf hk he h1 hg' hg h.1
      (by rw [mul_right_comm]; exact h.2)
#print axioms outside_boxes
end OMA.A277312
