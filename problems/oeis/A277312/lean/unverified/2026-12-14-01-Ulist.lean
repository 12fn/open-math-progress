import Ucut
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def thirdList (p H : ℕ) : Finset ℕ :=
  (Icc 1 H).biUnion fun d => (Icc 1 (H/d)).biUnion fun j =>
    (range (H/(d*j))).image (sqDecode p d j)

lemma thirdList_entry {p H d j i : ℕ} (hd : 0 < d) (hj : 0 < j)
    (h : d*j*(i+1) ≤ H) : sqDecode p d j i ∈ thirdList p H := by
  have hdj := (Nat.le_mul_of_pos_right _ (Nat.succ_pos i)).trans h
  apply mem_biUnion.mpr
  refine ⟨d,mem_Icc.mpr ⟨hd,(Nat.le_mul_of_pos_right d hj).trans hdj⟩,mem_biUnion.mpr ?_⟩
  refine ⟨j,mem_Icc.mpr ⟨hj,(Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩,
    mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩⟩
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos hd hj)).mpr (by rwa [mul_comm])

theorem thirdList_bound (p H : ℕ) :
    ((thirdList p H).card:ℝ) ≤ (H:ℝ)*(1+Real.log H)^2 := by
  unfold thirdList
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun d hd => sq_row_card (H:=H) (B:=H)
    (d:=d) (mem_Icc.mp hd).1 (sqDecode p d))).trans ?_
  rw [← sum_mul,← mul_sum,sq,← mul_assoc]
  have hi := inv_interval H
  have h0 : 0 ≤ 1+Real.log H := le_trans (sum_nonneg fun _ _ => by positivity) hi
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) h0

noncomputable def reducedBudget (R p : ℕ) :=
  2*((Nat.log 2 (2*p) + peers R)*smallLimit R p)

lemma thirdList_mem {R p k : ℕ} (hr : 1 ≤ R) (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) (hsp : Spaced R k)
    (hl : k ≤ peers R * carmichael k) : k ∈ thirdList p (reducedBudget R p) := by
  obtain ⟨d,b,rfl,hd,hb,hdH,hs⟩ := spaced_cut hr hsp hp hp2 hk he
  obtain ⟨j,t,hj,hjt,hpt,hrt⟩ := divisor_index hp hp2 hk he hd hb
  have hd0 : 0 < d := by omega
  have hb0 : 0 < b := by omega
  have hj' : j ≤ peers R := by
    have h0 := lam_pos (Nat.mul_pos hd0 hb0)
    have h1 := lam_le_self (Nat.mul_pos hd0 hb0)
    apply Nat.le_of_mul_le_mul_right _ h0
    rw [show carmichael (d*b) = carmichael d*t by omega,mul_left_comm]
    rw [hjt]
    exact (Nat.mul_le_mul (lam_le_self hd0) (Nat.totient_le _)).trans
      (by rwa [← show carmichael (d*b) = carmichael d*t by omega])
  obtain ⟨h1,h2⟩ := round_index hd hj hjt hpt
  have hm := thirdList_entry (p:=p) (H:=reducedBudget R p)
    (i:=p/(j*d-carmichael d)/d - t/d) hd0 (by omega : 0 < j)
    (h2.trans (by
      rw [reducedBudget,add_mul,mul_comm (peers R)]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add hs (Nat.mul_le_mul hdH hj'))))
  rw [sqDecode,if_neg (by omega : j ≠ 1),Nat.sub_sub_self h1,← hrt,hpt] at hm
  exact hm
#print axioms thirdList_mem
end OMA.A277312
