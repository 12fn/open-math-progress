import Rround
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def sqBudget (p : ℕ) := 2*(Nat.log 2 (2*p)*(2*p).sqrt + (2*p).sqrt)
noncomputable def sqDecode (p d j i : ℕ) : ℕ :=
  let x := if j = 1 then i else p/(j*d-carmichael d)/d - i
  p + carmichael d * (d*x + residueT p d)

noncomputable def sqList (p : ℕ) : Finset ℕ :=
  let H := (2*p).sqrt
  (Icc 1 H).biUnion fun d => (Icc 1 (H/d)).biUnion fun j =>
    (range (sqBudget p / (d*j))).image (sqDecode p d j)

lemma sqList_entry {p d j i : ℕ} (hd : 0 < d) (hj : 0 < j)
    (hdj : d*j ≤ (2*p).sqrt) (h : d*j*(i+1) ≤ sqBudget p) :
    sqDecode p d j i ∈ sqList p := by
  apply mem_biUnion.mpr
  refine ⟨d,mem_Icc.mpr ⟨hd,(Nat.le_mul_of_pos_right d hj).trans hdj⟩,mem_biUnion.mpr ?_⟩
  refine ⟨j,mem_Icc.mpr ⟨hj,(Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩,
    mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩⟩
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos hd hj)).mpr (by rwa [mul_comm])

theorem sqList_complete {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) : k ∈ sqList p := by
  obtain ⟨d,b,rfl,hd,hb,hdH,hs⟩ := cut_divisor hp hp2 hk he
  obtain ⟨j,t,hj,hjt,hpt,hrt⟩ := divisor_index hp hp2 hk he hd hb
  have hd0 : 0 < d := by omega
  by_cases h : d*j ≤ (2*p).sqrt
  · obtain ⟨h1,h2⟩ := round_index hd hj hjt hpt
    have hm := sqList_entry (p:=p) (i:=p/(j*d-carmichael d)/d - t/d)
      hd0 (by omega) h (by unfold sqBudget; omega)
    rw [sqDecode,if_neg (by omega : j ≠ 1),Nat.sub_sub_self h1,← hrt,hpt] at hm
    exact hm
  · have h1 : d*j*t ≤ 2*p := by
      obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2.ne' hk he
      have ht := two_lam_lt (by omega) ho hs hn
      rw [mul_assoc,hjt]
      exact (Nat.mul_le_mul_left _ (Nat.totient_le b)).trans (by omega)
    have ht := smaller_side h1 (lt_of_not_ge h)
    have h2 : d*1*(t/d+1) ≤ sqBudget p := by
      rw [mul_one,mul_add,mul_one]
      have := Nat.mul_div_le t d
      unfold sqBudget
      omega
    have hm := sqList_entry hd0 (by decide) (by omega) h2
    rw [sqDecode,if_pos rfl,← hrt,hpt] at hm
    exact hm
#print axioms sqList_complete
end OMA.A277312
