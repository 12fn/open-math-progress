import PrefixInside
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem prefix_inner {T : ℕ} {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2*21^N * expense E b T ≤ 20^N * X b) (hN : 160 ≤ N)
    (hx : 23 ≤ x) (hy : 42 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n) (hend : j ≤ T)
    (hi' : i = b ∨ Fine.eligible E b x i) (hj : Fine.eligible E b y j) :
    N^2 ≤ (x+y)^2 + 5*betweenCount E i j*x*y := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hnd : N ≤ x+y
    · exact le_trans (Nat.pow_le_pow_left hnd 2) (Nat.le_add_right _ _)
    obtain ⟨t,k,hk,ht⟩ := Fine.pivot_count (h.prefix_inside hc hN hx hy lo ij hi hend (by omega) hi' hj)
    let z := x+y+t
    have hz : 42 ≤ z := by unfold z; omega
    let S := Fine.level (21^23*X b) z (fun i => 20^23*g i) (bucket E (i+1) j)
    have hs (u : ℕ) (hu : u ∈ S) : i < u ∧ u < j ∧ Fine.eligible E b z u := by
      obtain ⟨hp,hg⟩ := mem_filter.mp hu
      obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
      exact ⟨h1,h2,h3,hg⟩
    have hg : ∀ u ∈ S, ∀ v ∈ S, u < v →
        N^2 ≤ (z+z)^2+5*betweenCount E u v*z*z := by
      intro u hu v hv huv
      obtain ⟨h1,h2,h3⟩ := hs u hu
      obtain ⟨h4,h5,h6⟩ := hs v hv
      exact ih (v-u) (by omega) (by omega) hz (by omega) huv (h5.trans hi) (h5.le.trans hend) (Or.inr h3) h6 rfl
    obtain ⟨u,hu,v,hv,huv,hd⟩ := middle_spread (S:=S) hk (fun i hi => (hs i hi).2.2.coarse) hg
    obtain ⟨h1,h2,h3⟩ := hs u hu
    obtain ⟨h4,h5,h6⟩ := hs v hv
    have hl := ih (u-i) (by omega) hx hz lo h1 (h2.trans hi) (h2.le.trans hend) hi' h3 rfl
    have hr := ih (j-v) (by omega) (by omega) hy (by omega) h5 hi hend (Or.inr h6) hj rfl
    rw [between_split h1 huv h5 h6.coarse]
    exact Fine.area_split hx hy ht hl hr hd

end Cycle
end ZeroSpacing
