import Pivot
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem inner_square {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2^N * expense E b n ≤ X b) (hx : 2 ≤ x) (hy : 3 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n)
    (hi' : i = b ∨ weightAt E b x i) (hj : weightAt E b y j) :
    N^2 ≤ (x+y)^2 + 5*betweenCount E i j*x*y := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hnd : N ≤ x+y
    · exact le_trans (Nat.pow_le_pow_left hnd 2) (Nat.le_add_right _ _)
    obtain ⟨t,k,hk,ht⟩ := pivot_count (h.inside_mass hc hx hy lo ij hi (by omega) hi' hj)
    let z := x+y+t
    have hz : 3 ≤ z := by unfold z; omega
    let S := level 2 (4*X b) z g (bucket E (i+1) j)
    have hs (u : ℕ) (hu : u ∈ S) : i < u ∧ u < j ∧ weightAt E b z u := by
      obtain ⟨hp,hg⟩ := mem_filter.mp hu
      obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
      exact ⟨h1,h2,h3,hg⟩
    have hg : ∀ u ∈ S, ∀ v ∈ S, u < v →
        N^2 ≤ (z+z)^2+5*betweenCount E u v*z*z := by
      intro u hu v hv huv
      obtain ⟨h1,h2,h3⟩ := hs u hu
      obtain ⟨h4,h5,h6⟩ := hs v hv
      exact ih (v-u) (by omega) (by omega) hz (by omega) huv (h5.trans hi) (Or.inr h3) h6 rfl
    obtain ⟨u,hu,v,hv,huv,hd⟩ := middle_spread (S:=S) hk (fun i hi => (hs i hi).2.2) hg
    obtain ⟨h1,h2,h3⟩ := hs u hu
    obtain ⟨h4,h5,h6⟩ := hs v hv
    have hl := ih (u-i) (by omega) hx hz lo h1 (h2.trans hi) hi' h3 rfl
    have hr := ih (j-v) (by omega) (by omega) hy (by omega) h5 hi (Or.inr h6) hj rfl
    rw [between_split h1 huv h5 h6]
    exact area_split hx hy ht hl hr hd

theorem square_cost {E : Finset ℕ} {N : ℕ} (hc : 2^N * expense E b n ≤ X b) :
    N^2 ≤ 40*(E.card+1) := by
  by_cases hn : N ≤ 4
  · have := Nat.pow_le_pow_left hn 2
    omega
  have he : 16*expense E b n ≤ X b := (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ N))).trans hc
  have hm : 14*X b < 2^4 * ∑ w ∈ bucket E (b+1) n, g w := by
    have := h.bucket_total E
    have : 0 < X b := by unfold X; omega
    omega
  obtain ⟨t,k,hk,ht⟩ := pivot_count hm
  let z := 4+t
  have hz : 3 ≤ z := by unfold z; omega
  let S := level 2 (4*X b) z g (bucket E (b+1) n)
  have hs (u : ℕ) (hu : u ∈ S) : b < u ∧ u < n ∧ weightAt E b z u := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hu
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
    exact ⟨h1,h2,h3,hg⟩
  have hg : ∀ u ∈ S, ∀ v ∈ S, u < v →
      N^2 ≤ (z+z)^2+5*betweenCount E u v*z*z := by
    intro u hu v hv huv
    obtain ⟨h1,h2,h3⟩ := hs u hu
    obtain ⟨h4,h5,h6⟩ := hs v hv
    exact h.inner_square hc (by omega) hz h1.le huv h5 (Or.inr h3) h6
  obtain ⟨u,hu,v,hv,huv,hd⟩ := middle_spread (S:=S) hk (fun i hi => (hs i hi).2.2) hg
  obtain ⟨h1,h2,h3⟩ := hs u hu
  have hl := h.inner_square hc (le_refl 2) hz le_rfl h1 h2 (Or.inl rfl) h3
  have hp := area_top ht hl hd
  have := mono_ignored E huv
  have : ignored E v ≤ E.card := card_filter_le _ _
  unfold betweenCount at hp
  omega

end Cycle
end ZeroSpacing

