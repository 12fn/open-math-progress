import EarlyHeight
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem prefix_inside {T : ℕ} {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2*21^N * expense E b T ≤ 20^N * X b) (hN : 160 ≤ N)
    (hx : 23 ≤ x) (_hy : 42 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n) (hend : j ≤ T) (hxy : x+y ≤ N)
    (hi' : i = b ∨ Fine.eligible E b x i) (hj : Fine.eligible E b y j) :
    Fine.estimate 65 60 0 * (20^(x+y)*(21^23*X b)) <
    966*21^(x+y) * ∑ w ∈ bucket E (i+1) j, 20^23*g w := by
  let D := expense E b T
  let S := ∑ w ∈ bucket E (i+1) j, g w
  let r := if i = b then X b else g i
  have hb := h.bucket_grow E (u:=i+1) (by omega) ij hi.le
  have hk := mono_kept E b hend
  have hm : r*g j ≤ (X b+D)*(D+S) := by
    unfold r
    split
    · rename_i he
      subst i
      have h0 : H (b+1) = 10 := by rw [H,reset h.pos h.start]; unfold X; omega
      have := (h.hstep ij hi).2
      apply Nat.mul_le_mul (Nat.le_add_right _ _)
      unfold S D expense
      omega
    · have hu : b < i := by omega
      have := (h.hstep hu (ij.trans hi)).1
      apply (h.separation hu ij hi).trans
      apply Nat.mul_le_mul
      · unfold D expense X; omega
      · unfold D S expense; omega
  have hv : 20^x*(21^23*X b) ≤ 21^x*(20^23*r) := by
    unfold r
    split
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
      rw [pow_add,pow_add]
      have ha := Nat.mul_le_mul_left (20^23*21^23*X b) (Nat.pow_le_pow_left (by decide : 20 ≤ 21) k)
      linarith only [ha]
    · exact (hi'.resolve_left (by assumption)).2
  rw [Fine.estimate_middle,← mul_sum]
  apply Fine.bound_mass (by unfold X; omega) hxy hN hc
  calc
    _ = (20^x*(21^23*X b))*(20^y*(21^23*X b)) := by rw [pow_add]; ring
    _ ≤ (21^x*(20^23*r))*(21^y*(20^23*g j)) := Nat.mul_le_mul hv hj.2
    _ = (21^(x+y)*20^46)*(r*g j) := by rw [pow_add]; ring
    _ ≤ (21^(x+y)*20^46)*((X b+D)*(D+S)) := Nat.mul_le_mul_left _ hm

end Cycle
end ZeroSpacing
