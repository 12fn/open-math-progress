import BandArc
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

open Wide (sites tone grid height)
def haul (c n X i W L : ℕ) := ∑ d ∈ roughSet 2 X,
  ∑ a ∈ nearSet c n d i L, amount W (56*d) i a

theorem haul_start (hw : 0<W) (c n X i : ℕ) :
    haul c n X i W W ≤ 4/(W:ℝ)*nearCount c n X i W := by
  rw [haul,nearCount,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp := (Wide.odd_mem.mp hd).1
  apply (sum_le_sum (s:=nearSet c n d i W) (fun a _ =>
    amount_all (show 0<56*d by positivity) hw i a)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem haul_next (hw : 0<W) (hl : 0<L) (c n X i : ℕ) :
    haul c n X i W (2*L) ≤ haul c n X i W L + 2/(L:ℝ)*nearCount c n X i (2*L) := by
  rw [haul,haul,nearCount,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hp := (Wide.odd_mem.mp hd).1
  have hs : nearSet c n d i L ⊆ nearSet c n d i (2*L) :=
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_of_lt_of_le (mem_filter.mp ha).2 (by omega)⟩
  rw [← sum_sdiff hs,add_comm]
  refine add_le_add le_rfl ?_
  have he := sum_le_sum (s:=nearSet c n d i (2*L) \ nearSet c n d i L)
    (f:=fun a => amount W (56*d) i a) (g:=fun _ => 2/(L:ℝ)) (fun a ha => by
      obtain ⟨h,hn⟩ := mem_sdiff.mp ha
      exact amount_dist (by positivity) hw (le_of_not_gt fun hh =>
        hn (mem_filter.mpr ⟨(mem_filter.mp h).1,hh⟩)) hl)
  rw [sum_const,nsmul_eq_mul,mul_comm _ (2/(L:ℝ))] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity))

def rate (n X : ℕ) := 8*42^11*rootLight n X
theorem rate_nn (n X : ℕ) : 0≤rate n X := by
  have := light_nn n X;unfold rate;positivity

theorem count_by (hy : 8*n+1≤Y^4) (hi : i≤Y) (X c L : ℕ) :
    nearCount c n X i L ≤ rate n X * (Y+L:ℝ) :=
  (near_bound hy hi X c L).trans_eq (by unfold rate;ring)

theorem haul_bound (hy : 8*n+1≤Y^4) (hi : i≤Y) (hw : 0<W) (X c k : ℕ) :
    haul c n X i W (2^k*W) ≤ rate n X *
      (8*Y/W + 4*((k:ℝ)+1) - 4*Y/(↑(2^k*W:ℕ):ℝ)) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    apply (haul_start hw ..).trans
    apply (mul_le_mul_of_nonneg_left (count_by hy hi X c W) (by positivity : (0:ℝ)≤4/W)).trans_eq
    push_cast;field_simp;ring
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have hp : 0<2^k*W := by positivity
    apply (haul_next hw hp ..).trans
    apply (add_le_add ih (mul_le_mul_of_nonneg_left (count_by hy hi X c (2*(2^k*W)))
      (by positivity : (0:ℝ)≤2/↑(2^k*W:ℕ)))).trans_eq
    push_cast; field_simp; ring

end
end A262954.Window
