import BoxPoint
import DropPoly
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

theorem kernelCap_all (_ : 0<P) (_ : 0<W) (i a : ℕ) :
    kernelCap W P i a ≤ 4/(W:ℝ) := by
  unfold kernelCap
  split
  · exact le_rfl
  exact min_le_left .. 

theorem kernelCap_dist (_ : 0<P) (_ : 0<W) (hi : L≤dist P i a) (hl : 0<L) :
    kernelCap W P i a ≤ 2/(L:ℝ) := by
  rw [kernelCap,if_neg (by omega)]
  exact (min_le_right ..).trans (by gcongr)
def collect (c n X i W L : ℕ) := ∑ d ∈ roughSet 2 X,
  ∑ a ∈ nearSet c n d i L, kernelCap W (56*d) i a

theorem collect_start (hw : 0<W) (c n X i : ℕ) :
    collect c n X i W W ≤ 4/(W:ℝ)*nearCount c n X i W := by
  rw [collect,nearCount,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp := (Wide.odd_mem.mp hd).1
  apply (sum_le_sum (s:=nearSet c n d i W) (fun a _ =>
    kernelCap_all (show 0<56*d by positivity) hw i a)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem collect_next (hw : 0<W) (hl : 0<L) (c n X i : ℕ) :
    collect c n X i W (2*L) ≤ collect c n X i W L + 2/(L:ℝ)*nearCount c n X i (2*L) := by
  rw [collect,collect,nearCount,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hp := (Wide.odd_mem.mp hd).1
  have hs : nearSet c n d i L ⊆ nearSet c n d i (2*L) :=
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_of_lt_of_le (mem_filter.mp ha).2 (by omega)⟩
  rw [← sum_sdiff hs,add_comm]
  refine add_le_add le_rfl ?_
  have he := sum_le_sum (s:=nearSet c n d i (2*L) \ nearSet c n d i L)
    (f:=fun a => kernelCap W (56*d) i a) (g:=fun _ => 2/(L:ℝ)) (fun a ha => by
      obtain ⟨h,hn⟩ := mem_sdiff.mp ha
      exact kernelCap_dist (by positivity) hw (le_of_not_gt fun hh =>
        hn (mem_filter.mpr ⟨(mem_filter.mp h).1,hh⟩)) hl)
  rw [sum_const,nsmul_eq_mul,mul_comm _ (2/(L:ℝ))] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity))

theorem collect_bound (hy : 8*n+1≤Y^4) (hi : i≤Y) (hw : 0<W) (X c k : ℕ) :
    collect c n X i W (2^k*W) ≤ rate n X *
      (8*Y/W + 4*((k:ℝ)+1) - 4*Y/(↑(2^k*W:ℕ):ℝ)) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    apply (collect_start hw ..).trans
    apply (mul_le_mul_of_nonneg_left (count_by hy hi X c W) (by positivity : (0:ℝ)≤4/W)).trans_eq
    push_cast;field_simp;ring
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have hp : 0<2^k*W := by positivity
    apply (collect_next hw hp ..).trans
    apply (add_le_add ih (mul_le_mul_of_nonneg_left (count_by hy hi X c (2*(2^k*W)))
      (by positivity : (0:ℝ)≤2/↑(2^k*W:ℕ)))).trans_eq
    push_cast; field_simp; ring

def poolCap (c n X i W : ℕ) := ∑ d ∈ roughSet 2 X,
  ∑ a ∈ sites c n d, kernelCap W (56*d) i a

theorem pool_eq (hx : 28*X<L) (c n i W : ℕ) :
    poolCap c n X i W = collect c n X i W L := by
  apply sum_congr rfl
  intro d hd
  obtain ⟨hp,hl,_⟩ := Wide.odd_mem.mp hd
  have he : nearSet c n d i L=sites c n d := by
    refine filter_true_of_mem (fun a _ => ?_)
    have := dist_half (by positivity : 0<56*d) i a
    omega
  rw [he]

theorem pool_bound (hn : 40000000<n) (hs : shallow n (2*Majority.spanT n))
    (hx : X≤2*Majority.spanT n) (hi : i ≤ height n) (hw : grid n ≤ W) (c : ℕ) :
    poolCap c n X i W ≤ limit n := by
  have hp := (Wide.grid_pos n).trans hw
  rw [pool_eq ((span_dist hn hx).trans_le (Nat.mul_le_mul_left _ hw))]
  apply ((collect_bound (reach n) (hi.trans (ceiling_height n)) hp X c (Spectrum.bits n+6)).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (rate_nn ..))).trans
  refine mul_le_mul (mul_le_mul_of_nonneg_left (light_cost hn hs hx) (by positivity : 0≤(8:ℝ)*42^11))
    ?_ (by positivity) (by have := cost_nonneg n; positivity)
  · apply le_trans _ (amp_scale n)
    exact add_le_add (by have := Wide.grid_pos n;gcongr) le_rfl

end
end A262954.Window
