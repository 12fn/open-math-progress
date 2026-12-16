import PeriodSum
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)

theorem segment_price (hn : 2*H^4≤n) (hH : 0<H) (hq : 0<q) (hr : q≤H)
    (hd : (8*n).sqrt ≤ D) :
    H*stepB n q*series D-(2+4*rootCharge n q) ≤ ∑ x ∈ range H, Arc.segment n q x := by
  have ht := mul_le_mul (trace_tight hq H n) (series_abs D) (abs_nonneg _)
    (mul_nonneg (by norm_num) (rootCharge_nn n q))
  rw [← abs_mul,sub_mul] at ht
  have he : 2*(q:ℝ)/H ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    gcongr
  linarith only [(abs_le.mp ht).1,(abs_le.mp (segment_tight hn hH hq hd)).1,he]

theorem part_price (hn : 2*H^4≤n) (hH : 0<H) (hr : R≤H)
    (hd : (8*n).sqrt ≤ D) :
    H*(∑ q ∈ Icc 1 R,stepB n q)*series D - R*(2+4*rootLight n R) ≤
      Arc.part H n (Icc 1 R) := by
  have hh := sum_le_sum (s:=Icc 1 R) fun q h =>
    segment_price hn hH (mem_Icc.mp h).1 ((mem_Icc.mp h).2.trans hr) hd
  rw [sum_sub_distrib,← sum_mul,← mul_sum,sum_add_distrib,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,← mul_sum] at hh
  apply le_trans _ hh
  linarith only [rootCharge_sum R n]

theorem need_tail (hn : 40000000<n) (hf : ¬GoalAt n) (hs : shallow n (2*spanT n))
    (hh : 2*H^4≤n) (hr : R≤H) (hx : R≤2*spanT n) (hy : R≤D) (hd : (8*n).sqrt ≤ D)
    (hu : 0≤u) (hl : 4*u ≤ ∑ q ∈ Icc 1 R,stepB n q)
    (hc : R*(2+4*cost n)+5/2 ≤ H*u) (hH : 0<H) :
    Arc.part H n (Ioc R D) ≤ -(H*u) := by
  have hp : 1≤D := (Nat.le_sqrt'.mpr (by omega : 1^2≤8*n)).trans hd
  have hs' := Arc.part_bound hf (by omega : H^4≤n) hd
  have he : Icc 1 D = Icc 1 R ∪ Ioc R D := by
    ext q
    simp only [mem_Icc,mem_union,mem_Ioc];omega
  have h₀ : Disjoint (Icc 1 R) (Ioc R D) := by
    exact disjoint_left.mpr fun x h h' => (mem_Ioc.mp h').1.not_ge (mem_Icc.mp h).2
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul hl (series_pos hp) (by norm_num)
    ((by positivity : 0≤4*u).trans hl)) (Nat.cast_nonneg (α:=ℝ) H)
  have hw := mul_le_mul_of_nonneg_left (light_cost hn hs hx) (Nat.cast_nonneg (α:=ℝ) R)
  have ht := part_price hh hH hr hd
  rw [he,Arc.part,sum_union h₀] at hs'
  unfold Arc.part at ht ⊢
  linarith only [hv,hw,hs',ht,hc]

end
end A262954.Window
