import Decrease
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open BoxSum (block block_step)

theorem lower_abel {f g : ℕ → ℝ} (hx : 1≤X)
    (ha : ∀ d, 1≤d → d<X → g (d+1) ≤ g d)
    (hn : 0 ≤ g X) (hb : ∀ d, 1≤d → d≤X → -u ≤ block f 0 d) :
    -(g 1*u) ≤ block (fun d => g d*f d) 0 X := by
  have he (i : ℕ) (hi : 1≤ i) (hh : i≤X) : g i * block f 0 i - (g 1-g i)*u ≤
      block (fun d => g d*f d) 0 i := by
    induction i,hi using Nat.le_induction with
    | base => simp [BoxSum.block,show Ioc (0:ℕ) 1 = {1} by decide]
    | succ j hj ih =>
      specialize ih (by omega)
      have ht := mul_le_mul_of_nonneg_left (hb j hj (by omega))
        (sub_nonneg.mpr (ha j hj hh))
      rw [block_step _ (Nat.zero_le j),block_step _ (Nat.zero_le j)]
      linarith only [ih,ht]
  linarith only [he X hx le_rfl,mul_le_mul_of_nonneg_left (hb X hx le_rfl) hn]

def rowTerm (n d i : ℕ) : ℝ :=
  if Rough 2 d then
    (tone (fun k => band k (grid n)) 1 n d i +
      tone (fun k => band k (grid n)) 2 n d i).re else 0

def front (n i X : ℕ) := block (fun d => rowTerm n d i) 0 X

theorem vanish (h : 112*d ≤ grid n) (i : ℕ) : rowTerm n d i=0 := by
  have hv := band_empty (show 2*(56*d)≤grid n by omega)
  simp [rowTerm,tone,hv]

theorem front_eq (n i X : ℕ) :
    front n i X = ∑ d ∈ Ioc (grid n/112) X,rowTerm n d i := by
  symm
  apply sum_subset (Ioc_subset_Ioc_left (Nat.zero_le _))
  intro d hd hh
  have ht := (mem_Ioc.mp hd).2
  rw [mem_Ioc] at hh
  exact vanish (by omega) i

theorem osc_eq (hn : 40000000<n) (hi : i<height n) :
    (oscillatory n i).re = block (fun d =>
      Majority.weight (spanT n) (12*bits n) (res n i) d * rowTerm n d i) 0 (2*spanT n) := by
  unfold BoxSum.block rowTerm
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,
    show Ioc 0 (2*spanT n) = Icc 1 (2*spanT n) by ext; simp;omega]
  rw [oscillatory,layer,layer,← sum_add_distrib,Complex.re_sum]
  apply sum_congr rfl
  intro d hd
  rw [chan,chan,← mul_add,panel_eq (setup hn) hi (mem_rough.mp hd).1,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem osc_lower (hn : 40000000<n) (hi : i<height n) (hu : 0≤u)
    (hb : ∀ X, 1≤X → X≤2*spanT n → -u/4 ≤ front n i X) :
    -u/2 ≤ (oscillatory n i).re := by
  have ht := (setup hn).pos
  have hr : res n i ≤ (spanT n)^2 :=
    le_trans (by unfold res;omega) (setup hn).upper
  rw [osc_eq hn hi]
  have he := lower_abel (g:=Majority.weight (spanT n) (12*bits n) (res n i))
    (f:=fun d => rowTerm n d i) (u:=u/4) (by omega : 1≤2*spanT n)
    (fun d _ h => decrease ht hr h _) (weight_in ht hr le_rfl _).1
    (fun d ha hh => by rw [← neg_div]; exact hb d ha hh)
  apply le_trans _ he
  linarith only [mul_le_mul_of_nonneg_right
    (weight_in ht hr (by omega : 1≤2*spanT n) (12*bits n)).2 hu]

end
end A262954.Wide
