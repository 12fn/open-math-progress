import PairWt
namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

def signal (c n U i : ℕ) : ℂ := row c (8*n+1) U (Sift.residual n i)

theorem all_sigma (hc : c=1 ∨ c=2) (hn : (2*H)^4≤n) (hf : ¬GoalAt n) :
    ∑ i ∈ range H, (sigma c (Sift.residual n i):ℝ) ≤ 8 := by
  have hp : primesTo 0 = ∅ := by decide
  simpa only [Straight.pool,candidates,hp,survivors,notMem_empty,IsEmpty.forall_iff,
    forall_const,filter_true] using Joint.sum_bound c hc hn hf 0

theorem smear_upper {f : ℕ → ℂ} (hw : 0<W) (hh : b+A+q*W ≤ H)
    (hf : ∀ j, j+A ≤ H → ∑ i ∈ range A, (f (j+i)).re ≤ u) :
    (smear W A q f b).re ≤ u := by
  induction q generalizing b with
  | zero =>
    rw [smear,Complex.re_sum]
    exact hf b (by omega)
  | succ q ih =>
    rw [Nat.succ_mul] at hh
    have hh' : (∑ i ∈ range W, (smear W A q f (b+i)).re) ≤ W*u := by
      simpa only [sum_const,card_range,nsmul_eq_mul] using
        (sum_le_sum (s:=range W) (fun i hi => ih (b:=b+i) (by have := mem_range.mp hi;omega)))
    rw [smear,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum,
      div_le_iff₀ (by positivity),mul_comm]
    exact hh'

theorem observed (hc : c=1 ∨ c=2) (hf : ¬GoalAt n)
    (hn : 2*(2*H)^4≤n) (ht : T^2 ≤ 8*n+1)
    (hu : 0<U) (hv : U≤T) (hV : ∀ r ≤ 8*n+1, (Nat.divisors r).card ≤ V)
    (hw : 0<W) (ha : A+q*W ≤ H) :
    (smear W A q (signal c n U) 0).re ≤ 8+A*cost H V T U := by
  let f (i) := (sigma c (Sift.residual n i):ℝ)
  have hp (i) : 0 ≤ f i := by
    unfold f
    exact_mod_cast sigma_nonneg hc (show Sift.residual n i%2=1 by unfold Sift.residual;omega)
  have h₀ := all_sigma hc (show (2*H)^4≤n by omega) hf
  apply smear_upper hw (by omega : 0+A+q*W≤H)
  intro j hj
  have hs : ∑ i ∈ range A, f (j+i) ≤ 8 := by
    have hs := (sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono hj) (fun i _ _ => hp i)).trans h₀
    rw [sum_range_add] at hs
    exact (le_add_of_nonneg_left (sum_nonneg (fun i _ => hp i))).trans hs
  have he (i) (hi : i ∈ range A) : (signal c n U (j+i)).re ≤ f (j+i) + cost H V T U := by
    rw [signal,Complex.ofReal_re]
    exact row_le hn ht hu hv hV (by have := mem_range.mp hi;omega) c
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add_left hs _

end
end A262954.Taper
