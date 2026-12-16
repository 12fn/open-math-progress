import Rising
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
variable {f g : ℝ → ℝ} {P x y : ℝ}

theorem by_deriv (h : u ≤ v) (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, u ≤ x → x ≤ v → 0 ≤ g x) : f u ≤ f v := by
  have hh : MonotoneOn f (Set.Icc u v) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => hg x (interior_subset hx).1 (interior_subset hx).2)
  exact hh (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

theorem Rising.le (b : Rising f g P) (hu : 0≤u) (h : u≤v) (hv : v≤1) :
    f u ≤ f v :=
  by_deriv h b.diff (fun x hx hy => (b.bounds x (hu.trans hx) (hy.trans hv)).1)

theorem Rising.lip (b : Rising f g P) (hu : 0≤u) (h : u≤v) (hv : v≤1) :
    f v - f u ≤ P*(v-u) := by
  have hd (x) : HasDerivAt (fun x => P*x - f x) (P - g x) x := by
    have he := ((hasDerivAt_id' x).const_mul P).sub (b.diff x)
    rw [mul_one] at he
    exact he
  have hc := by_deriv h hd (fun x hx hy =>
    sub_nonneg.mpr (b.bounds x (hu.trans hx) (hy.trans hv)).2)
  linarith only [hc]

theorem Rising.diff_le (b : Rising f g P) (hx : 0≤x) (hy : x≤y)
    (hu : x≤u) (hv : v≤1) (hd : y-x ≤ v-u) :
    f y-f x ≤ f v-f u := by
  let w := y-x
  have he (t) : HasDerivAt (fun t => f (t+w)-f t) (g (t+w)-g t) t := by
    have hh := (b.diff (t+w)).comp t ((hasDerivAt_id' t).add_const w)
    rw [mul_one] at hh
    exact hh.sub (b.diff t)
  have hh := by_deriv hu he (fun t ht ht' => sub_nonneg.mpr <| b.mono t (t+w) (hx.trans ht)
    (by unfold w;linarith) (by unfold w;linarith))
  have ha := b.le (by unfold w;linarith : 0≤u+w) (by unfold w;linarith : u+w≤v) hv
  change f (x+w)-f x ≤ f (u+w)-f u at hh
  rw [show x+w=y by unfold w;ring] at hh
  exact hh.trans (sub_le_sub ha le_rfl)

end
end A262954.Wide
