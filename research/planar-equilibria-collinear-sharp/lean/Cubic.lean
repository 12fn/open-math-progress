import Weights

/-! Compute the physical cubic derivative on any differentiable implicit
branch in u = y². Only the branch equation and local regularity are inputs. -/
open Filter Topology Finset
noncomputable section
namespace Sharp

variable {n : ℕ} {a m : Fin n → ℝ} {ξ : ℝ → ℝ} {r : ℝ}

def along (a m : Fin n → ℝ) (ξ : ℝ → ℝ) (i : Fin n) (u : ℝ) :=
  m i / (Real.sqrt ((ξ u - a i)^2 + u))^3

def Q (a m : Fin n → ℝ) (ξ : ℝ → ℝ) (u : ℝ) := 1 - ∑ i, along a m ξ i u

lemma along_deriv (i : Fin n) (hξ : HasDerivAt ξ r 0) (hx : ξ 0 ≠ a i) :
    let w := wt a m (ξ 0) 0 i
    let v := (ξ 0 - a i)⁻¹
    HasDerivAt (along a m ξ i) ((-3*r)*(w*v) - 3/2*(w*v^2)) 0 := by
  have hn := sub_ne_zero.mpr hx
  have hd : HasDerivAt (fun u => (ξ u - a i)^2 + u)
      (2*(ξ 0 - a i)*r + 1) 0 := by
    simpa [Pi.pow_def, Pi.add_def] using! ((hξ.sub_const (a i)).pow 2).add (hasDerivAt_id' (0:ℝ))
  have hs := hd.sqrt (by simp [hn])
  have hp := hs.pow 3
  have hm := (hasDerivAt_const (0:ℝ) (m i)).div hp
    (by simp [Real.sqrt_sq_eq_abs, hn])
  dsimp only
  convert! hm using 1
  simp only [wt, L, Pi.pow_apply, Nat.cast_ofNat, add_zero, Real.sqrt_sq_eq_abs, Nat.reduceSub]
  norm_num [Real.sqrt_sq_eq_abs]
  have ha := abs_ne_zero.mpr hn
  field_simp
  rw [show |ξ 0 - a i|^4 = (ξ 0 - a i)^4 by rw [show 4 = (2:ℕ)*2 by decide, pow_mul, sq_abs, pow_mul]]
  ring

theorem Q_deriv (h : Special a m (ξ 0) 0) (hξ : HasDerivAt ξ r 0)
    (he : ∀ᶠ u in 𝓝 0, ξ u = ∑ i, along a m ξ i u * (ξ u - a i)) :
    let W := wt a m (ξ 0) 0
    let V := fun i => (ξ 0-a i)⁻¹
    HasDerivAt (Q a m ξ) (3/2 * (second W V - (mean W V)^2)) 0 := by
  let W := wt a m (ξ 0) 0
  let V := fun i => (ξ 0-a i)⁻¹
  have hx (i) : ξ 0 ≠ a i := (axis_iff.mp h.toRoot).1 i
  have ha (i) : HasDerivAt (along a m ξ i)
      ((-3*r)*(W i*V i) - 3/2*(W i*V i^2)) 0 := along_deriv i hξ (hx i)
  have hg (i) : HasDerivAt (fun u => along a m ξ i u * (ξ u-a i))
      ((-2*r)*W i - 3/2*(W i*V i)) 0 := by
    have h0 : along a m ξ i 0 = W i := by simp [W, wt, along, L]
    have hn := sub_ne_zero.mpr (hx i)
    convert! (ha i).mul (hξ.sub_const (a i)) using 1
    rw [h0]
    dsimp only [V]
    field_simp
    ring
  have hg' := HasDerivAt.fun_sum (u := univ) (fun i _ => hg i)
  have hr := hξ.unique (hg'.congr_of_eventuallyEq he)
  rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, show ∑ i, W i = 1 from h.normed] at hr
  have hr' : r = -mean W V / 2 := by unfold mean; linarith
  have ha' := HasDerivAt.fun_sum (u := univ) (fun i _ => ha i)
  convert! ha'.const_sub 1 using 1
  rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr']
  change 3/2 * (second W V - (mean W V)^2) =
    -(-3*(-mean W V/2) * mean W V - 3/2 * second W V)
  ring

def Regular (q : ℝ → ℝ) : Prop :=
  ∀ᶠ u in 𝓝 (0:ℝ), DifferentiableAt ℝ q u ∧ DifferentiableAt ℝ (deriv q) u ∧
    DifferentiableAt ℝ (deriv (deriv q)) u

lemma chain_sq {q : ℝ → ℝ} {y : ℝ} (hq : DifferentiableAt ℝ q (y^2)) :
    HasDerivAt (fun x => q (x^2)) (deriv q (y^2) * (2*y)) y := by
  have hs : HasDerivAt (fun x : ℝ => x^2) (2*y) y := by
    simpa [Pi.pow_def] using! (hasDerivAt_id' y).pow 2
  exact hq.hasDerivAt.comp (h := fun x : ℝ => x^2) y hs

lemma transverse {q : ℝ → ℝ} (hq : Regular q) :
    deriv (deriv (deriv (fun y => y * q (y^2)))) 0 = 6 * deriv q 0 := by
  have ht : Tendsto (fun y : ℝ => y^2) (𝓝 0) (𝓝 0) := by
    simpa [Pi.pow_def] using! (continuousAt_id (x := (0:ℝ))).pow 2 |>.tendsto
  let f1 := fun y : ℝ => q (y^2) + 2*y^2 * deriv q (y^2)
  let f2 := fun y : ℝ => 6*y * deriv q (y^2) + 4*y^3 * deriv (deriv q) (y^2)
  have e1 : deriv (fun y => y * q (y^2)) =ᶠ[𝓝 (0:ℝ)] f1 := by
    filter_upwards [ht.eventually hq] with y hd
    apply HasDerivAt.deriv
    convert! (hasDerivAt_id' y).mul (chain_sq hd.1) using 1
    unfold f1
    ring
  have e2 : deriv f1 =ᶠ[𝓝 (0:ℝ)] f2 := by
    filter_upwards [ht.eventually hq] with y hd
    apply HasDerivAt.deriv
    convert! (chain_sq hd.1).add
      (((hasDerivAt_id' y).pow 2 |>.const_mul 2).mul (chain_sq hd.2.1)) using 1
    simp only [f2, Pi.pow_apply]
    ring
  have hh := (ht.eventually hq).self_of_nhds
  rw [e1.deriv.deriv_eq, e2.deriv_eq]
  apply HasDerivAt.deriv
  convert! (((hasDerivAt_id' (0:ℝ)).const_mul 6).mul (chain_sq hh.2.1)).add
    (((hasDerivAt_id' (0:ℝ)).pow 3 |>.const_mul 4).mul (chain_sq hh.2.2)) using 1
  norm_num

theorem cubic (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    (h : Special a m (ξ 0) 0) (hξ : HasDerivAt ξ r 0)
    (he : ∀ᶠ u in 𝓝 0, ξ u = ∑ i, along a m ξ i u * (ξ u - a i))
    (hq : Regular (Q a m ξ)) :
    0 < deriv (deriv (deriv (fun y => y * Q a m ξ (y^2)))) 0 := by
  rw [transverse hq, (Q_deriv h hξ he).deriv]
  have H := schur_positive ha hm hn h
  dsimp only at H
  linarith [H.1, H.2]

#print axioms Q_deriv
#print axioms cubic
end Sharp
