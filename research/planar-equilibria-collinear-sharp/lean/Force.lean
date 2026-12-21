import Neighborhood
import Implicit

/-! Smoothness and directional derivatives of the physical force, viewing
the plane as a real normed space. -/
open Filter Topology Finset
noncomputable section
namespace Sharp
variable {n : ℕ} {a m : Fin n → ℝ} {z v : ℂ} {p : Params n ℂ}

def force (q : Params n ℂ × ℂ) := q.2 - ∑ i, term q.1 q.2 i

lemma is_root : z ∈ physical p ↔ (∀ i, z ≠ p.1 i) ∧ force (p,z) = 0 := by
  simp [physical, force, sub_eq_zero]

lemma force_smooth (h : z ∈ physical p) : ContDiffAt ℝ 3 force (p,z) := by
  refine contDiffAt_snd.sub (ContDiffAt.sum (f := fun i (q : Params n ℂ × ℂ) =>
    term q.1 q.2 i) fun i _ => ?_)
  have hne := sub_ne_zero.mpr (h.1 i)
  have hc : ContDiffAt ℝ 3 (fun q : Params n ℂ × ℂ => q.2-q.1.1 i) (p,z) := by fun_prop
  exact ((show ContDiffAt ℝ 3 (fun q : Params n ℂ × ℂ => q.1.2 i) (p,z) by fun_prop).div
    ((hc.norm ℝ hne).pow 3) (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))).smul hc

lemma dot_coords (u v : ℂ) : inner ℝ u v = u.re*v.re + u.im*v.im := by
  change (v * star u).re = _
  simp [Complex.mul_re]
  ring

def weight (p : Params n ℂ) (z : ℂ) (i : Fin n) := p.2 i / ‖z-p.1 i‖^3
def dweight (p : Params n ℂ) (z v : ℂ) (i : Fin n) :=
  -3 * weight p z i / ‖z-p.1 i‖^2 * inner ℝ (z-p.1 i) v
def jac (p : Params n ℂ) (z v : ℂ) : ℂ :=
  v - ∑ i, (weight p z i • v + dweight p z v i • (z-p.1 i))

lemma path_deriv (z v : ℂ) : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z

lemma force_deriv (h : z ∈ physical p) (v : ℂ) :
    HasDerivAt (fun t : ℝ => force (p, z + t • v)) (jac p z v) 0 := by
  have hw (i) : HasDerivAt (fun t : ℝ => weight p (z + t • v) i) (dweight p z v i) 0 := by
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h.1 i))
    have hd := ((path_deriv z v).sub_const (p.1 i)).norm_sq
    have hs := hd.sqrt (by simp [hn])
    have hh := (hasDerivAt_const (0:ℝ) (p.2 i)).div (hs.pow 3)
      (by simp [Real.sqrt_sq, hn])
    simp only [Pi.pow_def, Pi.div_def, Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at hh
    apply hh.congr_deriv
    unfold dweight weight
    norm_num
    field_simp
  have ht (i) : HasDerivAt (fun t : ℝ => term p (z+t • v) i)
      (weight p z i • v + dweight p z v i • (z-p.1 i)) 0 := by
    simpa only [zero_smul, add_zero] using!
      (hw i).fun_smul ((path_deriv z v).sub_const (p.1 i))
  exact (path_deriv z v).sub (HasDerivAt.fun_sum (u := univ) fun i _ => ht i)

lemma weight_eq (i : Fin n) :
    weight (lineParams a m) z i = wt a m z.re z.im i := by
  simp [weight, lineParams, wt, Complex.norm_def, Complex.normSq_apply, L, pow_two]

lemma axis_jac (h : z ∈ physical (lineParams a m)) (hz : z.im = 0) (v : ℂ) :
    let s := ∑ i, weight (lineParams a m) z i
    (jac (lineParams a m) z v).re = (1+2*s)*v.re ∧
    (jac (lineParams a m) z v).im = (1-s)*v.im := by
  let p := lineParams a m
  have him (i) : (z-p.1 i).im = 0 := by simp [p, lineParams, hz]
  have he (i) : dweight p z v i * (z-p.1 i).re = -3 * weight p z i * v.re := by
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h.1 i))
    have hh : ‖z-p.1 i‖^2 = (z-p.1 i).re * (z-p.1 i).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
    unfold dweight
    rw [dot_coords, him]
    have hn' : ‖z-p.1 i‖ ≠ 0 := hn
    field_simp
    rw [hh]
    ring
  have hr (i) : (weight p z i • v + dweight p z v i • (z-p.1 i)).re =
      weight p z i * (-2*v.re) := by
    rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, he]
    ring
  have hi (i) : (weight p z i • v + dweight p z v i • (z-p.1 i)).im =
      weight p z i * v.im := by
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, him, smul_zero, add_zero, smul_eq_mul]
  dsimp only
  unfold jac
  rw [Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum]
  dsimp only [p] at hr hi
  simp_rw [hr, hi, ← Finset.sum_mul]
  constructor <;> ring

lemma weight_pos (hm : ∀ i, 0 < p.2 i) (h : z ∈ physical p) (i) : 0 < weight p z i :=
  div_pos (hm i) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (h.1 i))) 3)

lemma jac_kernel (hm : ∀ i, 0 < p.2 i) (h : z ∈ physical p)
    (hnorm : ∑ i, weight p z i = 1) (hv : jac p z v = 0) (i) :
    inner ℝ (z-p.1 i) v = 0 := by
  unfold jac at hv
  rw [sum_add_distrib, ← Finset.sum_smul, hnorm, one_smul, sub_eq_zero] at hv
  have he : ∑ j, dweight p z v j • (z-p.1 j) = 0 := add_left_cancel (hv.symm.trans (add_zero _).symm)
  have hf := congrArg (fun w => inner ℝ w v) he
  rw [sum_inner, inner_zero_left] at hf
  simp_rw [real_inner_smul_left, dweight, mul_assoc, ← sq] at hf
  have hn (j) : -3 * weight p z j / ‖z-p.1 j‖^2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (weight_pos hm h j))
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (h.1 j))) _)
  have heq := (Finset.sum_eq_zero_iff_of_nonpos
    (fun j _ => mul_nonpos_of_nonpos_of_nonneg ((hn j).le)
      (sq_nonneg (inner ℝ (z-p.1 j) v)))).mp hf i (mem_univ i)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left (hn i).ne)

lemma regular_kernel (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    (h : z ∈ physical (lineParams a m))
    (hs : ∀ b, Special a m b 0 → z ≠ (b : ℂ))
    (hv : jac (lineParams a m) z v = 0) : v = 0 := by
  have hp (i) := weight_pos (p := lineParams a m) hm h i
  have hr := (real_plane z).mp h
  by_cases hz : z.im = 0
  · have hs' : ∑ i, weight (lineParams a m) z i ≠ 1 := by
      intro he
      apply hs z.re
      · rw [← hz]
        exact ⟨hr, by simpa only [weight_eq] using he⟩
      · exact Complex.ext rfl hz
    have hh := axis_jac h hz v
    dsimp only at hh
    rw [hv, Complex.zero_re, Complex.zero_im] at hh
    have hnn := Finset.sum_nonneg (s := univ) (fun i _ => (hp i).le)
    exact Complex.ext ((mul_eq_zero.mp hh.1.symm).resolve_left (by linarith))
      ((mul_eq_zero.mp hh.2.symm).resolve_left (sub_ne_zero.mpr hs'.symm))
  · have he : ∑ i, weight (lineParams a m) z i = 1 := by
      simp_rw [weight_eq]
      exact (hr.special hz).normed
    have h0 (i) : (z.re-a i) * v.re + z.im * v.im = 0 := by
      have hh := jac_kernel (p := lineParams a m) hm h he hv i
      rw [dot_coords] at hh
      simpa [lineParams] using hh
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij := ha (show i < j from Nat.zero_lt_one)
    have hr0 : (a j - a i) * v.re = 0 := by linear_combination h0 i - h0 j
    have hre := (mul_eq_zero.mp hr0).resolve_left (sub_pos.mpr hij).ne'
    have him : z.im * v.im = 0 := by simpa [hre] using h0 i
    exact Complex.ext hre ((mul_eq_zero.mp him).resolve_left hz)

theorem simple_graph (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    (h : z ∈ physical (lineParams a m))
    (hs : ∀ b, Special a m b 0 → z ≠ (b : ℂ)) :
    LocalBound (lineParams a m) {z} 1 ∧
    ∃ g : Params n ℂ → ℂ, g (lineParams a m) = z ∧ ContinuousAt g (lineParams a m) ∧
      ∀ᶠ q in 𝓝 (lineParams a m), g q ∈ physical q := by
  obtain ⟨g, hg, hc, hr, hu⟩ := implicit_graph force (lineParams a m) z
    (is_root.mp h).2 (force_smooth h)
    (fun v hv => regular_kernel ha hm hn h hs ((force_deriv h v).unique hv))
  constructor
  · obtain ⟨W, hw, V, hv, he⟩ := mem_nhds_prod_iff.mp hu
    refine ⟨interior V, isOpen_interior,
      Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hv), ?_⟩
    filter_upwards [hw] with q hq
    rw [Set.encard_le_one_iff]
    rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩
    have ex : x = g q := he (show (q,x) ∈ W ×ˢ V from ⟨hq, interior_subset h1⟩) (is_root.mp hx).2
    exact ex.trans (show y = g q from he (show (q,y) ∈ W ×ˢ V from
      ⟨hq, interior_subset h2⟩) (is_root.mp hy).2).symm
  · refine ⟨g, hg, hc.continuousAt, ?_⟩
    have hn' : ∀ᶠ q in 𝓝 (lineParams a m), ∀ i, g q ≠ q.1 i := by
      apply eventually_all.mpr
      intro i
      have hd : ContinuousAt (fun q => g q - q.1 i) (lineParams a m) :=
        hc.continuousAt.sub (by fun_prop)
      filter_upwards [hd.eventually_ne (sub_ne_zero.mpr (hg ▸ h.1 i))] with q he
      exact sub_ne_zero.mp he
    filter_upwards [hr, hn'] with q hq hq'
    exact is_root.mpr ⟨hq',hq⟩

#print axioms simple_graph
end Sharp
