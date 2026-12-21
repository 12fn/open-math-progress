import Force

/-! A regular scalar equation in x, with u allowed to be negative. -/
noncomputable section
open Filter Topology
namespace Sharp
variable {n : ℕ} {a m : Fin n → ℝ} {b : ℝ}

def pt (x y : ℝ) : ℂ := ⟨x,y⟩
@[simp] lemma pt_re (x y) : (pt x y).re = x := rfl
@[simp] lemma pt_im (x y) : (pt x y).im = y := rfl
@[simp] lemma pt_zero (x) : pt x 0 = ↑x := rfl
@[simp] lemma pt_eta (z : ℂ) : pt z.re z.im = z := rfl

lemma pt_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {f g : E → ℝ}
    (hf : ContDiffAt ℝ 3 f p) (hg : ContDiffAt ℝ 3 g p) :
    ContDiffAt ℝ 3 (fun q => pt (f q) (g q)) p := by
  have eq : (fun q => pt (f q) (g q)) =
      fun q => Complex.ofRealCLM (f q) + Complex.ofRealCLM (g q) * Complex.I := by
    funext q
    apply Complex.ext <;> simp
  rw [eq]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p hf).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hg).mul contDiffAt_const)

def liftWeight (a m : Fin n → ℝ) (i : Fin n) (u : ℝ × ℝ) :=
  m i / (Real.sqrt ((u.2 - a i)^2 + u.1))^3

def liftX (a m : Fin n → ℝ) (u : ℝ × ℝ) :=
  u.2 - ∑ i, liftWeight a m i u * (u.2 - a i)

lemma line_force_re (a m : Fin n → ℝ) (x y : ℝ) :
    (force (lineParams a m, pt x y)).re = liftX a m (y^2,x) := by
  have he (i) : (term (lineParams a m) (pt x y) i).re =
      liftWeight a m i (y^2,x) * (x - a i) := by
    change (weight (lineParams a m) (pt x y) i • (pt x y - (a i : ℂ))).re = _
    rw [Complex.smul_re, weight_eq, smul_eq_mul]
    simp [liftWeight, wt, L]
  unfold force liftX
  rw [Complex.sub_re, Complex.re_sum]
  simp only [pt_re, he]

lemma line_force_im (a m : Fin n → ℝ) (ξ : ℝ → ℝ) (y : ℝ) :
    (force (lineParams a m, pt (ξ (y^2)) y)).im = y * Q a m ξ (y^2) := by
  have he (i) : (term (lineParams a m) (pt (ξ (y^2)) y) i).im =
      along a m ξ i (y^2) * y := by
    change (weight (lineParams a m) (pt (ξ (y^2)) y) i •
      (pt (ξ (y^2)) y - (a i : ℂ))).im = _
    rw [Complex.smul_im, weight_eq, smul_eq_mul]
    simp [along, wt, L]
  unfold force Q
  rw [Complex.sub_im, Complex.im_sum]
  simp only [pt_im, he, ← Finset.sum_mul]
  ring

lemma at_triple (h : Special a m b 0) :
    (b:ℂ) ∈ physical (lineParams a m) :=
  (real_plane _).mpr h.toRoot

lemma x_deriv (h : Special a m b 0) (v : ℝ) :
    HasDerivAt (fun t : ℝ => (force (lineParams a m, ↑(b + t • v))).re) (3*v) 0 := by
  have hh := axis_jac (at_triple h) rfl (v:ℂ)
  have hj : (jac (lineParams a m) (b:ℂ) (v:ℂ)).re = 3*v := by
    have e := hh.1
    simp only [weight_eq, Complex.ofReal_re, Complex.ofReal_im, h.normed] at e
    linarith
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (force_deriv (at_triple h) (v:ℂ))
  have he : (fun t : ℝ => (force (lineParams a m, ↑(b + t • v))).re) =
      Complex.reCLM ∘ (fun t : ℝ => force (lineParams a m, (b:ℂ) + t • (v:ℂ))) := by
    ext t
    simp [Complex.real_smul]
  rw [he]
  exact hd.congr_deriv hj

lemma lift_smooth (h : Special a m b 0) (i : Fin n) :
    ContDiffAt ℝ 3 (liftWeight a m i) (0,b) := by
  have hs : 0 < (b-a i)^2 + 0 := by simpa [L] using h.pos i
  have hf : ContDiffAt ℝ 3 (fun u : ℝ × ℝ => (u.2 - a i)^2 + u.1) (0,b) := by fun_prop
  exact contDiffAt_const.div ((hf.sqrt hs.ne').pow 3)
    (pow_ne_zero 3 (Real.sqrt_pos_of_pos hs).ne')

theorem branch (h : Special a m b 0) :
    ∃ ξ : ℝ → ℝ, ξ 0 = b ∧ ContDiffAt ℝ 3 ξ 0 ∧
      (∀ᶠ u in 𝓝 0, ξ u = ∑ i, along a m ξ i u * (ξ u - a i)) ∧ Regular (Q a m ξ) := by
  have hF : ContDiffAt ℝ 3 (liftX a m) (0,b) := by
    refine contDiffAt_snd.sub (ContDiffAt.sum (f := fun i (u : ℝ × ℝ) =>
      liftWeight a m i u * (u.2 - a i)) fun i _ => ?_)
    exact (lift_smooth h i).mul (by fun_prop)
  have h0 : liftX a m (0,b) = 0 := by
    have he := line_force_re a m b 0
    rw [pt_zero, (is_root.mp (at_triple h)).2] at he
    simpa using he.symm
  have hk (v : ℝ) (hv : HasDerivAt (fun t : ℝ => liftX a m (0,b+t • v)) 0 0) : v = 0 := by
    have he (t : ℝ) : (force (lineParams a m, ↑(b+t • v))).re = liftX a m (0,b+t • v) := by
      simpa using line_force_re a m (b+t • v) 0
    have hd := x_deriv h v
    simp_rw [he] at hd
    linarith [hd.unique hv]
  obtain ⟨ξ, hξ, hc, hx, _⟩ := implicit_graph (liftX a m) 0 b h0 hF hk
  refine ⟨ξ, hξ, hc, ?_, ?_⟩
  · filter_upwards [hx] with u hu
    exact sub_eq_zero.mp hu
  · have hq : ContDiffAt ℝ 3 (Q a m ξ) 0 := by
      refine contDiffAt_const.sub (ContDiffAt.sum (f := along a m ξ) fun i _ => ?_)
      have he : ContDiffAt ℝ 3 (liftWeight a m i) (0, ξ 0) := hξ.symm ▸ lift_smooth h i
      exact ContDiffAt.comp (g := liftWeight a m i) (f := fun u => (u,ξ u)) 0 he (contDiffAt_id.prodMk hc)
    filter_upwards [hq.eventually (by norm_num)] with u hu
    have h1 : ContDiffAt ℝ 2 (deriv (Q a m ξ)) u := hu.derivWithin (by norm_num)
    have h2 : ContDiffAt ℝ 1 (deriv (deriv (Q a m ξ))) u := h1.derivWithin (by norm_num)
    exact ⟨hu.differentiableAt (by norm_num), h1.differentiableAt (by norm_num),
      h2.differentiableAt (by norm_num)⟩

#print axioms branch
end Sharp
