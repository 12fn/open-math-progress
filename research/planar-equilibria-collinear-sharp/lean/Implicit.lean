import Mathlib

/-! A finite-dimensional smooth implicit function obtained by inverting
(p,x) ↦ (p,F(p,x)). The kernel test uses only directional derivatives. -/
noncomputable section
open Set Filter Topology
namespace Sharp
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem implicit_graph [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (F : P × E → E) (p : P) (x : E) (h0 : F (p,x) = 0)
    (hf : ContDiffAt ℝ 3 F (p,x))
    (hk : ∀ v : E, HasDerivAt (fun t : ℝ => F (p, x + t • v)) 0 0 → v = 0) :
    ∃ g : P → E, g p = x ∧ ContDiffAt ℝ 3 g p ∧
      (∀ᶠ q in 𝓝 p, F (q, g q) = 0) ∧
      (∀ᶠ z in 𝓝 (p,x), F z = 0 → z.2 = g z.1) := by
  let G : P × E → P × E := fun z => (z.1,F z)
  have hg : ContDiffAt ℝ 3 G (p,x) := contDiffAt_fst.prodMk hf
  have h3 : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  let D := fderiv ℝ G (p,x)
  have hd : HasFDerivAt G D (p,x) := (hg.differentiableAt h3).hasFDerivAt
  have hker (w : P × E) (hw : D w = 0) : w = 0 := by
    have hw1 : w.1 = 0 := by
      have hh := hd.fst.unique (hasFDerivAt_fst (𝕜 := ℝ))
      have hh' := DFunLike.congr_fun hh w
      change (D w).1 = w.1 at hh'
      rw [hw] at hh'
      exact hh'.symm
    obtain ⟨u,v⟩ := w
    change u = 0 at hw1
    subst u
    have ht : HasDerivAt (fun t : ℝ => (p, x + t • v)) ((0:P),v) 0 := by
      simpa using! (hasDerivAt_const (0:ℝ) p).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
    have hd' := hd.snd.comp_hasDerivAt_of_eq (0:ℝ) ht (by simp)
    have hv : v = 0 := hk v (hd'.congr_deriv (show (D (0,v)).2 = 0 by rw [hw]; rfl))
    exact Prod.ext rfl hv
  have hinj : Function.Injective D := by
    intro u v he
    exact sub_eq_zero.mp (hker _ (by rw [map_sub, he, sub_self]))
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj
  let d : (P × E) ≃L[ℝ] (P × E) := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have hdg : HasFDerivAt G (d : (P × E) →L[ℝ] (P × E)) (p,x) := hd
  let e := hg.toOpenPartialHomeomorph G hdg h3
  have hx : (p,x) ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hdg h3
  have he : e (p,x) = (p,0) := Prod.ext rfl h0
  have hy : (p,(0:E)) ∈ e.target := he ▸ e.map_source hx
  let g := fun q : P => (e.symm (q,0)).2
  have hge : ContDiffAt ℝ 3 e.symm (p,0) := by
    rw [← he]
    exact hg.to_localInverse hdg h3
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · unfold g
    rw [← he, e.left_inv hx]
  · exact (hge.comp p (show ContDiffAt ℝ 3 (fun q : P => (q,(0:E))) p by fun_prop)).snd
  · have ht : ContinuousAt (fun q : P => (q,(0:E))) p := by fun_prop
    filter_upwards [ht.preimage_mem_nhds (e.open_target.mem_nhds hy)] with q hq
    have hq' := e.right_inv (show (q,(0:E)) ∈ e.target from hq)
    have h1 : (e.symm (q,0)).1 = q := congrArg Prod.fst hq'
    have h2 : F (e.symm (q,0)) = 0 := congrArg Prod.snd hq'
    change F (q,(e.symm (q,0)).2) = 0
    rw [show (q, (e.symm (q,0)).2) = e.symm (q,0) from Prod.ext h1.symm rfl, h2]
  · filter_upwards [e.open_source.mem_nhds hx] with z hz hz'
    have hez : e z = (z.1,0) := Prod.ext rfl hz'
    unfold g
    rw [← hez, e.left_inv hz]

lemma smooth_partial {h : P → ℝ → ℝ} {z : P × ℝ} {j k : WithTop ℕ∞}
    (hc : ContDiffAt ℝ j (fun q : P × ℝ => h q.1 q.2) z) (hk : k+1 ≤ j) :
    ContDiffAt ℝ k (fun q : P × ℝ => deriv (h q.1) q.2) z := by
  have h2 : ContDiffAt ℝ j (Function.uncurry (fun q : P × ℝ => h q.1)) (z,z.2) :=
    ContDiffAt.comp (g := fun q : P × ℝ => h q.1 q.2) (z,z.2) hc (show ContDiffAt ℝ j (fun u : (P × ℝ) × ℝ => (u.1.1,u.2)) (z,z.2) by fun_prop)
  have hh := h2.fderiv (contDiffAt_snd (𝕜 := ℝ) (p := z)) hk
  exact hh.clm_apply (contDiffAt_const (c := (1:ℝ)))

#print axioms implicit_graph
end Sharp
