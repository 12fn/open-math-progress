import Branch

/-! The full planar neighborhood bound, without auxiliary chart assumptions. -/
noncomputable section
open Filter Topology Set
namespace Sharp
variable {n : ℕ} {a m : Fin n → ℝ} {b : ℝ}

def xeq (s : (Params n ℂ × ℝ) × ℝ) : ℝ :=
  (force (s.1.1, pt s.2 s.1.2)).re

theorem make_chart (h : Special a m b 0) : Nonempty (Chart a m b) := by
  let p := lineParams a m
  let q : Params n ℂ × ℝ := (p,0)
  have h0 : xeq (q,b) = 0 := congrArg Complex.re (is_root.mp (at_triple h)).2
  have hs : ContDiffAt ℝ 3 xeq (q,b) := by
    let d : (Params n ℂ × ℝ) × ℝ → Params n ℂ × ℂ :=
      fun s => (s.1.1, pt s.2 s.1.2)
    have hd : ContDiffAt ℝ 3 d (q,b) :=
      (contDiffAt_fst.fst).prodMk (pt_smooth contDiffAt_snd contDiffAt_fst.snd)
    have hh := ContDiffAt.comp (f := d) (g := force) (q,b) (force_smooth (at_triple h)) hd
    exact Complex.reCLM.contDiff.contDiffAt.comp (q,b) hh
  have hk (v : ℝ) (hv : HasDerivAt (fun t : ℝ => xeq (q,b+t • v)) 0 0) : v = 0 := by
    linarith [(x_deriv h v).unique hv]
  obtain ⟨g, hg, hc, _, hu⟩ := implicit_graph xeq q b h0 hs hk
  obtain ⟨ξ, hξ, hξc, he, hreg⟩ := branch h
  let graph := fun (r : Params n ℂ) (y : ℝ) => pt (g (r,y)) y
  let H := fun (r : Params n ℂ) (y : ℝ) => (force (r, graph r y)).im
  have hH : ContDiffAt ℝ 3 (fun s : Params n ℂ × ℝ => H s.1 s.2) q := by
    let d := fun s : Params n ℂ × ℝ => (s.1,graph s.1 s.2)
    have hd : ContDiffAt ℝ 3 d q := contDiffAt_fst.prodMk (pt_smooth hc contDiffAt_snd)
    have hdq : d q = (p,(b:ℂ)) := by
      change (p,pt (g q) 0) = _
      rw [hg, pt_zero]
    have hf : ContDiffAt ℝ 3 force (d q) := hdq.symm ▸ force_smooth (at_triple h)
    exact Complex.imCLM.contDiff.contDiffAt.comp q (ContDiffAt.comp (f := d) (g := force) q hf hd)
  have h1 : ContDiffAt ℝ 2 (fun s : Params n ℂ × ℝ => deriv (H s.1) s.2) q :=
    smooth_partial (h := H) hH (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun s : Params n ℂ × ℝ => deriv (deriv (H s.1)) s.2) q :=
    smooth_partial (h := fun r => deriv (H r)) h1 (by norm_num)
  have h3 : ContDiffAt ℝ 0 (fun s : Params n ℂ × ℝ => deriv (deriv (deriv (H s.1))) s.2) q :=
    smooth_partial (h := fun r => deriv (deriv (H r))) h2 (by norm_num)
  refine ⟨⟨ξ, hξ, hξc.differentiableAt (by norm_num), he, hreg, H, graph,
    ?_, ?_, h3.continuousAt, ?_⟩⟩
  · have ht : Tendsto (fun y : ℝ => y^2) (𝓝 0) (𝓝 0) := by
      simpa [Pi.pow_def] using! (continuousAt_id (x := (0:ℝ))).pow 2 |>.tendsto
    have ht' : Tendsto (fun y : ℝ => ((p,y),ξ (y^2))) (𝓝 0) (𝓝 (q,b)) := by
      have hc' := hξc.continuousAt.tendsto.comp ht
      rw [hξ] at hc'
      exact (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds hc'
    filter_upwards [ht.eventually he, ht'.eventually hu] with y hy hu'
    have hx : xeq ((p,y),ξ (y^2)) = 0 := by
      unfold xeq
      change (force (lineParams a m, pt (ξ (y^2)) y)).re = 0
      rw [line_force_re]
      exact sub_eq_zero.mpr hy
    have heq : ξ (y^2) = g (p,y) := hu' hx
    change (force (lineParams a m, pt (g (p,y)) y)).im = _
    rw [← heq, line_force_im]
  · filter_upwards [hH.eventually (by norm_num), h1.eventually (by norm_num),
      h2.eventually (by norm_num)] with s hs0 hs1 hs2
    have hc' : ContinuousAt (fun y => (s.1,y)) s.2 := by fun_prop
    have aux (J : Params n ℂ → ℝ → ℝ) (hJ : ContinuousAt (fun u : Params n ℂ × ℝ => J u.1 u.2) s) :
        ContinuousAt (J s.1) s.2 := by
      have He := ContinuousAt.comp (g := fun u : Params n ℂ × ℝ => J u.1 u.2) hJ hc'
      exact He
    exact ⟨aux H hs0.continuousAt, aux (fun p => deriv (H p)) hs1.continuousAt,
      aux (fun p => deriv (deriv (H p))) hs2.continuousAt⟩
  · intro I hI
    let f := fun w : Params n ℂ × ℂ => ((w.1,w.2.im),w.2.re)
    have ht : ContinuousAt f (p,(b:ℂ)) := by unfold f; fun_prop
    have he' : ∀ᶠ w in 𝓝 (p,(b:ℂ)), w.2.im ∈ I ∧
        (xeq (f w) = 0 → w.2.re = g (w.1,w.2.im)) := by
      have hci : ContinuousAt (fun w : Params n ℂ × ℂ => w.2.im) (p,(b:ℂ)) := by fun_prop
      have hi : ∀ᶠ w in 𝓝 (p,(b:ℂ)), w.2.im ∈ I := hci.preimage_mem_nhds hI
      exact Filter.Eventually.and hi (ht.eventually hu)
    obtain ⟨W, hw, U, hU, hs'⟩ := mem_nhds_prod_iff.mp he'
    refine ⟨U, hU, ?_⟩
    filter_upwards [hw] with r hr z hz
    obtain ⟨hy,hx⟩ := hs' (show (r,z) ∈ W ×ˢ U from ⟨hr, hz.2⟩)
    have hF := (is_root.mp hz.1).2
    have hx' : z.re = g (r,z.im) := hx (congrArg Complex.re hF)
    have hG : graph r z.im = z := by unfold graph; rw [← hx', pt_eta]
    exact ⟨z.im, ⟨hy, by unfold H; rw [hG, hF]; rfl⟩, hG⟩

/-- Every fixed line configuration has a neighborhood in all 3n real parameters. -/
theorem uniform_bound (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) :
    ∃ U : Set (Params n ℂ), IsOpen U ∧ lineParams a m ∈ U ∧
      ∀ p ∈ U, (physical p).encard ≤ n + 3 := by
  have he := neighborhood ha hm hn (fun _ h hs => (simple_graph ha hm hn h hs).1)
    (fun _ => make_chart)
  exact ⟨interior {p : Params n ℂ | (physical p).encard ≤ n + 3}, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr he, fun _ h => (interior_subset (s := {p : Params n ℂ | (physical p).encard ≤ n + 3})) h⟩

#print axioms make_chart
#print axioms uniform_bound
end Sharp
