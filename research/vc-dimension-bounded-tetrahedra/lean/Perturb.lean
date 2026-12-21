import Geometry

open Set Filter Topology
noncomputable section
namespace Tetra

def Realizes (p : I → E) (y : I → Bool) : Prop :=
  ∃ v : J → E, AffineIndependent ℝ v ∧
    (0 : E) ∈ interior (convexHull ℝ (range v)) ∧
    ∀ i, (y i = true → p i ∈ interior (convexHull ℝ (range v))) ∧
         (y i = false → p i ∉ convexHull ℝ (range v))

lemma dot_cont (x : E) : Continuous (fun z : E => dot z x) := by
  unfold dot
  fun_prop

lemma dot_swap (a b : E) : dot a b = dot b a := by unfold dot; ring

lemma interior_of_strict {n : J → E} {b : W} {x : E}
    (h : ∀ j, dot (n j) x < b j) :
    x ∈ interior {z | ∀ j, dot (n j) z ≤ b j} := by
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ z in 𝓝 x, ∀ j, dot (n j) z ≤ b j
  apply eventually_all.mpr
  intro j
  have a : Continuous (fun z => dot (n j) z) := by unfold dot; fun_prop
  exact (a.continuousAt.eventually (eventually_lt_nhds (h j))).mono (fun _ q => q.le)

lemma positive_near (n d : J → E) (hp : ∀ j, 0 < weights n j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, 0 < weights (fun k => n k + t • d k) j := by
  apply eventually_all.mpr
  intro j
  let g := fun t : ℝ => weights (fun k => n k + t • d k) j
  have g0 : 0 < g 0 := by simpa [g] using hp j
  have c : Continuous g := by
    fin_cases j <;> simp [g,weights,det,dot,cross] <;> fun_prop
  exact (c.continuousAt.eventually (eventually_gt_nhds g0)).filter_mono nhdsWithin_le_nhds

lemma keep (x n d : E) (b : ℝ) (h : dot n x ≤ b)
    (hd : dot n x = b → dot x d = -1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, dot (n + t • d) x < b := by
  rcases h.eq_or_lt with he | hl
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [dot_swap, dot_add, dot_smul, hd he, dot_swap, he]
    linarith
  · have c : Continuous (fun t : ℝ => dot (n + t • d) x) :=
      (dot_cont x).comp (by fun_prop : Continuous (fun t : ℝ => n + t • d))
    have h0 : dot (n + (0:ℝ) • d) x < b := by simpa
    exact (c.continuousAt.eventually (eventually_lt_nhds h0)).filter_mono nhdsWithin_le_nhds

lemma exclude (x n d : E) (b : ℝ) (h : b ≤ dot n x)
    (hd : dot n x = b → dot x d = 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, b < dot (n + t • d) x := by
  rcases h.eq_or_lt with he | hl
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [dot_swap, dot_add, dot_smul, hd he.symm, dot_swap, he]
    linarith
  · have c : Continuous (fun t : ℝ => dot (n + t • d) x) :=
      (dot_cont x).comp (by fun_prop : Continuous (fun t : ℝ => n + t • d))
    have h0 : b < dot (n + (0:ℝ) • d) x := by simpa
    exact (c.continuousAt.eventually (eventually_gt_nhds h0)).filter_mono nhdsWithin_le_nhds


/-- One perturbation parameter works simultaneously for every facet and point. -/
lemma perturb (p : I → E) (y : I → Bool) (n : J → E) (b : W)
    (hb : ∀ j, 0 < b j) (hp : ∀ j, 0 < weights n j)
    (move : ∀ j, ∃ d : E, ∀ i, dot (n j) (p i) = b j →
      dot (p i) d = if y i then -1 else 1)
    (hin : ∀ i, y i = true → ∀ j, dot (n j) (p i) ≤ b j)
    (hout : ∀ i, y i = false → ∃ j, b j ≤ dot (n j) (p i)) : Realizes p y := by
  choose d hd using move
  let N := fun (t : ℝ) j => n j + t • d j
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      (y i = true → ∀ j, dot (N t j) (p i) < b j) ∧
      (y i = false → ∃ j, b j < dot (N t j) (p i)) := by
    apply eventually_all.mpr
    intro i
    cases hi : y i with
    | true =>
      simp only [Bool.true_eq_false, false_implies, and_true, forall_const]
      exact eventually_all.mpr fun j => keep (p i) (n j) (d j) (b j) (hin i hi j)
        (fun h => by simpa [hi] using hd j i h)
    | false =>
      obtain ⟨j,h⟩ := hout i hi
      have q := exclude (p i) (n j) (d j) (b j) h (fun h' => by simpa [hi] using hd j i h')
      filter_upwards [q] with t ht
      exact ⟨by simp, fun _ => ⟨j,ht⟩⟩
  obtain ⟨t,h₁,h₂⟩ := (good.and (positive_near n d hp)).exists
  obtain ⟨v,hv,hT⟩ := geometry (N t) b hb h₂
  refine ⟨v,hv,?_⟩
  rw [hT]
  refine ⟨interior_of_strict (fun j => ?_), fun i => ⟨fun h =>
    interior_of_strict ((h₁ i).1 h), fun h hmem => ?_⟩⟩
  · simpa [dot] using hb j
  · obtain ⟨j,hj⟩ := (h₁ i).2 h
    exact (hmem j).not_gt hj

end Tetra
