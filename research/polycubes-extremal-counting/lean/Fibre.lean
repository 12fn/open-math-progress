import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Ring

/-! Subadditivity of hull volume for arbitrary sums of heights, §3. -/
namespace Extremal
open MeasureTheory Set Topology

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

def liftHull (b : I → D) (h : I → ℝ) : Set (D × ℝ) :=
  convexHull ℝ (range (fun i => (b i,h i)))

def join (b : I → D) (h k : I → ℝ) : Set (D × ℝ) :=
  {p | ∃ u v, (p.1,u) ∈ liftHull b h ∧ (p.1,v) ∈ liftHull b k ∧ p.2 = u + v}

theorem join_convex (b : I → D) (h k : I → ℝ) : Convex ℝ (join b h k) := by
  rw [convex_iff_add_mem]
  rintro ⟨x,a⟩ ⟨u,v,hu,hv,ha⟩ ⟨y,d⟩ ⟨w,z,hw,hz,hd⟩ r s hr hs eq
  have h₁ := (convex_iff_add_mem.mp (convex_convexHull ℝ _)) hu hw hr hs eq
  have h₂ := (convex_iff_add_mem.mp (convex_convexHull ℝ _)) hv hz hr hs eq
  refine ⟨r • u + s • w, r • v + s • z, h₁, h₂, ?_⟩
  change a = u+v at ha
  change d = w+z at hd
  change r • a + s • d = _
  rw [ha,hd]
  simp only [smul_eq_mul]
  ring

theorem sum_fibre (b : I → D) (h k : I → ℝ) : liftHull b (h+k) ⊆ join b h k := by
  refine convexHull_min ?_ (join_convex b h k)
  rintro _ ⟨i,rfl⟩
  exact ⟨h i,k i,subset_convexHull ℝ _ ⟨i,rfl⟩,subset_convexHull ℝ _ ⟨i,rfl⟩,rfl⟩

private theorem fibre_interval {s : Set (D × ℝ)} (hc : IsCompact s)
    (hv : Convex ℝ s) (x : D) (hn : (Prod.mk x ⁻¹' s).Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ Prod.mk x ⁻¹' s = Icc a b := by
  have emb : IsClosedEmbedding (Prod.mk x : ℝ → D × ℝ) := by
    refine ⟨isEmbedding_prodMkRight x, ?_⟩
    have h : range (Prod.mk x : ℝ → D × ℝ) = Prod.fst ⁻¹' {x} := by
      ext ⟨y,u⟩
      simp [eq_comm]
    rw [h]
    exact isClosed_singleton.preimage continuous_fst
  have compact := emb.isCompact_preimage hc
  have convex : Convex ℝ (Prod.mk x ⁻¹' s) := by
    rw [convex_iff_add_mem]
    intro u hu v hv' a b ha hb eq
    have mem := convex_iff_add_mem.mp hv (show (x,u) ∈ s from hu) (show (x,v) ∈ s from hv') ha hb eq
    rw [Prod.smul_mk, Prod.smul_mk,Prod.mk_add_mk,← add_smul,eq,one_smul] at mem
    exact mem
  obtain ⟨a,ha⟩ := compact.exists_isLeast hn
  obtain ⟨b,hb⟩ := compact.exists_isGreatest hn
  exact ⟨a,b,ha.2 hb.1, Subset.antisymm
    (fun _ hm => ⟨ha.2 hm,hb.2 hm⟩) (convex.ordConnected.out ha.1 hb.1)⟩

variable [Finite I]

theorem fibre_bound (b : I → D) (h k : I → ℝ) {A : Set (D × ℝ)}
    (inc : A ⊆ join b h k) (x : D) :
    volume (Prod.mk x ⁻¹' A) ≤
      volume (Prod.mk x ⁻¹' liftHull b h) + volume (Prod.mk x ⁻¹' liftHull b k) := by
  rcases (Prod.mk x ⁻¹' A).eq_empty_or_nonempty with he | ⟨t,ht⟩
  · rw [he,measure_empty]
    exact zero_le
  obtain ⟨u,v,hu,hv,_⟩ := inc ht
  have ci (f : I → ℝ) : IsCompact (liftHull b f) :=
    (finite_range _).isCompact_convexHull ℝ
  obtain ⟨a,c,hac,h₁⟩ := fibre_interval (ci h) (convex_convexHull ℝ _) x ⟨u,hu⟩
  obtain ⟨d,e,hde,h₂⟩ := fibre_interval (ci k) (convex_convexHull ℝ _) x ⟨v,hv⟩
  have sub : Prod.mk x ⁻¹' A ⊆ Icc (a+d) (c+e) := by
    intro y hy
    obtain ⟨w,z,hw,hz,eq⟩ := inc hy
    have hw' : w ∈ Icc a c := h₁ ▸ (show w ∈ Prod.mk x ⁻¹' liftHull b h from hw)
    have hz' : z ∈ Icc d e := h₂ ▸ (show z ∈ Prod.mk x ⁻¹' liftHull b k from hz)
    change y = w + z at eq
    rw [eq]
    exact ⟨add_le_add hw'.1 hz'.1,add_le_add hw'.2 hz'.2⟩
  apply (measure_mono sub).trans
  rw [h₁,h₂,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,
      show c+e-(a+d) = (c-a)+(e-d) by ring,
      ENNReal.ofReal_add (sub_nonneg.mpr hac) (sub_nonneg.mpr hde)]

variable [MeasurableSpace D] [BorelSpace D]

theorem join_bound (μ : Measure D) (b : I → D) (h k : I → ℝ)
    {A : Set (D × ℝ)} (inc : A ⊆ join b h k) (ma : MeasurableSet A) :
    (μ.prod volume) A ≤
      (μ.prod volume) (liftHull b h) + (μ.prod volume) (liftHull b k) := by
  have meas (f : I → ℝ) : MeasurableSet (liftHull b f) :=
    ((finite_range _).isCompact_convexHull ℝ).measurableSet
  rw [Measure.prod_apply ma, Measure.prod_apply (meas h),
      Measure.prod_apply (meas k), ← lintegral_add_left (measurable_measure_prodMk_left (meas h))]
  exact lintegral_mono (fun x => fibre_bound b h k inc x)

/-- The base measure can in particular be Lebesgue measure on the other
coordinates. The distribution of the base points may have repetitions. -/
theorem volume_subadd (μ : Measure D) (b : I → D) (h k : I → ℝ) :
    (μ.prod volume) (liftHull b (h+k)) ≤
      (μ.prod volume) (liftHull b h) + (μ.prod volume) (liftHull b k) := by
  exact join_bound μ b h k (sum_fibre b h k)
    ((finite_range _).isCompact_convexHull ℝ).measurableSet

#print axioms volume_subadd

/-- Strictness follows even from a single missing point when the full
hull has nonempty interior. -/
theorem volume_strict (μ : Measure D) [(μ.prod (volume : Measure ℝ)).IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts (μ.prod (volume : Measure ℝ))]
    (b : I → D) (h k : I → ℝ) (hi : (interior (liftHull b (h+k))).Nonempty)
    (p : D × ℝ) (hp : p ∈ join b h k) (out : p ∉ liftHull b (h+k)) :
    (μ.prod volume) (liftHull b (h+k)) <
      (μ.prod volume) (liftHull b h) + (μ.prod volume) (liftHull b k) := by
  let K := liftHull b (h+k)
  let J := join b h k
  let O := Kᶜ ∩ interior J
  have comp : IsCompact K := (finite_range _).isCompact_convexHull ℝ
  have op : IsOpen O := comp.isClosed.isOpen_compl.inter isOpen_interior
  have sub : K ⊆ J := sum_fibre b h k
  have non : (interior J).Nonempty := hi.mono (interior_mono sub)
  have cl : p ∈ closure (interior J) := by
    rw [(join_convex b h k).closure_interior_eq_closure_of_nonempty_interior non]
    exact subset_closure hp
  have ne : O.Nonempty :=
    mem_closure_iff.mp cl Kᶜ comp.isClosed.isOpen_compl out
  have disj : Disjoint K O := Set.disjoint_left.mpr fun _ hk ho => ho.1 hk
  have incl : K ∪ O ⊆ J := union_subset sub (fun _ ho => interior_subset ho.2)
  apply lt_of_lt_of_le _ (join_bound μ b h k incl (comp.measurableSet.union op.measurableSet))
  rw [measure_union disj op.measurableSet]
  exact ENNReal.lt_add_right comp.measure_lt_top.ne (op.measure_pos _ ne).ne'

#print axioms volume_strict
end Extremal
