import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

noncomputable section
namespace Cel
open Set MeasureTheory
open scoped Pointwise Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cost (u : E →ₗ[ℝ] ℝ) : E × ℝ →ₗ[ℝ] ℝ :=
  u.comp (LinearMap.fst ℝ E ℝ) + LinearMap.snd ℝ E ℝ
lemma cost_eval (u : E →ₗ[ℝ] ℝ) (p : E × ℝ) : cost u p = u p.1 + p.2 := rfl

def low (u : E →ₗ[ℝ] ℝ) (A : Set (E × ℝ)) :=
  {p | p ∈ A ∧ ∀ q ∈ A, cost u p ≤ cost u q}

lemma low_add (u : E →ₗ[ℝ] ℝ) (A B : Set (E × ℝ)) :
    low u (A+B) = low u A + low u B := by
  ext p
  constructor
  · rintro ⟨⟨a,ha,b,hb,rfl⟩,m⟩
    refine ⟨a,⟨ha,fun c hc => ?_⟩,b,⟨hb,fun c hc => ?_⟩,rfl⟩
    · simpa only [map_add,add_le_add_iff_right] using m (c+b) ⟨c,hc,b,hb,rfl⟩
    · simpa only [map_add,add_le_add_iff_left] using m (a+c) ⟨a,ha,c,hc,rfl⟩
  · rintro ⟨a,⟨ha,ma⟩,b,⟨hb,mb⟩,rfl⟩
    refine ⟨⟨a,ha,b,hb,rfl⟩,?_⟩
    rintro _ ⟨c,hc,d,hd,rfl⟩
    rw [map_add,map_add]; exact add_le_add (ma c hc) (mb d hd)

lemma low_zero (u : E →ₗ[ℝ] ℝ) : low u 0 = 0 := by
  ext x; simp [low]; rintro rfl; simp

lemma low_hull (u : E →ₗ[ℝ] ℝ) (A : Set (E × ℝ)) :
    low u (convexHull ℝ A) = convexHull ℝ (low u A) := by
  apply Subset.antisymm
  · rintro p ⟨hp,mp⟩
    let C := convexHull ℝ (low u A)
    let T := {q | cost u p ≤ cost u q ∧ (cost u p = cost u q → q ∈ C)}
    have sub : A ⊆ T := by
      intro q hq
      refine ⟨mp q (subset_convexHull ℝ A hq),fun e => subset_convexHull ℝ _ ⟨hq,?_⟩⟩
      intro a ha
      rw [← e]; exact mp a (subset_convexHull ℝ A ha)
    have cv : Convex ℝ T := by
      rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩ x y hx hy s
      unfold T
      simp only [Set.mem_ofPred,map_add,map_smul,smul_eq_mul]
      have l := mul_le_mul_of_nonneg_left ha hx
      have m := mul_le_mul_of_nonneg_left hb hy
      have n := congrArg (fun t => t * cost u p) s
      refine ⟨by nlinarith,fun e => ?_⟩
      rcases hx.eq_or_lt with h|h
      · subst x; simp at s; subst y; simp at e ⊢; exact eb e
      rcases hy.eq_or_lt with j|j
      · subst y; simp at s; subst x; simp at e ⊢; exact ea e
      have ca : cost u p = cost u a := ha.eq_or_lt.resolve_right fun t => by
        nlinarith [mul_lt_mul_of_pos_left t h]
      have cb : cost u p = cost u b := hb.eq_or_lt.resolve_right fun t => by
        nlinarith [mul_lt_mul_of_pos_left t j]
      exact convex_convexHull ℝ _ (ea ca) (eb cb) hx hy s
    exact (convexHull_min sub cv hp).2 rfl
  · apply convexHull_min
    · rintro a ⟨ha,ma⟩
      refine ⟨subset_convexHull ℝ _ ha,fun b hb => ?_⟩
      exact convexHull_min (t := {p | cost u a ≤ cost u p}) (fun x hx => ma x hx)
        (convex_halfSpace_ge (cost u).isLinear _) hb
    · rintro a ⟨ha,ma⟩ b ⟨hb,mb⟩ x y hx hy s
      refine ⟨convex_convexHull ℝ _ ha hb hx hy s,fun c hc => ?_⟩
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left (ma c hc) hx,
        mul_le_mul_of_nonneg_left (mb c hc) hy,congrArg (fun z => z * cost u c) s]

lemma higher {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) {A : Set E} {x : E}
    (h : x ∈ interior A) : ∃ y ∈ A, f x < f y := by
  have op := f.isOpenMap_of_finiteDimensional (LinearMap.surjective_iff_ne_zero.mpr hf)
  have nh := (op _ isOpen_interior).mem_nhds (mem_image_of_mem f h)
  obtain ⟨_,⟨y,hy,rfl⟩,l⟩ :=
    (Filter.Eventually.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds nh)
      (self_mem_nhdsWithin (s:=Ioi (f x)) (a:=f x) : ∀ᶠ z in 𝓝[>] f x, z ∈ Ioi (f x))).exists
  exact ⟨y,interior_subset hy,l⟩

lemma support_below {A : Set (E × ℝ)} (cv : Convex ℝ A) (cp : IsCompact A)
    {x : E} (hx : x ∈ interior (Prod.fst '' A)) :
    ∃ u : E →ₗ[ℝ] ℝ, x ∈ Prod.fst '' low u A := by
  obtain ⟨p,hp,e⟩ := interior_subset hx
  have fib := cp.inter_right (isClosed_eq continuous_fst (continuous_const (y:=x)))
  obtain ⟨⟨y,t⟩,⟨hy,rfl'⟩,mt⟩ := fib.exists_isMinOn ⟨p,hp,e⟩ continuous_snd.continuousOn
  change y = x at rfl'
  subst y
  let B := A + (({0} : Set E) ×ˢ Ici (0:ℝ))
  have cb : Convex ℝ B := cv.add ((convex_singleton _).prod (convex_Ici _))
  have sub : A ⊆ B := fun q hq => ⟨q,hq,0,⟨rfl,show (0:ℝ) ≤ 0 from le_rfl⟩,add_zero q⟩
  have nb : (x,t) ∉ interior B := by
    intro m
    have op : {z : ℝ | (x,z) ∈ interior B} ∈ 𝓝 t :=
      (isOpen_interior.preimage (continuous_const.prodMk continuous_id)).mem_nhds m
    have hsub : ∀ᶠ z in 𝓝[<] t, (x,z) ∈ interior B :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds op
    obtain ⟨z,hz,l⟩ := (hsub.and (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[<] t, z ∈ Iio t)).exists
    obtain ⟨⟨a,b⟩,ha,⟨c,d⟩,⟨hc,hd⟩,e'⟩ := interior_subset hz
    change c = 0 at hc
    change 0 ≤ d at hd
    change z < t at l
    subst c
    simp only [Prod.mk_add_mk,add_zero,Prod.mk.injEq] at e'
    have hle : t ≤ b := mt (show (a,b) ∈ _ from ⟨ha,e'.1⟩)
    linarith [e'.2]
  obtain ⟨M,hM⟩ := cp.bddAbove_image continuous_snd.continuousOn
  have int : (x,M+1) ∈ interior B := by
    refine interior_maximal ?_ (isOpen_interior.prod (isOpen_Ioi (a:=M))) ⟨hx,by
      change M < M+1; linarith⟩
    rintro ⟨v,z⟩ ⟨hv,hz⟩
    obtain ⟨⟨a,b⟩,ha,hva⟩ := interior_subset hv
    change a = v at hva
    subst a
    have le : b ≤ M := hM (mem_image_of_mem _ ha)
    refine ⟨(v,b),ha,(0,z-b),⟨rfl,sub_nonneg.mpr (le.trans (le_of_lt hz))⟩,?_⟩
    ext <;> simp
  obtain ⟨f,ne,m⟩ := geometric_hahn_banach_of_nonempty_interior_point cb nb ⟨_,int⟩
  have strict : f (x,M+1) < f (x,t) := by
    obtain ⟨p',h',l⟩ := higher (f:=f.toLinearMap) (fun e => ne (by apply ContinuousLinearMap.ext; intro v; exact LinearMap.congr_fun e v)) int
    exact l.trans_le (m _ h')
  let g := f.toLinearMap.comp (LinearMap.inl ℝ E ℝ)
  let c := f (0,1)
  have fm (a : E) (b : ℝ) : f (a,b) = g a + b * c := by
    change f (a,b) = f (a,0) + b • f (0,1)
    rw [← map_smul,← map_add]
    simp
  have neg : c < 0 := by
    rw [fm,fm] at strict
    have le : t ≤ M := hM (mem_image_of_mem _ hy)
    nlinarith
  refine ⟨c⁻¹ • g,(x,t),⟨hy,?_⟩,rfl⟩
  rintro ⟨a,b⟩ hab
  have l := m _ (sub hab)
  rw [fm,fm] at l
  simp only [cost_eval,LinearMap.smul_apply,smul_eq_mul]
  apply le_of_mul_le_mul_left _ (neg_pos.mpr neg)
  simp only [neg_mul,mul_add,← mul_assoc, mul_inv_cancel₀ neg.ne,one_mul]
  nlinarith
end Cel
