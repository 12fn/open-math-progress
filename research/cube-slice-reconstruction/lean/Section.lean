import Coverage
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Expressing the examples in the ambient cube and proving the dimensions. -/
noncomputable section
namespace Cube
variable {c : ℕ}

abbrev Ambient (c : ℕ) := E × (Fin c → ℝ)

def box (c : ℕ) : Set (Ambient c) :=
  {z | (∀ i, 0 ≤ z.1 i ∧ z.1 i ≤ 1) ∧ (∀ j, 0 ≤ z.2 j ∧ z.2 j ≤ 1)}

def Section4 (S : Set (Ambient c)) : Prop :=
  Module.finrank ℝ (Ambient c) = 4+c ∧
  (∃ H : AffineSubspace ℝ (Ambient c), S = box c ∩ (H : Set _) ∧
    affineSpan ℝ S = H ∧ Module.finrank ℝ H.direction = 4) ∧
  (∃ w : I → Ambient c, S = convexHull ℝ (Set.range w))

def Failure (c : ℕ) :=
  ∃ S T : Set (Ambient c), Section4 S ∧ Section4 T ∧
    SameGraph (Faces S) (Faces T) ∧ ¬ Nonempty (Faces S ≃o Faces T)

theorem fullSpan {L : U → E → ℝ} {v : I → E} {R : U → I → Prop}
    (C : Cover L v R) {p : E} (hp : ∀ u, 0 < L u p) :
    affineSpan ℝ (region L) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  have hpr : p ∈ region L := fun u => (hp u).le
  have hps := subset_affineSpan ℝ _ hpr
  by_cases he : p = y
  · exact he ▸ hps
  obtain ⟨t,ht,hq,_⟩ := C.extendRay hpr he (fun u h => ((hp u).ne' h).elim)
  have hy := (affineSpan ℝ (region L)).smul_vsub_vadd_mem (t⁻¹)
      hps (subset_affineSpan ℝ _ hq) hps
  rw [vsub_eq_sub, vadd_eq_add, show p - mix (-t) p y = t • (y-p) by unfold mix; module,
      inv_smul_smul₀ ht.ne', sub_add_cancel] at hy
  exact hy

abbrev Chart (c : ℕ) := E →ᵃ[ℝ] Ambient c
def cut (a : Chart c) : Set (Ambient c) := box c ∩ (AffineSubspace.map a ⊤ : Set _)

def Fits (a : Chart c) (L : U → E → ℝ) : Prop :=
  (∀ x, (a x).1 = x) ∧ ∀ x, a x ∈ box c ↔ x ∈ region L

namespace Fits
variable {a : Chart c} {L : U → E → ℝ} (h : Fits a L)
include h

theorem image : cut a = a '' region L := by
  ext z
  constructor
  · rintro ⟨hz,hm⟩
    obtain ⟨x,_,rfl⟩ := AffineSubspace.mem_map.mp hm
    exact ⟨x,(h.2 x).mp hz,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(h.2 x).mpr hx,AffineSubspace.mem_map.mpr ⟨x, by simp, rfl⟩⟩

theorem valid {v : I → E} {R : U → I → Prop} (C : Cover L v R)
    {p : E} (hp : ∀ u, 0 < L u p) : Section4 (cut a) := by
  refine ⟨?_, ⟨AffineSubspace.map a ⊤,rfl,?_,?_⟩, ⟨a ∘ v,?_⟩⟩
  · simp [Ambient, E, Module.finrank_prod]
  · rw [h.image, ← AffineSubspace.map_span, fullSpan C hp]
  · have ha : Function.Injective a := Function.LeftInverse.injective (g := Prod.fst) h.1
    rw [AffineSubspace.map_direction, AffineSubspace.direction_top, Submodule.map_top,
      LinearMap.finrank_range_of_inj (a.linear_injective_iff.mpr ha)]
    simp
  · rw [h.image, C.hull, a.image_convexHull, Set.range_comp]

theorem inCut (x : E) : a x ∈ cut a ↔ x ∈ region L :=
  ⟨fun hx => (h.2 x).mp hx.1, fun hx => h.image.symm ▸ Set.mem_image_of_mem a hx⟩

theorem pullFace (F : Faces (cut a)) :
    ∃ f, Exposes (region L) f (a ⁻¹' F.val) := by
  obtain ⟨g,hg⟩ := F.property
  refine ⟨g ∘ a, ?_, fun x hx => hg.2.1 _ ((h.inCut _).mpr hx), ?_⟩
  · intro t x y
    have hm : a (mix t x y) = mix t (a x) (a y) := by
      simpa only [AffineMap.lineMap_apply_module, mix] using a.apply_lineMap x y t
    simp only [Function.comp_apply, hm, hg.1 t (a x) (a y)]
  · intro x
    rw [Set.mem_preimage, hg.2.2, h.inCut]
    rfl

def pull (h : Fits a L) (F : Faces (cut a)) : Faces (region L) :=
  ⟨a ⁻¹' F.val, h.pullFace F⟩

theorem pullLE (F G : Faces (cut a)) : h.pull F ≤ h.pull G ↔ F ≤ G := by
  constructor
  · intro hfg z hz
    obtain ⟨g,hg⟩ := F.property
    have hs := ((hg.2.2 z).mp hz).1
    rw [h.image] at hs
    obtain ⟨x,_,rfl⟩ := hs
    exact @hfg x hz
  · exact fun hfg _ hx => hfg hx

theorem pullOnto : Function.Surjective h.pull := by
  intro T
  obtain ⟨f,hf⟩ := T.property
  let F := {z | z ∈ cut a ∧ f z.1 = 0}
  have e : Exposes (cut a) (fun z => f z.1) F := by
    refine ⟨fun t x y => hf.1 t x.1 y.1, ?_, fun _ => Iff.rfl⟩
    intro z hz
    rw [h.image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    change 0 ≤ f (a x).1
    rw [h.1]
    exact hf.2.1 x hx
  refine ⟨⟨F,_,e⟩, Subtype.ext ?_⟩
  ext x
  change (a x ∈ cut a ∧ f (a x).1 = 0) ↔ x ∈ T.val
  rw [h.inCut, h.1, hf.2.2]

def iso (h : Fits a L) : Faces (cut a) ≃o Faces (region L) :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff h.pull h.pullLE) h.pullOnto
end Fits

theorem failureOf {a b : Chart c} (ha : Fits a LP) (hb : Fits b LQ) : Failure c := by
  let p : E := ![1/4,1/4,1/2,1/2]
  have hP : ∀ u, 0 < LP u p := by
    norm_num [U, Fin.forall_fin_succ, LP, p, Matrix.cons_val_two, Matrix.cons_val_three]
  have hQ : ∀ u, 0 < LQ u p := by
    norm_num [U, Fin.forall_fin_succ, LQ, p, Matrix.cons_val_two, Matrix.cons_val_three]
  let P := ha.iso.trans certP.iso
  let Q := hb.iso.trans certQ.iso
  refine ⟨cut a, cut b, ha.valid certP hP, hb.valid certQ hQ,
    (sameOfOrder P).trans (common.trans (sameOfOrder Q.symm)), ?_⟩
  rintro ⟨e⟩
  exact distinct ⟨P.symm.trans (e.trans Q)⟩

end Cube
