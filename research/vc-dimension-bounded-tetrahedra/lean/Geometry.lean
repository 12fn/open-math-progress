import Defs

open Filter Set Topology
noncomputable section
namespace Tetra
abbrev J := Fin 4
abbrev W := J → ℝ

lemma unique {a b c : E} (h : det a b c ≠ 0) {x y : E}
    (ha : dot a x = dot a y) (hb : dot b x = dot b y) (hc : dot c x = dot c y) :
    x = y := by
  let f : E →ₗ[ℝ] E :=
    { toFun := fun z => (dot a z, dot b z, dot c z)
      map_add' := by
        intro u v
        simp only [dot_add]
        rfl
      map_smul' := by
        intro r u
        simp only [dot_smul]
        rfl }
  have hs : Function.Surjective f := by
    rintro ⟨r,s,t⟩
    obtain ⟨z,h₁,h₂,h₃⟩ := solve h r s t
    exact ⟨z, Prod.ext h₁ (Prod.ext h₂ h₃)⟩
  exact (LinearMap.injective_iff_surjective.mpr hs) (Prod.ext ha (Prod.ext hb hc))

def slackMap (n : J → E) (b w : W) : E →ᵃ[ℝ] W where
  toFun x j := w j * (b j - dot (n j) x)
  linear :=
    { toFun := fun x j => -(w j * dot (n j) x)
      map_add' := by intro x y; funext j; simp only [Pi.add_apply, dot_add]; ring
      map_smul' := by
        intro r x
        funext j
        change -(w j * dot (n j) (r • x)) = r * -(w j * dot (n j) x)
        rw [dot_smul]
        ring }
  map_vadd' := by
    intro x y
    funext j
    change w j * (b j - dot (n j) (y + x)) =
      -(w j * dot (n j) y) + w j * (b j - dot (n j) x)
    rw [dot_add]
    ring

-- The four cofactors are ordered so the certificate can request positive signs.
def weights {K : Type} [CommRing K] (n : J → Triple K) : J → K :=
  ![-det (n 3) (n 1) (n 2), -det (n 0) (n 3) (n 2),
    -det (n 0) (n 1) (n 3), det (n 0) (n 1) (n 2)]

lemma cofactor_sum (n : J → E) (x : E) :
    ∑ j, weights n j * dot (n j) x = 0 := by
  rw [Fin.sum_univ_four]
  change -det (n 3) (n 1) (n 2) * dot (n 0) x +
    -det (n 0) (n 3) (n 2) * dot (n 1) x + -det (n 0) (n 1) (n 3) * dot (n 2) x +
    det (n 0) (n 1) (n 2) * dot (n 3) x = 0
  unfold det dot cross
  ring

lemma simplex_preimage (f : E →ᵃ[ℝ] W) (hi : Function.Injective f)
    (hs : ∀ y : W, ∑ j, y j = 1 → ∃ x, f x = y) :
    ∃ v : J → E, AffineIndependent ℝ v ∧
      convexHull ℝ (range v) = f ⁻¹' (stdSimplex ℝ J) := by
  have h : ∀ i : J, ∃ x, f x = Pi.single i 1 := by
    intro i
    apply hs
    simp [Pi.single_apply]
  choose v hv using h
  have c : f ∘ v = fun i => Pi.single i 1 := funext hv
  refine ⟨v, AffineIndependent.of_comp f ?_, ?_⟩
  · rw [c]
    apply LinearIndependent.affineIndependent
    rw [show (fun i : J => (Pi.single i (1 : ℝ) : W)) = ⇑(Pi.basisFun ℝ J) from
      funext fun i => (Pi.basisFun_apply ℝ J i).symm]
    exact (Pi.basisFun ℝ J).linearIndependent
  · conv => lhs; rw [← Set.preimage_image_eq (convexHull ℝ (range v)) hi, f.image_convexHull, ← Set.range_comp, c,
      convexHull_rangle_single_eq_stdSimplex]

lemma geometry (n : J → E) (b : W) (hb : ∀ j, 0 < b j) (hp : ∀ j, 0 < weights n j) :
    ∃ v : J → E, AffineIndependent ℝ v ∧
      convexHull ℝ (range v) = {x | ∀ j, dot (n j) x ≤ b j} := by
  let S := ∑ j, weights n j * b j
  have sp : 0 < S := Finset.sum_pos (fun j _ => mul_pos (hp j) (hb j)) Finset.univ_nonempty
  let w : W := fun j => weights n j / S
  have wp (j) : 0 < w j := div_pos (hp j) sp
  have hdet : det (n 0) (n 1) (n 2) ≠ 0 := (hp 3).ne'
  let f := slackMap n b w
  have formula (x : E) (j : J) : f x j = w j * (b j - dot (n j) x) := rfl
  have total (x : E) : ∑ j, f x j = 1 := by
    simp only [formula, w, div_eq_mul_inv, mul_right_comm _ S⁻¹, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib,
      cofactor_sum, sub_zero]
    exact mul_inv_cancel₀ sp.ne'
  have hi : Function.Injective f := by
    intro x y he
    have h (j : J) : dot (n j) x = dot (n j) y := by
      have ha := congrFun he j
      rw [formula,formula] at ha
      linarith only [mul_left_cancel₀ (wp j).ne' ha]
    exact unique hdet (h 0) (h 1) (h 2)
  have hs (y : W) (hy : ∑ j, y j = 1) : ∃ x, f x = y := by
    let r (j) := b j - y j / w j
    obtain ⟨x,h₀,h₁,h₂⟩ := solve hdet (r 0) (r 1) (r 2)
    have eq (j) (h : dot (n j) x = r j) : f x j = y j := by
      rw [formula, h]
      simp only [r, sub_sub_cancel]
      exact mul_div_cancel₀ _ (wp j).ne'
    have h₃ := total x
    rw [Fin.sum_univ_four, eq 0 h₀, eq 1 h₁, eq 2 h₂] at h₃
    rw [Fin.sum_univ_four] at hy
    refine ⟨x, ?_⟩
    funext j
    fin_cases j
    · exact eq 0 h₀
    · exact eq 1 h₁
    · exact eq 2 h₂
    · change f x 3 = y 3
      linarith only [h₃,hy]
  obtain ⟨v,hv,hull⟩ := simplex_preimage f hi hs
  refine ⟨v,hv,hull.trans ?_⟩
  ext x
  change ((∀ j, 0 ≤ f x j) ∧ ∑ j, f x j = 1) ↔ _
  rw [total, eq_self, and_true]
  simp only [formula, Set.mem_ofPred_eq]
  exact forall_congr' fun j => (mul_nonneg_iff_of_pos_left (wp j)).trans sub_nonneg

end Tetra
