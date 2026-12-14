import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Circumcenter

open EuclideanGeometry Finset
open scoped Classical
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace CircumradiusBarrier

def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

abbrev pt (x y : ℝ) : ℝ² := !₂[x,y]

lemma dist_sq (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

abbrev a : ℝ² := pt 0 0
abbrev b : ℝ² := pt 0 7
abbrev c : ℝ² := pt 2 6
abbrev d : ℝ² := pt 4 3

lemma radius_abc : OnCircleOfRadius {a,b,c} (Real.sqrt (25 / 2)) := by
  refine ⟨pt (-1/2) (7/2), ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;>
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp <;>
    rw [dist_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 25 / 2)] <;> norm_num

lemma radius_abd : OnCircleOfRadius {a,b,d} (Real.sqrt (25 / 2)) := by
  refine ⟨pt (1/2) (7/2), ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;>
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp <;>
    rw [dist_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 25 / 2)] <;> norm_num

lemma not_equidistant : dist a c ≠ dist a d := by
  intro h
  have hh := congrArg (fun r : ℝ => r ^ 2) h
  norm_num [dist_sq] at hh

lemma collinear_det_zero {u v w : ℝ²} (h : Collinear ℝ ({u,v,w} : Set ℝ²)) :
    (v 0-u 0)*(w 1-u 1) - (v 1-u 1)*(w 0-u 0) = 0 := by
  obtain ⟨o, e, ho⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨s, hs⟩ := ho u (by simp)
  obtain ⟨t, ht⟩ := ho v (by simp)
  obtain ⟨z, hz⟩ := ho w (by simp)
  rw [hs,ht,hz]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma four_not_cospherical : ¬ Cospherical ({a,b,c,d} : Set ℝ²) := by
  rintro ⟨o,r,hr⟩
  have ha := congrArg (fun z : ℝ => z^2) (hr a (by simp))
  have hb := congrArg (fun z : ℝ => z^2) (hr b (by simp))
  have hc := congrArg (fun z : ℝ => z^2) (hr c (by simp))
  have hd := congrArg (fun z : ℝ => z^2) (hr d (by simp))
  simp only [dist_sq] at ha hb hc hd
  norm_num at ha hb hc hd
  nlinarith

lemma four_nontrilinear :
    ∀ u ∈ ({a,b,c,d} : Finset ℝ²), ∀ v ∈ ({a,b,c,d} : Finset ℝ²),
      ∀ w ∈ ({a,b,c,d} : Finset ℝ²),
      u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({u,v,w} : Set ℝ²) := by
  intro u hu v hv w hw huv hvw huw hcol
  have hdet := collinear_det_zero hcol
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  all_goals rcases hv with rfl | rfl | rfl | rfl
  all_goals rcases hw with rfl | rfl | rfl | rfl
  all_goals first | exact huv rfl | exact hvw rfl | exact huw rfl | norm_num at hdet

abbrev points : Fin 6 → ℝ² := ![a,b,c,d,pt 10 1,pt 11 5]

def det (u v w : ℝ²) : ℝ :=
  (v 0-u 0)*(w 1-u 1) - (v 1-u 1)*(w 0-u 0)

def circDet (u v w z : ℝ²) : ℝ :=
  (v 0 ^ 2 + v 1 ^ 2 - (u 0 ^ 2 + u 1 ^ 2)) * det u w z -
  (w 0 ^ 2 + w 1 ^ 2 - (u 0 ^ 2 + u 1 ^ 2)) * det u v z +
  (z 0 ^ 2 + z 1 ^ 2 - (u 0 ^ 2 + u 1 ^ 2)) * det u v w

lemma cospherical_circDet_zero {u v w z : ℝ²}
    (h : Cospherical ({u,v,w,z} : Set ℝ²)) : circDet u v w z = 0 := by
  obtain ⟨o,r,hr⟩ := h
  have hu := congrArg (fun x : ℝ => x^2) (hr u (by simp))
  have hv := congrArg (fun x : ℝ => x^2) (hr v (by simp))
  have hw := congrArg (fun x : ℝ => x^2) (hr w (by simp))
  have hz := congrArg (fun x : ℝ => x^2) (hr z (by simp))
  rw [dist_sq] at hu hv hw hz
  have H (p : ℝ²) (hp : (p 0-o 0)^2+(p 1-o 1)^2=r^2) :
      p 0^2+p 1^2-(u 0^2+u 1^2) = 2*o 0*(p 0-u 0)+2*o 1*(p 1-u 1) := by
    nlinarith [hu]
  unfold circDet
  rw [H v hv, H w hw, H z hz]
  unfold det
  ring

lemma points_injective : Function.Injective points := by
  intro i j hij
  have h0 := congrArg (fun p : ℝ² => p 0) hij
  have h1 := congrArg (fun p : ℝ² => p 1) hij
  fin_cases i <;> fin_cases j
  all_goals solve | rfl | norm_num [points] at h0 | norm_num [points] at h1

lemma points_det {i j k : Fin 6} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    det (points i) (points j) (points k) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact (hij rfl).elim | exact (hjk rfl).elim | exact (hik rfl).elim |
      norm_num [det, points]

abbrev pointsZ : Fin 6 → ℤ × ℤ := ![(0,0),(0,7),(2,6),(4,3),(10,1),(11,5)]

def detZ (u v w : ℤ × ℤ) : ℤ :=
  (v.1-u.1)*(w.2-u.2) - (v.2-u.2)*(w.1-u.1)

def circDetZ (u v w z : ℤ × ℤ) : ℤ :=
  (v.1 ^ 2 + v.2 ^ 2 - (u.1 ^ 2 + u.2 ^ 2)) * detZ u w z -
  (w.1 ^ 2 + w.2 ^ 2 - (u.1 ^ 2 + u.2 ^ 2)) * detZ u v z +
  (z.1 ^ 2 + z.2 ^ 2 - (u.1 ^ 2 + u.2 ^ 2)) * detZ u v w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma points_circDetZ : ∀ i j k l : Fin 6,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    circDetZ (pointsZ i) (pointsZ j) (pointsZ k) (pointsZ l) ≠ 0 := by
  decide

lemma points_cast (i : Fin 6) :
    points i = pt (pointsZ i).1 (pointsZ i).2 := by
  fin_cases i <;> ext t <;> fin_cases t <;> norm_num [points, pointsZ]

lemma points_circDet {i j k l : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    circDet (points i) (points j) (points k) (points l) ≠ 0 := by
  have h := points_circDetZ i j k l hij hik hil hjk hjl hkl
  rw [points_cast i, points_cast j, points_cast k, points_cast l]
  dsimp [circDet, det, circDetZ, detZ] at h ⊢
  exact_mod_cast h

noncomputable def X : Finset ℝ² := Finset.univ.image points

lemma X_card : X.card = 6 := by
  rw [X, Finset.card_image_of_injective _ points_injective]
  decide

lemma X_nontrilinear :
    ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X,
      u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({u,v,w} : Set ℝ²) := by
  intro u hu v hv w hw huv hvw huw hcol
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
  have hij : i ≠ j := fun h => huv (congrArg points h)
  have hjk : j ≠ k := fun h => hvw (congrArg points h)
  have hik : i ≠ k := fun h => huw (congrArg points h)
  exact points_det hij hjk hik (collinear_det_zero hcol)

lemma X_no_four_concyclic :
    ∀ T ⊆ (X : Set ℝ²), T.ncard = 4 → ¬ Cospherical T := by
  intro T hT h4 hcos
  have hf : T.Finite := X.finite_toSet.subset hT
  have hc : hf.toFinset.card = 4 := by
    rw [← Set.ncard_coe_finset, hf.coe_toFinset]
    exact h4
  obtain ⟨u,v,w,z,huv,huw,huz,hvw,hvz,hwz,heq⟩ := Finset.card_eq_four.mp hc
  have hmem (p : ℝ²) (hp : p ∈ ({u,v,w,z} : Finset ℝ²)) : p ∈ X := by
    apply hT
    rw [← heq] at hp
    exact hf.mem_toFinset.mp hp
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hmem u (by simp))
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hmem v (by simp))
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hmem w (by simp))
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (hmem z (by simp))
  have hcos' : Cospherical ({points i,points j,points k,points l} : Set ℝ²) := by
    convert hcos using 1
    rw [hi,hj,hk,hl]
    have hh : (hf.toFinset : Set ℝ²) = T := hf.coe_toFinset
    rw [heq] at hh
    simpa using hh
  apply points_circDet (i := i) (j := j) (k := k) (l := l) _ _ _ _ _ _
    (cospherical_circDet_zero hcos')
  all_goals intro h
  · exact huv (hi.symm.trans ((congrArg points h).trans hj))
  · exact huw (hi.symm.trans ((congrArg points h).trans hk))
  · exact huz (hi.symm.trans ((congrArg points h).trans hl))
  · exact hvw (hj.symm.trans ((congrArg points h).trans hk))
  · exact hvz (hj.symm.trans ((congrArg points h).trans hl))
  · exact hwz (hk.symm.trans ((congrArg points h).trans hl))

lemma thirty_three_completions {α : Type*} [DecidableEq α] {D S : Finset α}
    (hS : S.card = 37) (hD : D.card = 4) (hDS : D ⊆ S) :
    ((S.powersetCard 5).filter (D ⊆ ·)).card = 33 := by
  rw [Finset.card_filter_powersetCard_subset D S 5 hDS (by omega),hS,hD]
  decide

noncomputable def D : Finset ℝ² := {a,b,c,d}
noncomputable def completions : Finset (Finset ℝ²) :=
  (X.powersetCard 5).filter (D ⊆ ·)

lemma D_card : D.card = 4 := by norm_num [D, pt, Finset.card_insert_of_notMem]

lemma D_subset_X : D ⊆ X := by
  intro p hp
  simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩
  · exact Finset.mem_image.mpr ⟨1, by simp, rfl⟩
  · exact Finset.mem_image.mpr ⟨2, by simp, rfl⟩
  · exact Finset.mem_image.mpr ⟨3, by simp, rfl⟩

lemma completions_card : completions.card = 2 := by
  rw [completions, Finset.card_filter_powersetCard_subset D X 5 D_subset_X (by rw [D_card]; omega),
    X_card,D_card]
  decide

lemma completion_witness (G : Finset ℝ²) (hG : G ∈ completions) :
    {a,b,c} ⊆ G ∧ {a,b,d} ⊆ G ∧
      OnCircleOfRadius {a,b,c} (Real.sqrt (25/2)) ∧
      OnCircleOfRadius {a,b,d} (Real.sqrt (25/2)) := by
  have hsub : D ⊆ G := (Finset.mem_filter.mp hG).2
  refine ⟨?_,?_,radius_abc,radius_abd⟩
  · exact Finset.Subset.trans (by simp [D,Finset.insert_subset_iff]) hsub
  · exact Finset.Subset.trans (by simp [D,Finset.insert_subset_iff]) hsub

lemma partner_map_not_injective :
    ¬ Set.InjOn (fun _ : Finset ℝ² => ({b,d} : Finset ℝ²)) (completions : Set (Finset ℝ²)) := by
  intro hinj
  have heq := Finset.card_image_of_injOn hinj
  have hnonempty : completions.Nonempty := Finset.card_pos.mp (by rw [completions_card]; omega)
  rw [Finset.image_const, Finset.card_singleton, completions_card] at heq
  omega
  exact hnonempty

#print axioms completions_card
#print axioms completion_witness
#print axioms partner_map_not_injective
#print axioms X_card
#print axioms X_nontrilinear
#print axioms X_no_four_concyclic
#print axioms thirty_three_completions
#print axioms points_injective
#print axioms points_det
#print axioms points_circDet
#print axioms cospherical_circDet_zero
#print axioms radius_abc
#print axioms radius_abd
#print axioms not_equidistant
#print axioms four_not_cospherical
#print axioms four_nontrilinear
end CircumradiusBarrier
