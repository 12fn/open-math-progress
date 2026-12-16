import Barrier

open EuclideanGeometry Finset CircumradiusBarrier
open scoped Classical
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
namespace HyperbolaBarrier
noncomputable section

abbrev point (t : ℝ) : ℝ² := pt t t⁻¹

def center (a b c : ℝ) : ℝ² :=
  pt ((a+b+c+(a*b*c)⁻¹)/2) ((a*b*c+a⁻¹+b⁻¹+c⁻¹)/2)

def radiusSq (a b c : ℝ) : ℝ :=
  ((a*b*c)^2+((a*b*c)⁻¹)^2+a^2+b^2+c^2+(a⁻¹)^2+(b⁻¹)^2+(c⁻¹)^2)/4

lemma distance_sq_center (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    dist (point a) (center a b c)^2 = radiusSq a b c := by
  rw [dist_sq]
  dsimp [point,center,pt,radiusSq]
  field_simp
  ring

lemma center_swap (a b c : ℝ) : center a b c = center b a c := by
  ext i
  fin_cases i <;> simp [center,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm]

lemma center_rotate (a b c : ℝ) : center a b c = center b c a := by
  ext i
  fin_cases i <;> simp [center,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm]

lemma radiusSq_swap (a b c : ℝ) : radiusSq a b c = radiusSq b a c := by
  simp [radiusSq,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm]

lemma radiusSq_rotate (a b c : ℝ) : radiusSq a b c = radiusSq b c a := by
  simp [radiusSq,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm]

lemma radiusSq_neg (a b c : ℝ) : radiusSq a b (-c) = radiusSq a b c := by
  simp [radiusSq,mul_neg,inv_neg]

lemma radiusSq_nonneg (a b c : ℝ) : 0 ≤ radiusSq a b c := by
  unfold radiusSq
  positivity

lemma on_circle (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    OnCircleOfRadius {point a,point b,point c} (Real.sqrt (radiusSq a b c)) := by
  refine ⟨center a b c, ?_⟩
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (radiusSq_nonneg a b c)]
  rcases hp with rfl | rfl | rfl
  · exact distance_sq_center a b c ha hb hc
  · rw [center_swap,← radiusSq_swap]
    exact distance_sq_center b a c hb ha hc
  · calc
      dist (point c) (center a b c)^2 = dist (point c) (center c a b)^2 := by
        rw [center_rotate a b c,center_rotate b c a]
      _ = radiusSq c a b := distance_sq_center c a b hc ha hb
      _ = radiusSq a b c := radiusSq_rotate c a b

lemma opposite_triples (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ r, OnCircleOfRadius {point a,point b,point c} r ∧
      OnCircleOfRadius {point a,point b,point (-c)} r := by
  refine ⟨Real.sqrt (radiusSq a b c),on_circle a b c ha hb hc,?_⟩
  simpa only [radiusSq_neg] using on_circle a b (-c) ha hb (neg_ne_zero.mpr hc)

lemma det_formula (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    det (point a) (point b) (point c) * (a*b*c) = (b-a)*(c-a)*(c-b) := by
  dsimp [det,point,pt]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma circDet_formula (a b c d : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    circDet (point a) (point b) (point c) (point d) * (a*b*c*d)^2 =
      (a*b*c*d-1)*(b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c) := by
  dsimp [circDet,det,point,pt]
  field_simp
  ring

lemma point_injective : Function.Injective point := by
  intro a b h
  exact congrArg (fun p : ℝ² => p 0) h

lemma not_collinear (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({point a,point b,point c} : Set ℝ²) := by
  intro h
  have hdet := collinear_det_zero h
  change det (point a) (point b) (point c) = 0 at hdet
  have hh := det_formula a b c ha hb hc
  rw [hdet,zero_mul] at hh
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm)) hh.symm

lemma not_cospherical (a b c d : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hp : a*b*c*d ≠ 1) :
    ¬ Cospherical ({point a,point b,point c,point d} : Set ℝ²) := by
  intro h
  have hh := circDet_formula a b c d ha hb hc hd
  rw [cospherical_circDet_zero h,zero_mul] at hh
  have hne : (a*b*c*d-1)*(b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hab.symm)) (sub_ne_zero.mpr hac.symm))
      (sub_ne_zero.mpr had.symm)) (sub_ne_zero.mpr hbc.symm)) (sub_ne_zero.mpr hbd.symm))
      (sub_ne_zero.mpr hcd.symm)
  exact hne hh.symm

#print axioms opposite_triples
#print axioms not_collinear
#print axioms not_cospherical
end
end HyperbolaBarrier
