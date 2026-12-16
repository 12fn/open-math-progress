import Barrier

open EuclideanGeometry Finset CircumradiusBarrier
open scoped Classical
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
namespace UniqueWitness

def px (i : Fin 6) : ℚ := (pointsZ i).1

def py (i : Fin 6) : ℚ := (pointsZ i).2

def normq (i : Fin 6) : ℚ := px i ^ 2 + py i ^ 2

def detq (i j k : Fin 6) : ℚ :=
  (px j-px i)*(py k-py i)-(py j-py i)*(px k-px i)

def cx (i j k : Fin 6) : ℚ :=
  ((normq j-normq i)*(py k-py i)-(normq k-normq i)*(py j-py i))/(2*detq i j k)

def cy (i j k : Fin 6) : ℚ :=
  ((px j-px i)*(normq k-normq i)-(px k-px i)*(normq j-normq i))/(2*detq i j k)

def rsq (i j k : Fin 6) : ℚ := (px i-cx i j k)^2+(py i-cy i j k)^2

set_option maxHeartbeats 2000000 in
lemma center_eq {i j k : Fin 6} (hij : i < j) (hjk : j < k)
    {o : ℝ²} {r : ℝ}
    (hi : dist (points i) o = r) (hj : dist (points j) o = r)
    (hk : dist (points k) o = r) :
    o 0 = (cx i j k : ℝ) ∧ o 1 = (cy i j k : ℝ) := by
  have ha := congrArg (fun x : ℝ => x^2) hi
  have hb := congrArg (fun x : ℝ => x^2) hj
  have hc := congrArg (fun x : ℝ => x^2) hk
  rw [dist_sq] at ha hb hc
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals try omega
  all_goals norm_num [points] at ha hb hc
  all_goals norm_num [cx,cy,normq,detq,px,py,pointsZ]
  all_goals constructor <;> nlinarith

lemma radius_sq {i j k : Fin 6} (hij : i < j) (hjk : j < k)
    {r : ℝ} (h : OnCircleOfRadius {points i,points j,points k} r) :
    r^2 = (rsq i j k : ℝ) := by
  obtain ⟨o,ho⟩ := h
  have hi := ho (points i) (by simp)
  have hj := ho (points j) (by simp)
  have hk := ho (points k) (by simp)
  have hh := congrArg (fun x : ℝ => x^2) hi
  obtain ⟨h0,h1⟩ := center_eq hij hjk hi hj hk
  rw [dist_sq,h0,h1,points_cast i] at hh
  dsimp [rsq,px,py] at hh ⊢
  push_cast
  exact hh.symm

#print axioms center_eq
#print axioms radius_sq
end UniqueWitness
