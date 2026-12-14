import UniqueWitnessCore
open CircumradiusBarrier UniqueWitness
namespace UniqueWitness

def sideZ (i j : Fin 6) : ℤ :=
  ((pointsZ i).1-(pointsZ j).1)^2+((pointsZ i).2-(pointsZ j).2)^2

def rn (i j k : Fin 6) : ℤ := sideZ i j * sideZ j k * sideZ k i

def rd (i j k : Fin 6) : ℤ := 4 * detZ (pointsZ i) (pointsZ j) (pointsZ k)^2

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma integer_collision : ∀ i j k l m n : Fin 6,
    i < j → j < k → l < m → m < n →
    rn i j k * rd l m n = rn l m n * rd i j k →
      (i = l ∧ j = m ∧ k = n) ∨
      (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 0 ∧ m = 1 ∧ n = 3) ∨
      (i = 0 ∧ j = 1 ∧ k = 3 ∧ l = 0 ∧ m = 1 ∧ n = 2) := by
  decide

lemma rational_relation {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    rsq i j k * (rd i j k : ℚ) = (rn i j k : ℚ) := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals try omega
  all_goals norm_num [rsq,cx,cy,normq,detq,px,py,pointsZ,rd,rn,sideZ,detZ]

lemma equal_rsq {i j k l m n : Fin 6}
    (hij : i < j) (hjk : j < k) (hlm : l < m) (hmn : m < n)
    (heq : rsq i j k = rsq l m n) :
      (i = l ∧ j = m ∧ k = n) ∨
      (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 0 ∧ m = 1 ∧ n = 3) ∨
      (i = 0 ∧ j = 1 ∧ k = 3 ∧ l = 0 ∧ m = 1 ∧ n = 2) := by
  have h1 := rational_relation hij hjk
  have h2 := rational_relation hlm hmn
  have hh : (rn i j k : ℚ) * (rd l m n : ℚ) = (rn l m n : ℚ) * (rd i j k : ℚ) := by
    rw [← h1,← h2,heq]
    ring
  exact integer_collision i j k l m n hij hjk hlm hmn (by exact_mod_cast hh)

open scoped Classical in
lemma only_coincidence {i j k l m n : Fin 6}
    (hij : i < j) (hjk : j < k) (hlm : l < m) (hmn : m < n)
    {r : ℝ}
    (h1 : OnCircleOfRadius {points i,points j,points k} r)
    (h2 : OnCircleOfRadius {points l,points m,points n} r) :
      (i = l ∧ j = m ∧ k = n) ∨
      (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 0 ∧ m = 1 ∧ n = 3) ∨
      (i = 0 ∧ j = 1 ∧ k = 3 ∧ l = 0 ∧ m = 1 ∧ n = 2) := by
  apply equal_rsq hij hjk hlm hmn
  have H1 := radius_sq hij hjk h1
  have H2 := radius_sq hlm hmn h2
  exact_mod_cast H1.symm.trans H2

#print axioms integer_collision
#print axioms rational_relation
#print axioms equal_rsq
#print axioms only_coincidence
end UniqueWitness
