import Hyperbola

open EuclideanGeometry Finset HyperbolaBarrier
open CircumradiusBarrier (OnCircleOfRadius)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
namespace PositiveFive

abbrev t (i : Fin 5) : ℤ := i.val+2

def num (i j k : Fin 5) : ℤ :=
  ((t i*t j)^2+1)*((t j*t k)^2+1)*((t k*t i)^2+1)
def den (i j k : Fin 5) : ℤ := 4*(t i*t j*t k)^2

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma integer_separation : ∀ i j k l m n : Fin 5,
    i<j → j<k → l<m → m<n → num i j k * den l m n = num l m n * den i j k →
      i=l ∧ j=m ∧ k=n := by decide

open scoped Classical

lemma radius_unique_three {a b c : ℝ²} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {r s : ℝ} (hr : OnCircleOfRadius {a,b,c} r) (hs : OnCircleOfRadius {a,b,c} s) : r = s := by
  obtain ⟨o,ho⟩ := hr
  obtain ⟨p,hp⟩ := hs
  by_cases heq : o=p
  · exact (ho a (by simp)).symm.trans (heq ▸ hp a (by simp))
  · have hh := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (by simp : Module.finrank ℝ ℝ² = 2) heq hab
      (ho a (by simp)) (ho b (by simp)) (ho c (by simp))
      (hp a (by simp)) (hp b (by simp)) (hp c (by simp))
    rcases hh with h | h
    · exact (hac h.symm).elim
    · exact (hbc h.symm).elim

lemma radius_formula {a b c r : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : OnCircleOfRadius {point a,point b,point c} r) :
    r^2*(4*(a*b*c)^2) = ((a*b)^2+1)*((b*c)^2+1)*((c*a)^2+1) := by
  have hr := radius_unique_three (fun he => hab (point_injective he))
    (fun he => hac (point_injective he)) (fun he => hbc (point_injective he))
    h (on_circle a b c ha hb hc)
  rw [hr,Real.sq_sqrt (radiusSq_nonneg a b c)]
  dsimp [radiusSq]
  field_simp
  ring

lemma t_ne_zero (i : Fin 5) : (t i : ℝ) ≠ 0 := by
  dsimp [t]
  positivity

lemma t_inj : Function.Injective (fun i : Fin 5 => (t i : ℝ)) := by
  intro i j h
  apply Fin.ext
  change (t i : ℝ) = (t j : ℝ) at h
  have hz : t i = t j := by exact_mod_cast h
  dsimp [t] at hz
  omega

lemma radius_relation {i j k : Fin 5} (hij : i<j) (hjk : j<k) {r : ℝ}
    (hr : OnCircleOfRadius {point (t i),point (t j),point (t k)} r) :
    r^2*(den i j k : ℝ) = (num i j k : ℝ) := by
  have h := radius_formula (t_ne_zero i) (t_ne_zero j) (t_ne_zero k)
    (fun he => hij.ne (t_inj he)) (fun he => (lt_trans hij hjk).ne (t_inj he))
    (fun he => hjk.ne (t_inj he)) hr
  dsimp [num,den]
  push_cast
  simpa [t] using h

lemma positive_five_separation {i j k l m n : Fin 5}
    (hij : i<j) (hjk : j<k) (hlm : l<m) (hmn : m<n)
    {r : ℝ}
    (h1 : OnCircleOfRadius {point (t i),point (t j),point (t k)} r)
    (h2 : OnCircleOfRadius {point (t l),point (t m),point (t n)} r) :
    i=l ∧ j=m ∧ k=n := by
  have hA := radius_relation hij hjk h1
  have hB := radius_relation hlm hmn h2
  have hCross : (num i j k : ℝ)*(den l m n : ℝ) = (num l m n : ℝ)*(den i j k : ℝ) := by
    rw [←hA,←hB]
    ring
  exact integer_separation i j k l m n hij hjk hlm hmn (by exact_mod_cast hCross)

#print axioms positive_five_separation
end PositiveFive
