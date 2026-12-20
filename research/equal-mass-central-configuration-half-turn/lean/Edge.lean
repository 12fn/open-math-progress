import Scalar

/-! Linearize a directed interaction between two bodies, including the opposite
member of the same pair. Self terms vanish in the totalized expressions. -/
namespace Half
noncomputable section

lemma scalarError {x y z s t c w L D : ℝ}
    (hw : 0 < w) (hl : w ≤ 2) (hc : 1 ≤ 2*c) (he : |c*w^2-1| ≤ eps)
    (hs : |s-c| ≤ 1/10^18) (ht : |t-c| ≤ 1/10^18)
    (hz : |z| ≤ 6) (hyz : |y-z| ≤ 2*ρ) (hd : 0 ≤ D)
    (hxy : |x-y| ≤ 2*D) (hst : |s-t| ≤ 56*D) (hL : |s-t-L| ≤ 16*ρ*D) :
    |x*rt s^3 - y*rt t^3 - ((x-y)*w^3 - 3/2*z*w^5*L)| ≤ 1/10^10*D := by
  obtain ⟨q,hq,hm⟩ := mean hc hs ht
  have e1 := (rtPowers hw hl hc he hs).1
  have e2 := (rtPowers hw hl hc he hq).2
  have w5 : |w^5| ≤ 32 := by
    rw [abs_pow, abs_of_pos hw]
    exact (pow_le_pow_left₀ hw.le hl 5).trans (by norm_num)
  have q5 : |rt q^5| ≤ 33 := by
    have := plusB e2 w5
    rw [sub_add_cancel] at this
    linarith
  have e3 := plusB (prodB (prodB hyz q5) hst)
    (plusB (prodB (prodB hz e2) hst) (prodB (prodB hz w5) hL))
  have e := minusB (prodB hxy e1) (prodB (show |(3:ℝ)/2| ≤ 3/2 by norm_num) e3)
  rw [show x*rt s^3 - y*rt t^3 - ((x-y)*w^3 - 3/2*z*w^5*L) =
    (x-y)*(rt s^3-w^3) - 3/2*((y-z)*rt q^5*(s-t) +
       (z*(rt q^5-w^5)*(s-t)+z*w^5*(s-t-L))) by linear_combination y * hm]
  apply e.trans
  unfold ρ
  linarith

lemma coordDist (x y : V) (i : I) : |x i - y i| ≤ dist x y := by
  simpa only [Real.dist_eq] using dist_le_pi_dist x y i

lemma sg_abs (b : Bool) : |(sg b : ℝ)| = 1 := by cases b <;> simp [sg]

lemma dBound {x : V} (h : ∀ i, |x i| ≤ 3) (a j u) :
    |d x a j u| ≤ 6 := by
  unfold d
  apply (abs_sub ..).trans
  rw [abs_mul, sg_abs, one_mul]
  linarith [h (a,u), h (j.1,u)]

lemma dDiff (x y : V) (a j u) :
    |d x a j u - d y a j u| ≤ 2*dist x y := by
  rw [show d x a j u - d y a j u =
    (x (a,u) - y (a,u)) - sg j.2 * (x (j.1,u) - y (j.1,u)) by unfold d; ring]
  apply (abs_sub ..).trans
  rw [abs_mul, sg_abs, one_mul, two_mul]
  exact add_le_add (coordDist ..) (coordDist ..)

variable {p x y : V} {w : P → V} {b : Mat ℝ}

lemma nearD (hx : dist x p ≤ ρ) (a j u) :
    |d x a j u - d p a j u| ≤ 2*ρ := (dDiff ..).trans (by gcongr)

lemma boundD (g : Good p w b) (hx : dist x p ≤ ρ) (a j u) :
    |d x a j u| ≤ 7 := by
  have h := plusB (nearD hx a j u) (dBound g.coord a j u)
  rw [sub_add_cancel] at h
  exact h.trans (by norm_num [ρ])

lemma nearSq (g : Good p w b) (hx : dist x p ≤ ρ) (a j) :
    |sq x a j - sq p a j| ≤ 1/10^18 := by
  have aux (u) := powerB (boundD g hx a j u)
    ((dBound g.coord a j u).trans (show (6:ℝ) ≤ 7 by norm_num)) (nearD hx a j u) 2
  unfold sq
  rw [add_sub_add_comm]
  exact (plusB (aux false) (aux true)).trans (by norm_num [ρ])

lemma diffSq (g : Good p w b) (hx : dist x p ≤ ρ) (hy : dist y p ≤ ρ) (a j) :
    |sq x a j - sq y a j| ≤ 56*dist x y := by
  have aux (u) := powerB (boundD g hx a j u) (boundD g hy a j u) (dDiff x y a j u) 2
  unfold sq
  rw [add_sub_add_comm]
  apply (plusB (aux false) (aux true)).trans
  norm_num
  linarith

def linSq (p x y : V) (a : P) (j : I) : ℝ :=
  2*d p a j false * (d x a j false - d y a j false) +
  2*d p a j true * (d x a j true - d y a j true)

lemma remSq (hx : dist x p ≤ ρ) (hy : dist y p ≤ ρ) (a j) :
    |sq x a j - sq y a j - linSq p x y a j| ≤ 16*ρ*dist x y := by
  have aux (u) := prodB (plusB (nearD hx a j u) (nearD hy a j u)) (dDiff x y a j u)
  have h := plusB (aux false) (aux true)
  unfold sq linSq
  convert h using 2 <;> ring

def force (x : V) (i j : I) := d x i.1 j i.2 * rt (sq x i.1 j)^3

def linearPart (p : V) (w : P → V) (x y : V) (i j : I) :=
  (d x i.1 j i.2 - d y i.1 j i.2)*w i.1 j ^ 3 -
    3/2*d p i.1 j i.2*w i.1 j ^ 5*linSq p x y i.1 j

lemma dself (x : V) (a u) : d x a (a,false) u = 0 := by simp [d,sg]

lemma edge (g : Good p w b) (hx : dist x p ≤ ρ) (hy : dist y p ≤ ρ) (i j : I) :
    |force x i j - force y i j - linearPart p w x y i j| ≤ 1/10^10 * dist x y := by
  have h := g.pair i.1 j
  split at h
  · subst j
    simp only [force, linearPart, dself, zero_mul, mul_zero, sub_self, abs_zero]
    positivity
  · obtain ⟨u,v,r,e⟩ := h
    exact scalarError u v r e (nearSq g hx ..) (nearSq g hy ..)
      (dBound g.coord ..) (nearD hy ..) dist_nonneg (dDiff ..)
      (diffSq g hx hy ..) (remSq hx hy ..)

lemma atCenter (g : Good p w b) (i j : I) :
    |force p i j - d p i.1 j i.2 * w i.1 j ^ 3| ≤ 144 * eps := by
  have h := g.pair i.1 j
  split at h
  · subst j
    simp only [force,dself,zero_mul,sub_self,abs_zero,eps]
    positivity
  · obtain ⟨u,v,r,e⟩ := h
    obtain ⟨a,l⟩ := rtBounds (by linarith : 1 ≤ 4*sq p i.1 j) u e
    have h3 := powerB a (show |w i.1 j| ≤ 2 by rwa [abs_of_pos u]) l 3
    unfold force
    rw [← mul_sub]
    exact (prodB (dBound g.coord ..) h3).trans (by norm_num [eps])

end
end Half
