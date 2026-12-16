import CircChoice4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

structure Node (p : ℕ) where
  i : Fin 3
  r : ZMod p
  u : ZMod p
  hi : allowed p i
  eqn : r^2+u^2= -1

def liftQ (a : Node p) : ℍ[ℤ] := chart a.i a.r.valMinAbs a.u.valMinAbs
def mult (a : Node p) : ℤ := normSq (liftQ a)/(p:ℤ)
def imageQ (a : Node p) := (reduce p (mult a) (liftQ a)).2

lemma chart_mod (p : ℕ) (i : Fin 3) (r u : ZMod p) :
    modQ p (chart i r.valMinAbs u.valMinAbs)=chart i r u := by
  fin_cases i <;> apply Quaternion.ext <;> simp [chart,modQ]

lemma lift_mod (a : Node p) : modQ p (liftQ a)=chart a.i a.r a.u :=
  chart_mod _ _ _ _

lemma lift_norm (a : Node p) : normSq (liftQ a)=(p:ℤ)*mult a := by
  have h : ((normSq (liftQ a):ℤ):ZMod p)=0 := by
    rw [← mod_norm,lift_mod,chart_norm,add_assoc,a.eqn,add_neg_cancel]
  exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)).symm

lemma val_lim [NeZero p] (r : ZMod p) : 4*r.valMinAbs^2≤(p:ℤ)^2 := by
  have h := ZMod.natAbs_valMinAbs_le r
  have hl : -(p:ℤ)≤2*r.valMinAbs := by omega
  have hu : 2*r.valMinAbs≤(p:ℤ) := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

lemma mult_lim (hp : p.Prime) (a : Node p) : 0< mult a ∧ mult a<p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := lift_norm a
  rw [liftQ,chart_norm] at h
  have h₂ : 2≤(p:ℤ) := by exact_mod_cast hp.two_le
  have h₀ : 0<(p:ℤ) := by omega
  constructor
  · apply pos_of_mul_pos_right _ h₀.le
    rw [← h]; positivity
  apply lt_of_mul_lt_mul_left _ h₀.le
  nlinarith [val_lim a.r,val_lim a.u]

lemma image_norm (hp : p.Prime) (a : Node p) : normSq (imageQ a)=p :=
  start (mult_lim hp a).1 (lift_norm a) (by rw [hp.minFac_eq]; exact (mult_lim hp a).2)


end FourSquareRefinement.Circle
