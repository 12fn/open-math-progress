import MomentMean5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

abbrev Pair := ℤ × ℤ

def zn (z : Pair) := z.1^2+z.2^2

def prod (z w : Pair) : Pair := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)

def pt (i : F) (z : Pair) := (z.1:F)+z.2*i

lemma zn_prod (z w : Pair) : zn (prod z w)=zn z*zn w := by
  simp only [zn,prod]
  ring

lemma pt_prod (hi : i^2= -1) (z w : Pair) :
    pt i (prod z w)=pt i z*pt i w := by
  unfold pt prod
  dsimp
  push_cast
  linear_combination -(z.2:F)*w.2*hi

lemma pt_add (i : F) (z w : Pair) :
    pt i (z+w)=pt i z+pt i w := by simp [pt];ring

lemma pt_norm (hi : i^2= -1) (z : Pair) :
    pt i z*((z.1:F)-z.2*i)=(zn z:F) := by
  unfold pt zn
  push_cast
  linear_combination -(z.2:F)^2*hi

variable [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [CharP F p] in
lemma i_pow (hp : p%4=3) (hi : i^2= -1) : i^p= -i := by
  have he : i^4=1 := by rw [show 4=2*2 by decide,pow_mul,hi];ring
  calc
    _ = i^(4*(p/4)+3) := by congr 1;omega
    _ = _ := by rw [pow_add,pow_mul,he,one_pow,one_mul,show 3=2+1 by decide,
                    pow_succ,hi,neg_one_mul]

lemma conjugate (hp : p%4=3) (hi : i^2= -1) (z : Pair) :
    pt i z^p=(z.1:F)-z.2*i := by
  rw [← frobenius_def,pt,map_add,map_mul,map_intCast,map_intCast,frobenius_def,
    i_pow hp hi]
  ring

lemma small_eq (hp : p%4=3) (hi : i^2= -1) (he : pt i z=pt i w)
    (hx : |z.1-w.1|<p) (hy : |z.2-w.2|<p) : z=w := by
  have hz := congrArg (fun a : F => a^p) he
  rw [conjugate hp hi,conjugate hp hi] at hz
  unfold pt at he
  have h₂ : (2:F)≠0 := by
    rw [← Nat.cast_ofNat (R:=F) (n:=2),Ne,CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by change 2<p;omega)
  have h₀ : i≠0 := by intro h; simp [h] at hi
  have h₁ : ((z.1-w.1:ℤ):F)=0 := by
    apply mul_left_cancel₀ h₂
    push_cast
    linear_combination he+hz
  have h₃ : ((z.2-w.2:ℤ):F)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h₂ h₀)
    push_cast
    linear_combination he-hz
  rw [CharP.intCast_eq_zero_iff F p] at h₁ h₃
  rw [abs_lt] at hx hy
  exact Prod.ext (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₁ (by omega)))
    (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₃ (by omega)))

end FourSquareRefinement.Window
