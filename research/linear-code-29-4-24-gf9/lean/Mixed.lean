import Sparse
noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Nine
variable {K V : Type} [Field K] [Fintype K] [CharP K 3] [AddCommGroup V] [Module K V]

def delta (f : V → K) (a b c d : V) :=
  f (a+b+c+d) - f (a+b+c) - f (a+b+d) - f (a+c+d) - f (b+c+d) +
  f (a+b) + f (a+c) + f (a+d) + f (b+c) + f (b+d) + f (c+d) -
  f a - f b - f c - f d

set_option maxHeartbeats 1600000 in
lemma polar (a b c d A B C D : K) :
    (a+b+c+d)^2*(A+B+C+D)^2 -
    (a+b+c)^2*(A+B+C)^2 - (a+b+d)^2*(A+B+D)^2 -
    (a+c+d)^2*(A+C+D)^2 - (b+c+d)^2*(B+C+D)^2 +
    (a+b)^2*(A+B)^2 + (a+c)^2*(A+C)^2 + (a+d)^2*(A+D)^2 +
    (b+c)^2*(B+C)^2 + (b+d)^2*(B+D)^2 + (c+d)^2*(C+D)^2 -
    a^2*A^2 - b^2*B^2 - c^2*C^2 - d^2*D^2 =
    4*(A*B*c*d + A*b*C*d + A*b*c*D + a*B*C*d + a*B*c*D + a*b*C*D) := by ring

lemma polar_eight (a b c d : K) :
    delta (fun t : K => t^8) a b c d =
    4*(a^3*b^3*c*d + a^3*b*c^3*d + a^3*b*c*d^3 + a*b^3*c^3*d +
       a*b^3*c*d^3 + a*b*c^3*d^3) := by
  have e (x : K) : x^8 = x^2*(x^3)^2 := by ring
  have t (x y : K) : (x+y)^3 = x^3+y^3 := by
    have h : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
    linear_combination (x*y^2 + x^2*y)*h
  simp only [delta,e,t]
  exact polar _ _ _ _ _ _ _ _

def form4 (g : Forms K V) (a b c d : V) := ∑ j, 4*(g j a)^3*(g j b)^3*(g j c)*(g j d)

set_option maxHeartbeats 1500000 in
lemma mixed (g : Forms K V) (a b c d : V) (x y z t : K) :
    delta (powerSum g) (x • a) (y • b) (z • c) (t • d) =
    x*y*z*t*six (form4 g a b c d) (form4 g a c b d) (form4 g a d b c)
         (form4 g b c a d) (form4 g b d a c) (form4 g c d a b) x y z t := by
  have e (p q r s : V) :
      delta (powerSum g) p q r s =
      ∑ j, delta (fun u : K => u^8) (g j p) (g j q) (g j r) (g j s) := by
    simp only [powerSum,delta,map_add,sum_sub_distrib,sum_add_distrib]
  rw [e]
  simp only [six,form4,Finset.sum_mul,← sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [polar_eight]
  simp only [map_smul,smul_eq_mul]
  ring

def axes (g : Forms K V) (i j k : I) (a b c d : V) : Prop :=
  (g i a = 1 ∧ g i b = 0 ∧ g i c = 0 ∧ g i d = 0) ∧
  (g j a = 0 ∧ g j b = 1 ∧ g j c = 0 ∧ g j d = 0) ∧
  (g k a = 0 ∧ g k b = 0 ∧ g k c = 1 ∧ g k d = 0)

lemma on_axes (g : Forms K V) (i j k : I) (a b c d : V) (h : axes g i j k a b c d)
    (hi : good g i) (hj : good g j) (hk : good g k) (x y z t : K) :
    delta (powerSum g) (x • a) (y • b) (z • c) (t • d) =
    powerSum g (x • a + y • b + z • c + t • d) - powerSum g (x • a + y • b + z • c) := by
  rcases h with ⟨⟨_,ib,ic,id'⟩,⟨ja,_,jc,jd⟩,⟨ka,kb,_,kd⟩⟩
  unfold delta
  rw [hk (x • a+y • b+t • d) (by simp [ka,kb,kd]),
    hj (x • a+z • c+t • d) (by simp [ja,jc,jd]),
    hi (y • b+z • c+t • d) (by simp [ib,ic,id']),
    hk (x • a+y • b) (by simp [ka,kb]),hj (x • a+z • c) (by simp [ja,jc]),
    hj (x • a+t • d) (by simp [ja,jd]),hi (y • b+z • c) (by simp [ib,ic]),
    hi (y • b+t • d) (by simp [ib,id']),hi (z • c+t • d) (by simp [ic,id']),
    hj (x • a) (by simp [ja]),hi (y • b) (by simp [ib]),hi (z • c) (by simp [ic]),
    hi (t • d) (by simp [id'])]
  simp
end Nine
