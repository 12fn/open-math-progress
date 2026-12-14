import Scratch

namespace FourPositiveCubes

theorem plane_discriminant_square {K : Type*} [Field K]
    (a b w x y z : K) (hw : w≠0)
    (hc : w^3+x^3+y^3+z^3=0)
    (hxy : x+y=b*w) (hzw : z+a*w=0) :
    ∃ t : K, t^2=3*b*(4*a^3-b^3-4) := by
  have hz : z= -a*w := by linear_combination hzw
  have hy : y=b*w-x := by linear_combination hxy
  have he : w*(3*b*(x-y)^2-(4*a^3-b^3-4)*w^2)=0 := by
    rw [hz, hy] at hc
    rw [hy]
    linear_combination 4*hc
  have he' : 3*b*(x-y)^2=(4*a^3-b^3-4)*w^2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hw)
  refine ⟨3*b*(x-y)/w, ?_⟩
  field_simp
  linear_combination 3*b*he'

theorem integer_plane_discriminant {p w x y z a b : ℕ} (hp : p.Prime)
    (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : p^3=w^3+x^3+y^3+z^3) (hxy : x+y=b*w) (hzw : z+a*w=p) :
    ∃ t : ZMod p, t^2=3*(b : ZMod p)*(4*(a : ZMod p)^3-(b : ZMod p)^3-4) := by
  let : Fact p.Prime := ⟨hp⟩
  have hw3 : 0<w^3 := pow_pos hw _
  have hx3 : 0<x^3 := pow_pos hx _
  have hy3 : 0<y^3 := pow_pos hy _
  have hz3 : 0<z^3 := pow_pos hz _
  have hwp : w<p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hn : (w : ZMod p)≠0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff w p).mp h
    have hh := Nat.le_of_dvd hw hd
    omega
  apply plane_discriminant_square (a : ZMod p) b w x y z hn
  · have h := congrArg (fun n : ℕ => (n : ZMod p)) hc
    push_cast at h
    simpa using h.symm
  · have h := congrArg (fun n : ℕ => (n : ZMod p)) hxy
    push_cast at h
    exact h
  · have h := congrArg (fun n : ℕ => (n : ZMod p)) hzw
    push_cast at h
    simpa using h

end FourPositiveCubes
