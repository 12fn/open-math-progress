import QuaternionLift
import QuaternionExists
import ModThreeSorting
namespace QuaternionBalance

theorem cast_int_span (x y z : ℤ) :
    ((ModThreeSpread.span x y z:ℤ):ℝ)=span (x:ℝ) (y:ℝ) (z:ℝ) := by
  simp [ModThreeSpread.span,span]

theorem large_odd_square_narrow (hcover : NormalizedProperty)
    (L m : ℕ) (hL : 62500 ≤ L) (hodd : Odd L)
    (hrep : ∃ x y z : ℕ, m=x^2+y^2+z^2) :
    ∃ u v w : ℕ, w ≤ v ∧ v ≤ u ∧ m*L^2=u^2+v^2+w^2 ∧
      148*(u-w)^2 ≤ 81*(m*L^2) := by
  obtain ⟨a,b,c,d,hdc,hcb,hqn,haL,haU⟩ := exists_long_quaternion L hL hodd
  obtain ⟨x,y,z,hzy,hyx,hm⟩ := sorted_three_squares hrep
  have hqnR : (a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2+(d:ℝ)^2=(L:ℝ) := by exact_mod_cast hqn
  obtain ⟨i,hbound⟩ := unscaled_balancing hcover L a b c d x y z
    (by exact_mod_cast (show 0<L by omega)) (by positivity)
    (by exact_mod_cast hdc) (by exact_mod_cast hcb) hqnR haL haU
    (by positivity) (by exact_mod_cast hzy) (by exact_mod_cast hyx)
  let q : ℤ×ℤ×ℤ := transform i (a:ℤ) (b:ℤ) (c:ℤ) (d:ℤ) (x:ℤ) (y:ℤ) (z:ℤ)
  have hqcast : transform i (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) (x:ℝ) (y:ℝ) (z:ℝ) =
      ((q.1:ℝ),(q.2.1:ℝ),(q.2.2:ℝ)) := by
    simpa only [Int.cast_natCast] using transform_cast i (a:ℤ) (b:ℤ) (c:ℤ) (d:ℤ) (x:ℤ) (y:ℤ) (z:ℤ)
  rw [hqcast] at hbound
  simp only at hbound
  rw [←cast_int_span] at hbound
  have hmR : (x:ℝ)^2+(y:ℝ)^2+(z:ℝ)^2=(m:ℝ) := by exact_mod_cast hm.symm
  rw [hmR] at hbound
  have hboundZ : (11:ℤ)*(ModThreeSpread.span q.1 q.2.1 q.2.2)^2 ≤ 6*(L:ℤ)^2*(m:ℤ) := by
    exact_mod_cast hbound
  have hqnZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=(L:ℤ) := by exact_mod_cast hqn
  have hmZ : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=(m:ℤ) := by exact_mod_cast hm.symm
  have hqnorm : q.1^2+q.2.1^2+q.2.2^2=(m:ℤ)*(L:ℤ)^2 := by
    dsimp [q]
    rw [transform_norm,hqnZ,hmZ]
    ring
  obtain ⟨u,v,w,hw,hwv,hvu,he,hs⟩ := ModThreeSpread.sorted_norm_span q.1 q.2.1 q.2.2
  rw [hqnorm] at he
  rw [←hs] at hboundZ
  lift w to ℕ using hw
  lift v to ℕ using (by omega : 0 ≤ v)
  lift u to ℕ using (by omega : 0 ≤ u)
  have hwv' : w ≤ v := by exact_mod_cast hwv
  have hvu' : v ≤ u := by exact_mod_cast hvu
  rw [←Int.natCast_sub (hwv'.trans hvu')] at hboundZ
  have hb : 11*(u-w)^2 ≤ 6*L^2*m := by exact_mod_cast hboundZ
  refine ⟨u,v,w,hwv',hvu',by exact_mod_cast he.symm,?_⟩
  nlinarith only [hb]

end QuaternionBalance
