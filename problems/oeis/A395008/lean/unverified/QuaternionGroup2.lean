import QuaternionHelpers
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
namespace QuaternionBalance

set_option maxHeartbeats 0 in
theorem box2 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (358827/1000000:ℝ) ≤ b ∧ b ≤ (391919/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : 0 ≤ c ∧ c ≤ (391919/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (391919/4000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box2

set_option maxHeartbeats 0 in
theorem box6 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/16:ℝ))
    (hC : (1/16:ℝ) ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (378711/1000000:ℝ) ≤ b ∧ b ≤ (97789/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : 0 ≤ c ∧ c ≤ (97789/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (378711/16000000:ℝ) ≤ d ∧ d ≤ (97789/2000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box6

set_option maxHeartbeats 0 in
theorem box10 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/16:ℝ) ≤ B ∧ B ≤ (1/8:ℝ))
    (hC : (1/16:ℝ) ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (366891/1000000:ℝ) ≤ b ∧ b ≤ (390397/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (366891/16000000:ℝ) ≤ c ∧ c ≤ (390397/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (366891/16000000:ℝ) ≤ d ∧ d ≤ (390397/8000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box10

set_option maxHeartbeats 0 in
theorem box14 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/8:ℝ) ≤ B ∧ B ≤ (3/16:ℝ))
    (hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (17781/50000:ℝ) ≤ b ∧ b ≤ (77187/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (17781/400000:ℝ) ≤ c ∧ c ≤ (231561/3200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (17781/400000:ℝ) ≤ d ∧ d ≤ (77187/800000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box14

set_option maxHeartbeats 0 in
theorem box18 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (162607/500000:ℝ) ≤ b ∧ b ≤ (380217/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (162607/2000000:ℝ) ≤ c ∧ c ≤ (380217/2000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (380217/4000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box18

set_option maxHeartbeats 0 in
theorem box22 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (315947/1000000:ℝ) ≤ b ∧ b ≤ (73901/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (315947/4000000:ℝ) ≤ c ∧ c ≤ (221703/1600000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (315947/4000000:ℝ) ≤ d ∧ d ≤ (73901/400000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box22

set_option maxHeartbeats 0 in
theorem box26 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (30421/100000:ℝ) ≤ b ∧ b ≤ (178653/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (91263/800000:ℝ) ≤ c ∧ c ≤ (178653/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (30421/400000:ℝ) ≤ d ∧ d ≤ (178653/1000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box26

set_option maxHeartbeats 0 in
theorem box30 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (30421/100000:ℝ) ≤ b ∧ b ≤ (173121/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (91263/800000:ℝ) ≤ c ∧ c ≤ (173121/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (91263/800000:ℝ) ≤ d ∧ d ≤ (173121/1000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box30

set_option maxHeartbeats 0 in
theorem box34 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (11691/40000:ℝ) ≤ b ∧ b ≤ (350543/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (11691/80000:ℝ) ≤ c ∧ c ≤ (1051629/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (350543/4000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box34

set_option maxHeartbeats 0 in
theorem box38 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (909/3125:ℝ) ≤ b ∧ b ≤ (68419/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (909/6250:ℝ) ≤ c ∧ c ≤ (68419/320000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (909/12500:ℝ) ≤ d ∧ d ≤ (68419/400000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box38

set_option maxHeartbeats 0 in
theorem box42 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (9/16:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (74423/250000:ℝ) ≤ b ∧ b ≤ (332347/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (74423/500000:ℝ) ≤ c ∧ c ≤ (2991123/16000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (223269/2000000:ℝ) ≤ d ∧ d ≤ (332347/2000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*c)+(-2)*(b*d))-(1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*c)+(-2)*(b*d))-(1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box42

set_option maxHeartbeats 0 in
theorem box46 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (285493/1000000:ℝ) ≤ b ∧ b ≤ (325121/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (285493/1600000:ℝ) ≤ c ∧ c ≤ (975363/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (285493/4000000:ℝ) ≤ d ∧ d ≤ (975363/8000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box46

set_option maxHeartbeats 0 in
theorem box50 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (6889/25000:ℝ) ≤ b ∧ b ≤ (62707/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (20667/100000:ℝ) ≤ c ∧ c ≤ (438949/1600000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (62707/800000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box50

set_option maxHeartbeats 0 in
theorem box54 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : 0 ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (26243/100000:ℝ) ≤ b ∧ b ≤ (1787/6250:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (78729/320000:ℝ) ≤ c ∧ c ≤ (1787/6250:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (1787/50000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box54

set_option maxHeartbeats 0 in
theorem box58 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (134927/500000:ℝ) ≤ b ∧ b ≤ (307447/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (404781/2000000:ℝ) ≤ c ∧ c ≤ (2152129/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (134927/2000000:ℝ) ≤ d ∧ d ≤ (922341/8000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box58

set_option maxHeartbeats 0 in
theorem box62 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (139581/500000:ℝ) ≤ b ∧ b ≤ (320001/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (139581/1000000:ℝ) ≤ c ∧ c ≤ (320001/1600000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (139581/1000000:ℝ) ≤ d ∧ d ≤ (320001/1600000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box62

set_option maxHeartbeats 0 in
theorem box66 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (9/16:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (139581/500000:ℝ) ≤ b ∧ b ≤ (30671/100000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1256229/8000000:ℝ) ≤ c ∧ c ≤ (30671/160000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (1256229/8000000:ℝ) ≤ d ∧ d ≤ (30671/160000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box66

set_option maxHeartbeats 0 in
theorem box70 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (66649/250000:ℝ) ≤ b ∧ b ≤ (305979/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (66649/400000:ℝ) ≤ c ∧ c ≤ (917937/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (66649/500000:ℝ) ≤ d ∧ d ≤ (305979/1600000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box70

set_option maxHeartbeats 0 in
theorem box74 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (16323/62500:ℝ) ≤ b ∧ b ≤ (293653/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (16323/100000:ℝ) ≤ c ∧ c ≤ (3230183/16000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (16323/100000:ℝ) ≤ d ∧ d ≤ (880959/4000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box74

set_option maxHeartbeats 0 in
theorem box78 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (255587/1000000:ℝ) ≤ b ∧ b ≤ (71779/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (2811457/16000000:ℝ) ≤ c ∧ c ≤ (215337/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (255587/1600000:ℝ) ≤ d ∧ d ≤ (215337/1000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box78

set_option maxHeartbeats 0 in
theorem box82 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (262319/1000000:ℝ) ≤ b ∧ b ≤ (280997/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (2885509/16000000:ℝ) ≤ c ∧ c ≤ (842991/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (2885509/16000000:ℝ) ≤ d ∧ d ≤ (842991/4000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box82

set_option maxHeartbeats 0 in
theorem box86 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (249909/1000000:ℝ) ≤ b ∧ b ≤ (10989/40000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (2748999/16000000:ℝ) ≤ c ∧ c ≤ (32967/160000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (749727/4000000:ℝ) ≤ d ∧ d ≤ (142857/640000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box86

set_option maxHeartbeats 0 in
theorem box90 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (249909/1000000:ℝ) ≤ b ∧ b ≤ (140217/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (749727/4000000:ℝ) ≤ c ∧ c ≤ (1822821/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (249909/1600000:ℝ) ≤ d ∧ d ≤ (420651/2000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box90

set_option maxHeartbeats 0 in
theorem box94 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (249909/1000000:ℝ) ≤ b ∧ b ≤ (10989/40000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (749727/4000000:ℝ) ≤ c ∧ c ≤ (142857/640000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (2748999/16000000:ℝ) ≤ d ∧ d ≤ (32967/160000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box94

set_option maxHeartbeats 0 in
theorem box98 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (24097/100000:ℝ) ≤ b ∧ b ≤ (69013/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (168679/800000:ℝ) ≤ c ∧ c ≤ (69013/250000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (24097/200000:ℝ) ≤ d ∧ d ≤ (69013/400000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box98

set_option maxHeartbeats 0 in
theorem box102 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (232749/1000000:ℝ) ≤ b ∧ b ≤ (266899/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1629243/8000000:ℝ) ≤ c ∧ c ≤ (266899/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (232749/1600000:ℝ) ≤ d ∧ d ≤ (800697/4000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box102

set_option maxHeartbeats 0 in
theorem box106 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (62759/250000:ℝ) ≤ b ∧ b ≤ (134427/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (188277/1000000:ℝ) ≤ c ∧ c ≤ (1747551/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (188277/1000000:ℝ) ≤ d ∧ d ≤ (1747551/8000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((2)*(a*c)+(-2)*(b*d))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((2)*(a*c)+(-2)*(b*d))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box106

set_option maxHeartbeats 0 in
theorem box110 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (25/32:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (122297/500000:ℝ) ≤ b ∧ b ≤ (51883/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (122297/640000:ℝ) ≤ c ∧ c ≤ (674479/3200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (366891/2000000:ℝ) ≤ d ∧ d ≤ (674479/3200000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box110

set_option maxHeartbeats 0 in
theorem box114 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (119609/500000:ℝ) ≤ b ∧ b ≤ (131441/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1554917/8000000:ℝ) ≤ c ∧ c ≤ (920087/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (358827/2000000:ℝ) ≤ d ∧ d ≤ (1708733/8000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box114

set_option maxHeartbeats 0 in
theorem box118 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (60087/250000:ℝ) ≤ b ∧ b ≤ (25729/100000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (781131/4000000:ℝ) ≤ c ∧ c ≤ (180103/800000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (781131/4000000:ℝ) ≤ d ∧ d ≤ (180103/800000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box118

set_option maxHeartbeats 0 in
theorem box122 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (27/32:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (118353/500000:ℝ) ≤ b ∧ b ≤ (251037/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1538589/8000000:ℝ) ≤ c ∧ c ≤ (6777999/32000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (1538589/8000000:ℝ) ≤ d ∧ d ≤ (1757259/8000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box122

set_option maxHeartbeats 0 in
theorem box126 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (29393/125000:ℝ) ≤ b ∧ b ≤ (50327/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (382109/2000000:ℝ) ≤ c ∧ c ≤ (352289/1600000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (205751/1000000:ℝ) ≤ d ∧ d ≤ (150981/640000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box126

set_option maxHeartbeats 0 in
theorem box130 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (11691/50000:ℝ) ≤ b ∧ b ≤ (128429/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (81837/400000:ℝ) ≤ c ∧ c ≤ (385287/1600000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (35073/200000:ℝ) ≤ d ∧ d ≤ (1669577/8000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box130

set_option maxHeartbeats 0 in
theorem box134 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (29393/125000:ℝ) ≤ b ∧ b ≤ (50327/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (205751/1000000:ℝ) ≤ c ∧ c ≤ (150981/640000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (382109/2000000:ℝ) ≤ d ∧ d ≤ (352289/1600000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box134

set_option maxHeartbeats 0 in
theorem box138 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (57109/250000:ℝ) ≤ b ∧ b ≤ (62707/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (171327/800000:ℝ) ≤ c ∧ c ≤ (62707/250000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (171327/1000000:ℝ) ≤ d ∧ d ≤ (815191/4000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box138

set_option maxHeartbeats 0 in
theorem box142 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (229939/1000000:ℝ) ≤ b ∧ b ≤ (245957/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (689817/3200000:ℝ) ≤ c ∧ c ≤ (245957/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (2989207/16000000:ℝ) ≤ d ∧ d ≤ (1721699/8000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box142

set_option maxHeartbeats 0 in
theorem box146 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (58177/250000:ℝ) ≤ b ∧ b ≤ (246337/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (407239/2000000:ℝ) ≤ c ∧ c ≤ (7143773/32000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (407239/2000000:ℝ) ≤ d ∧ d ≤ (739011/3200000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box146

set_option maxHeartbeats 0 in
theorem box150 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (14171/62500:ℝ) ≤ b ∧ b ≤ (240349/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (99197/500000:ℝ) ≤ c ∧ c ≤ (6970121/32000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (99197/500000:ℝ) ≤ d ∧ d ≤ (721047/3200000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box150

set_option maxHeartbeats 0 in
theorem box154 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (225369/1000000:ℝ) ≤ b ∧ b ≤ (241003/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1577583/8000000:ℝ) ≤ c ∧ c ≤ (723009/3200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (676107/3200000:ℝ) ≤ d ∧ d ≤ (241003/1000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box154

set_option maxHeartbeats 0 in
theorem box158 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (109793/500000:ℝ) ≤ b ∧ b ≤ (232709/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (3183997/16000000:ℝ) ≤ c ∧ c ≤ (698127/3200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (329379/1600000:ℝ) ≤ d ∧ d ≤ (232709/1000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box158

set_option maxHeartbeats 0 in
theorem box162 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (109793/500000:ℝ) ≤ b ∧ b ≤ (47029/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (329379/1600000:ℝ) ≤ c ∧ c ≤ (47029/200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (768551/4000000:ℝ) ≤ d ∧ d ≤ (141087/640000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((2)*(a*c)+(-2)*(b*d))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((2)*(a*c)+(-2)*(b*d))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box162

set_option maxHeartbeats 0 in
theorem box166 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (31/32:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (109793/500000:ℝ) ≤ b ∧ b ≤ (232541/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (3403583/16000000:ℝ) ≤ c ∧ c ≤ (232541/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (768551/4000000:ℝ) ≤ d ∧ d ≤ (697623/3200000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(-1)*((-2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*d)+(2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box166

set_option maxHeartbeats 0 in
theorem box170 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (31/32:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (110387/500000:ℝ) ≤ b ∧ b ≤ (233493/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (3421997/16000000:ℝ) ≤ c ∧ c ≤ (233493/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (331161/1600000:ℝ) ≤ d ∧ d ≤ (233493/1000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c)))) (C:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((2)*(a*c)+(-2)*(b*d))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((2)*(a*c)+(-2)*(b*d))-(1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box170

set_option maxHeartbeats 0 in
theorem box174 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (219661/1000000:ℝ) ≤ b ∧ b ≤ (46053/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (658983/3200000:ℝ) ≤ c ∧ c ≤ (1427643/6400000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (658983/3200000:ℝ) ≤ d ∧ d ≤ (1427643/6400000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box174

set_option maxHeartbeats 0 in
theorem box178 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (31/32:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (215109/1000000:ℝ) ≤ b ∧ b ≤ (113909/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (6668379/32000000:ℝ) ≤ c ∧ c ≤ (113909/500000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (645327/3200000:ℝ) ≤ d ∧ d ≤ (113909/500000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box178

set_option maxHeartbeats 0 in
theorem box182 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (31/32:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (31/32:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (215109/1000000:ℝ) ≤ b ∧ b ≤ (225447/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (6668379/32000000:ℝ) ≤ c ∧ c ≤ (225447/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (6668379/32000000:ℝ) ≤ d ∧ d ≤ (225447/1000000:ℝ) := by
    rw [hd]
    convert product_bounds (by norm_num) (by norm_num) hbnd hC using 1 <;> norm_num
  have hbb := product_bounds (by norm_num) (by norm_num) hbnd hbnd
  simp only [←sq] at hbb
  have hcc := product_bounds (by norm_num) (by norm_num) hcnd hcnd
  simp only [←sq] at hcc
  have hdd := product_bounds (by norm_num) (by norm_num) hdnd hdnd
  simp only [←sq] at hdd
  have hab := product_bounds (by norm_num) (by norm_num) ha hbnd
  have hac := product_bounds (by norm_num) (by norm_num) ha hcnd
  have had := product_bounds (by norm_num) (by norm_num) ha hdnd
  have hbc := product_bounds (by norm_num) (by norm_num) hbnd hcnd
  have hbd := product_bounds (by norm_num) (by norm_num) hbnd hdnd
  have hcd := product_bounds (by norm_num) (by norm_num) hcnd hdnd
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(0)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box182

end QuaternionBalance
