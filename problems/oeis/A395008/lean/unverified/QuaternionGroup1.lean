import QuaternionHelpers
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
namespace QuaternionBalance

set_option maxHeartbeats 0 in
theorem box1 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (162607/500000:ℝ) ≤ b ∧ b ≤ (391919/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : 0 ≤ c ∧ c ≤ (391919/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (391919/2000000:ℝ) := by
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
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle1 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z))|-|(((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box1

set_option maxHeartbeats 0 in
theorem box5 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/16:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (371133/1000000:ℝ) ≤ b ∧ b ≤ (382393/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : 0 ≤ c ∧ c ≤ (382393/16000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (382393/16000000:ℝ) := by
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
  have h01p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(0)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(0)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(0)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(0)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*c)+(-2)*(b*d))-(0)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(0)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(0)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*c)+(-2)*(b*d))-(0)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box5

set_option maxHeartbeats 0 in
theorem box9 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/16:ℝ) ≤ B ∧ B ≤ (1/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (184497/500000:ℝ) ≤ b ∧ b ≤ (23853/62500:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (184497/8000000:ℝ) ≤ c ∧ c ≤ (23853/500000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (23853/1000000:ℝ) := by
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
  have h02p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(0)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(0)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(0)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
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

#check box9

set_option maxHeartbeats 0 in
theorem box13 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (358827/1000000:ℝ) ≤ b ∧ b ≤ (97223/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (358827/8000000:ℝ) ≤ c ∧ c ≤ (97223/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (97223/2000000:ℝ) := by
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

#check box13

set_option maxHeartbeats 0 in
theorem box17 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (162607/500000:ℝ) ≤ b ∧ b ≤ (94363/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (162607/4000000:ℝ) ≤ c ∧ c ≤ (94363/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (162607/2000000:ℝ) ≤ d ∧ d ≤ (94363/500000:ℝ) := by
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
  have h01p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-2)*(a*d)+(2)*(b*c))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(-1)*((-2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*d)+(2)*(b*c))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*c)+(-2)*(b*d))-(1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*c)+(-2)*(b*d))-(1)*((-2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (147/200:ℝ)*x+0*y) h01 h02 h10 h12 h20 h21
  apply finish1 hx
  simpa using hs

#check box17

set_option maxHeartbeats 0 in
theorem box21 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (162607/500000:ℝ) ≤ b ∧ b ≤ (73393/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (487821/4000000:ℝ) ≤ c ∧ c ≤ (73393/400000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (73393/800000:ℝ) := by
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

#check box21

set_option maxHeartbeats 0 in
theorem box25 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (315947/1000000:ℝ) ≤ b ∧ b ≤ (178653/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (315947/4000000:ℝ) ≤ c ∧ c ≤ (535959/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (947841/8000000:ℝ) ≤ d ∧ d ≤ (178653/1000000:ℝ) := by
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
  have h01p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(1)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle0 (A:=(-1*((2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*c)+(-2)*(b*d))-(-1)*((2)*(a*d)+(-2)*(b*c)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box25

set_option maxHeartbeats 0 in
theorem box29 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box29

set_option maxHeartbeats 0 in
theorem box33 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/16:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (909/3125:ℝ) ≤ b ∧ b ≤ (8161/25000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (6363/50000:ℝ) ≤ c ∧ c ≤ (8161/50000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (909/6250:ℝ) ≤ d ∧ d ≤ (8161/40000:ℝ) := by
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

#check box33

set_option maxHeartbeats 0 in
theorem box37 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (11691/40000:ℝ) ≤ b ∧ b ≤ (332347/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (11691/64000:ℝ) ≤ c ∧ c ≤ (997041/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (332347/4000000:ℝ) := by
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

#check box37

set_option maxHeartbeats 0 in
theorem box41 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (909/3125:ℝ) ≤ b ∧ b ≤ (332347/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (909/6250:ℝ) ≤ c ∧ c ≤ (332347/1600000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (2727/25000:ℝ) ≤ d ∧ d ≤ (332347/2000000:ℝ) := by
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
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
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

#check box41

set_option maxHeartbeats 0 in
theorem box45 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (55349/200000:ℝ) ≤ b ∧ b ≤ (325121/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (55349/320000:ℝ) ≤ c ∧ c ≤ (975363/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (55349/800000:ℝ) ≤ d ∧ d ≤ (325121/2000000:ℝ) := by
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
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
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

#check box45

set_option maxHeartbeats 0 in
theorem box49 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ 1)
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (259431/1000000:ℝ) ≤ b ∧ b ≤ (62707/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (778293/4000000:ℝ) ≤ c ∧ c ≤ (62707/200000:ℝ) := by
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

#check box49

set_option maxHeartbeats 0 in
theorem box53 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (270687/1000000:ℝ) ≤ b ∧ b ≤ (294949/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1894809/8000000:ℝ) ≤ c ∧ c ≤ (884847/3200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (294949/8000000:ℝ) := by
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

#check box53

set_option maxHeartbeats 0 in
theorem box57 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (26243/100000:ℝ) ≤ b ∧ b ≤ (307447/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (78729/400000:ℝ) ≤ c ∧ c ≤ (2152129/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (26243/400000:ℝ) ≤ d ∧ d ≤ (307447/2000000:ℝ) := by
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
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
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

#check box57

set_option maxHeartbeats 0 in
theorem box61 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (124193/500000:ℝ) ≤ b ∧ b ≤ (289863/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (869351/4000000:ℝ) ≤ c ∧ c ≤ (289863/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (124193/2000000:ℝ) ≤ d ∧ d ≤ (289863/2000000:ℝ) := by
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
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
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

#check box61

set_option maxHeartbeats 0 in
theorem box65 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (9/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (142583/500000:ℝ) ≤ b ∧ b ≤ (39143/125000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1283247/8000000:ℝ) ≤ c ∧ c ≤ (39143/200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (142583/1000000:ℝ) ≤ d ∧ d ≤ (352287/2000000:ℝ) := by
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
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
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

#check box65

set_option maxHeartbeats 0 in
theorem box69 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (66649/250000:ℝ) ≤ b ∧ b ≤ (4687/15625:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (599841/4000000:ℝ) ≤ c ∧ c ≤ (4687/25000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (66649/400000:ℝ) ≤ d ∧ d ≤ (14061/62500:ℝ) := by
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
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))-(1)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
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

#check box69

set_option maxHeartbeats 0 in
theorem box73 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (66649/250000:ℝ) ≤ b ∧ b ≤ (59721/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (733139/4000000:ℝ) ≤ c ∧ c ≤ (179163/800000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (66649/500000:ℝ) ≤ d ∧ d ≤ (59721/320000:ℝ) := by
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
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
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

#check box73

set_option maxHeartbeats 0 in
theorem box77 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (16323/62500:ℝ) ≤ b ∧ b ≤ (71779/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (16323/100000:ℝ) ≤ c ∧ c ≤ (789569/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (179553/1000000:ℝ) ≤ d ∧ d ≤ (215337/1000000:ℝ) := by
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

#check box77

set_option maxHeartbeats 0 in
theorem box81 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (255587/1000000:ℝ) ≤ b ∧ b ≤ (280997/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (2811457/16000000:ℝ) ≤ c ∧ c ≤ (842991/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (2811457/16000000:ℝ) ≤ d ∧ d ≤ (842991/4000000:ℝ) := by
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

#check box81

set_option maxHeartbeats 0 in
theorem box85 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box85

set_option maxHeartbeats 0 in
theorem box89 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (253729/1000000:ℝ) ≤ b ∧ b ≤ (29111/100000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (761187/4000000:ℝ) ≤ c ∧ c ≤ (203777/800000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (253729/2000000:ℝ) ≤ d ∧ d ≤ (29111/160000:ℝ) := by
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
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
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

#check box89

set_option maxHeartbeats 0 in
theorem box93 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box93

set_option maxHeartbeats 0 in
theorem box97 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (244183/1000000:ℝ) ≤ b ∧ b ≤ (68419/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (3174379/16000000:ℝ) ≤ c ∧ c ≤ (478933/2000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (244183/1600000:ℝ) ≤ d ∧ d ≤ (205257/1000000:ℝ) := by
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
  have h20p : 1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*b)+(-2)*(c*d))-(1)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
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

#check box97

set_option maxHeartbeats 0 in
theorem box101 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box101

set_option maxHeartbeats 0 in
theorem box105 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (122297/500000:ℝ) ≤ b ∧ b ≤ (134427/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (366891/2000000:ℝ) ≤ c ∧ c ≤ (1747551/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (366891/2000000:ℝ) ≤ d ∧ d ≤ (1747551/8000000:ℝ) := by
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

#check box105

set_option maxHeartbeats 0 in
theorem box109 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (25/32:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (123631/500000:ℝ) ≤ b ∧ b ≤ (3279/12500:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (370893/2000000:ℝ) ≤ c ∧ c ≤ (3279/16000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (370893/2000000:ℝ) ≤ d ∧ d ≤ (42627/200000:ℝ) := by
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

#check box109

set_option maxHeartbeats 0 in
theorem box113 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (119609/500000:ℝ) ≤ b ∧ b ≤ (131441/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (358827/2000000:ℝ) ≤ c ∧ c ≤ (1708733/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (1554917/8000000:ℝ) ≤ d ∧ d ≤ (920087/4000000:ℝ) := by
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

#check box113

set_option maxHeartbeats 0 in
theorem box117 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box117

set_option maxHeartbeats 0 in
theorem box121 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (234181/1000000:ℝ) ≤ b ∧ b ≤ (251037/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (3044353/16000000:ℝ) ≤ c ∧ c ≤ (1757259/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (3044353/16000000:ℝ) ≤ d ∧ d ≤ (1757259/8000000:ℝ) := by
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

#check box121

set_option maxHeartbeats 0 in
theorem box125 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box125

set_option maxHeartbeats 0 in
theorem box129 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box129

set_option maxHeartbeats 0 in
theorem box133 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box133

set_option maxHeartbeats 0 in
theorem box137 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box137

set_option maxHeartbeats 0 in
theorem box141 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (112019/500000:ℝ) ≤ b ∧ b ≤ (245957/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (336057/1600000:ℝ) ≤ c ∧ c ≤ (245957/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (1456247/8000000:ℝ) ≤ d ∧ d ≤ (1721699/8000000:ℝ) := by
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

#check box141

set_option maxHeartbeats 0 in
theorem box145 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (28783/125000:ℝ) ≤ b ∧ b ≤ (246337/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (201481/1000000:ℝ) ≤ c ∧ c ≤ (739011/3200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (201481/1000000:ℝ) ≤ d ∧ d ≤ (739011/3200000:ℝ) := by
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

#check box145

set_option maxHeartbeats 0 in
theorem box149 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box149

set_option maxHeartbeats 0 in
theorem box153 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box153

set_option maxHeartbeats 0 in
theorem box157 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box157

set_option maxHeartbeats 0 in
theorem box161 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (225369/1000000:ℝ) ≤ b ∧ b ≤ (241003/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (676107/3200000:ℝ) ≤ c ∧ c ≤ (241003/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (1577583/8000000:ℝ) ≤ d ∧ d ≤ (723009/3200000:ℝ) := by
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
  have h10p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((2)*(a*c)+(2)*(b*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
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

#check box161

set_option maxHeartbeats 0 in
theorem box165 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (31/32:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box165

set_option maxHeartbeats 0 in
theorem box169 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (223073/1000000:ℝ) ≤ b ∧ b ≤ (236001/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (669219/3200000:ℝ) ≤ c ∧ c ≤ (7316031/32000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (669219/3200000:ℝ) ≤ d ∧ d ≤ (236001/1000000:ℝ) := by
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

#check box169

set_option maxHeartbeats 0 in
theorem box173 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (217349/1000000:ℝ) ≤ b ∧ b ≤ (46053/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (652047/3200000:ℝ) ≤ c ∧ c ≤ (1427643/6400000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (652047/3200000:ℝ) ≤ d ∧ d ≤ (46053/200000:ℝ) := by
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

#check box173

set_option maxHeartbeats 0 in
theorem box177 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ))
    (hC : (31/32:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (217349/1000000:ℝ) ≤ b ∧ b ≤ (113909/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (652047/3200000:ℝ) ≤ c ∧ c ≤ (3531179/16000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (6737819/32000000:ℝ) ≤ d ∧ d ≤ (113909/500000:ℝ) := by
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

#check box177

set_option maxHeartbeats 0 in
theorem box181 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (31/32:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (31/32:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box181

end QuaternionBalance
