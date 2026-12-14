import QuaternionHelpers
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
namespace QuaternionBalance

set_option maxHeartbeats 0 in
theorem box3 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/32:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (190731/500000:ℝ) ≤ b ∧ b ≤ (391919/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : 0 ≤ c ∧ c ≤ (391919/32000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (391919/16000000:ℝ) := by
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

#check box3

set_option maxHeartbeats 0 in
theorem box7 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/16:ℝ))
    (hC : (1/16:ℝ) ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (184497/500000:ℝ) ≤ b ∧ b ≤ (23853/62500:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : 0 ≤ c ∧ c ≤ (23853/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (184497/8000000:ℝ) ≤ d ∧ d ≤ (23853/500000:ℝ) := by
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

#check box7

set_option maxHeartbeats 0 in
theorem box11 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/8:ℝ))
    (hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (358827/1000000:ℝ) ≤ b ∧ b ≤ (97223/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : 0 ≤ c ∧ c ≤ (97223/2000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (358827/8000000:ℝ) ≤ d ∧ d ≤ (97223/1000000:ℝ) := by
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

#check box11

set_option maxHeartbeats 0 in
theorem box15 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/16:ℝ) ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (351271/1000000:ℝ) ≤ b ∧ b ≤ (382331/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1053813/16000000:ℝ) ≤ c ∧ c ≤ (382331/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (351271/8000000:ℝ) ≤ d ∧ d ≤ (382331/4000000:ℝ) := by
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

#check box15

set_option maxHeartbeats 0 in
theorem box19 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box19

set_option maxHeartbeats 0 in
theorem box23 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box23

set_option maxHeartbeats 0 in
theorem box27 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (315947/1000000:ℝ) ≤ b ∧ b ≤ (178653/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (947841/8000000:ℝ) ≤ c ∧ c ≤ (178653/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (315947/4000000:ℝ) ≤ d ∧ d ≤ (535959/4000000:ℝ) := by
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

#check box27

set_option maxHeartbeats 0 in
theorem box31 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (55349/200000:ℝ) ≤ b ∧ b ≤ (332347/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (166047/1600000:ℝ) ≤ c ∧ c ≤ (332347/2000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (55349/400000:ℝ) ≤ d ∧ d ≤ (997041/4000000:ℝ) := by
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

#check box31

set_option maxHeartbeats 0 in
theorem box35 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box35

set_option maxHeartbeats 0 in
theorem box39 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (30109/100000:ℝ) ≤ b ∧ b ≤ (68419/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (30109/200000:ℝ) ≤ c ∧ c ≤ (68419/320000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (30109/400000:ℝ) ≤ d ∧ d ≤ (205257/1600000:ℝ) := by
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

#check box39

set_option maxHeartbeats 0 in
theorem box43 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (909/3125:ℝ) ≤ b ∧ b ≤ (64937/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (8181/50000:ℝ) ≤ c ∧ c ≤ (64937/320000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (2727/25000:ℝ) ≤ d ∧ d ≤ (64937/400000:ℝ) := by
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

#check box43

set_option maxHeartbeats 0 in
theorem box47 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (28387/100000:ℝ) ≤ b ∧ b ≤ (158359/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (28387/160000:ℝ) ≤ c ∧ c ≤ (1741949/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (85161/800000:ℝ) ≤ d ∧ d ≤ (158359/1000000:ℝ) := by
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

#check box47

set_option maxHeartbeats 0 in
theorem box51 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((2)*(a*c)+(2)*(b*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((2)*(a*d)+(-2)*(b*c))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(1)*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*d)+(-2)*(b*c))-(1)*((2)*(a*c)+(-2)*(b*d)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(1)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(1)*((-2)*(a*b)+(-2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((2)*(a*c)+(2)*(b*d)))) (C:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((2)*(a*d)+(-2)*(b*c))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))-(-1)*(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((2)*(a*c)+(-2)*(b*d))-(-1)*((-2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(-1)*((-2)*(a*b)+(2)*(c*d)))) (C:=(-1*((-2)*(a*b)+(-2)*(c*d))-(-1)*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z))|-|(((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box51

set_option maxHeartbeats 0 in
theorem box55 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (259431/1000000:ℝ) ≤ b ∧ b ≤ (293653/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1816017/8000000:ℝ) ≤ c ∧ c ≤ (293653/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (259431/8000000:ℝ) ≤ d ∧ d ≤ (293653/4000000:ℝ) := by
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

#check box55

set_option maxHeartbeats 0 in
theorem box59 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (26243/100000:ℝ) ≤ b ∧ b ≤ (37539/125000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (78729/400000:ℝ) ≤ c ∧ c ≤ (262773/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (78729/800000:ℝ) ≤ d ∧ d ≤ (37539/250000:ℝ) := by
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

#check box59

set_option maxHeartbeats 0 in
theorem box63 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box63

set_option maxHeartbeats 0 in
theorem box67 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (66649/250000:ℝ) ≤ b ∧ b ≤ (305979/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (66649/500000:ℝ) ≤ c ∧ c ≤ (305979/1600000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (66649/400000:ℝ) ≤ d ∧ d ≤ (917937/4000000:ℝ) := by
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

#check box67

set_option maxHeartbeats 0 in
theorem box71 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box71

set_option maxHeartbeats 0 in
theorem box75 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box75

set_option maxHeartbeats 0 in
theorem box79 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (16323/62500:ℝ) ≤ b ∧ b ≤ (71779/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (179553/1000000:ℝ) ≤ c ∧ c ≤ (215337/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (16323/100000:ℝ) ≤ d ∧ d ≤ (789569/4000000:ℝ) := by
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

#check box79

set_option maxHeartbeats 0 in
theorem box83 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (255587/1000000:ℝ) ≤ b ∧ b ≤ (274167/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (2811457/16000000:ℝ) ≤ c ∧ c ≤ (822501/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (2811457/16000000:ℝ) ≤ d ∧ d ≤ (822501/4000000:ℝ) := by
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

#check box83

set_option maxHeartbeats 0 in
theorem box87 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box87

set_option maxHeartbeats 0 in
theorem box91 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (255119/1000000:ℝ) ≤ b ∧ b ≤ (140217/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (765357/4000000:ℝ) ≤ c ∧ c ≤ (1822821/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (255119/1600000:ℝ) ≤ d ∧ d ≤ (1542387/8000000:ℝ) := by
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

#check box91

set_option maxHeartbeats 0 in
theorem box95 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box95

set_option maxHeartbeats 0 in
theorem box99 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box99

set_option maxHeartbeats 0 in
theorem box103 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (238451/1000000:ℝ) ≤ b ∧ b ≤ (266899/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1669157/8000000:ℝ) ≤ c ∧ c ≤ (800697/3200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (238451/1600000:ℝ) ≤ d ∧ d ≤ (800697/4000000:ℝ) := by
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

#check box103

set_option maxHeartbeats 0 in
theorem box107 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box107

set_option maxHeartbeats 0 in
theorem box111 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box111

set_option maxHeartbeats 0 in
theorem box115 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box115

set_option maxHeartbeats 0 in
theorem box119 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box119

set_option maxHeartbeats 0 in
theorem box123 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (27/32:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (234181/1000000:ℝ) ≤ b ∧ b ≤ (248283/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (6322887/32000000:ℝ) ≤ c ∧ c ≤ (1737981/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (3044353/16000000:ℝ) ≤ d ∧ d ≤ (1737981/8000000:ℝ) := by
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

#check box123

set_option maxHeartbeats 0 in
theorem box127 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (22911/100000:ℝ) ≤ b ∧ b ≤ (245519/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (297843/1600000:ℝ) ≤ c ∧ c ≤ (1718633/8000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (160377/800000:ℝ) ≤ d ∧ d ≤ (736557/3200000:ℝ) := by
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

#check box127

set_option maxHeartbeats 0 in
theorem box131 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box131

set_option maxHeartbeats 0 in
theorem box135 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (22911/100000:ℝ) ≤ b ∧ b ≤ (245519/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (160377/800000:ℝ) ≤ c ∧ c ≤ (736557/3200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (297843/1600000:ℝ) ≤ d ∧ d ≤ (1718633/8000000:ℝ) := by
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

#check box135

set_option maxHeartbeats 0 in
theorem box139 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box139

set_option maxHeartbeats 0 in
theorem box143 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (112019/500000:ℝ) ≤ b ∧ b ≤ (239979/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (336057/1600000:ℝ) ≤ c ∧ c ≤ (239979/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (1456247/8000000:ℝ) ≤ d ∧ d ≤ (1679853/8000000:ℝ) := by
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

#check box143

set_option maxHeartbeats 0 in
theorem box147 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (28783/125000:ℝ) ≤ b ∧ b ≤ (30459/125000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (834707/4000000:ℝ) ≤ c ∧ c ≤ (91377/400000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (201481/1000000:ℝ) ≤ d ∧ d ≤ (91377/400000:ℝ) := by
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

#check box147

set_option maxHeartbeats 0 in
theorem box151 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (44871/200000:ℝ) ≤ b ∧ b ≤ (237749/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1301259/6400000:ℝ) ≤ c ∧ c ≤ (713247/3200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (314097/1600000:ℝ) ≤ d ∧ d ≤ (713247/3200000:ℝ) := by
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

#check box151

set_option maxHeartbeats 0 in
theorem box155 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box155

set_option maxHeartbeats 0 in
theorem box159 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box159

set_option maxHeartbeats 0 in
theorem box163 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (221971/1000000:ℝ) ≤ b ∧ b ≤ (47029/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (665913/3200000:ℝ) ≤ c ∧ c ≤ (1457899/6400000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (1553797/8000000:ℝ) ≤ d ∧ d ≤ (141087/640000:ℝ) := by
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

#check box163

set_option maxHeartbeats 0 in
theorem box167 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box167

set_option maxHeartbeats 0 in
theorem box171 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (31/32:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box171

set_option maxHeartbeats 0 in
theorem box175 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box175

set_option maxHeartbeats 0 in
theorem box179 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (31/32:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (217349/1000000:ℝ) ≤ b ∧ b ≤ (113909/500000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (6737819/32000000:ℝ) ≤ c ∧ c ≤ (113909/500000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (652047/3200000:ℝ) ≤ d ∧ d ≤ (3531179/16000000:ℝ) := by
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

#check box179

end QuaternionBalance
