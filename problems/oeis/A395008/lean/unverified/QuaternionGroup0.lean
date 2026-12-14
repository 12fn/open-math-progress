import QuaternionHelpers
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
namespace QuaternionBalance

set_option maxHeartbeats 0 in
theorem box0 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ 1)
    (hC : 0 ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*z) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z)) ((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z)) ((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (215109/1000000:ℝ) ≤ b ∧ b ≤ (391919/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : 0 ≤ c ∧ c ≤ (391919/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (391919/1000000:ℝ) := by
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
  have h01p : 1*(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z))-(-1)*((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0))) (B:=(1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*(0)-(-1)*(0)))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z))-(-1)*((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0))) (B:=(-1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*(0)-(-1)*(0)))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z))|-|((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
  have h02p : 1*(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z))-(-1)*((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0))) (B:=(1*(0)-(-1)*(0))) (C:=(1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02m : -1*(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z))-(-1)*((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0))) (B:=(-1*(0)-(-1)*(0))) (C:=(-1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h02 : |(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z))|-|((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h02p]) (by nlinarith only [h02m])
  have h10p : 1*((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0))) (C:=(1*(0)-(-1)*(0)))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10m : -1*((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(-1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0))) (C:=(-1*(0)-(-1)*(0)))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h10 : |((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h10p]) (by nlinarith only [h10m])
  have h12p : 1*((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z))-(-1)*((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(1*(0)-(-1)*(0))) (B:=(1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0))) (C:=(1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z))-(-1)*((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(-1*(0)-(-1)*(0))) (B:=(-1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0))) (C:=(-1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z))|-|((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
  have h20p : 1*((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (B:=(1*(0)-(-1)*(0))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0)))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20m : -1*((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z))-(-1)*(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(-1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (B:=(-1*(0)-(-1)*(0))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0)))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h20 : |((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z))|-|(((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h20p]) (by nlinarith only [h20m])
  have h21p : 1*((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z))-(-1)*((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(1*(0)-(-1)*(0))) (B:=(1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0)))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z))-(-1)*((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle2 (A:=(-1*(0)-(-1)*(0))) (B:=(-1*(0)-(-1)*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))-(-1)*(0)))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) hzy hyx ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z))|-|((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=-1) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box0

set_option maxHeartbeats 0 in
theorem box4 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (1/32:ℝ) ≤ B ∧ B ≤ (1/16:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (380907/1000000:ℝ) ≤ b ∧ b ≤ (24483/62500:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (380907/32000000:ℝ) ≤ c ∧ c ≤ (24483/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (24483/1000000:ℝ) := by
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

#check box4

set_option maxHeartbeats 0 in
theorem box8 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (1/16:ℝ) ≤ B ∧ B ≤ (1/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (378711/1000000:ℝ) ≤ b ∧ b ≤ (97789/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (378711/16000000:ℝ) ≤ c ∧ c ≤ (97789/2000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (97789/4000000:ℝ) := by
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
  have h12p : 1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(0)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*b)+(-2)*(c*d)))) (B:=(1*((2)*(a*d)+(-2)*(b*c))-(0)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(1*((2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12m : -1*(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))-(0)*(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) ≤ (147/200:ℝ)*x+0*y := by
    have ht' := triangle0 (A:=(-1*((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*b)+(-2)*(c*d)))) (B:=(-1*((2)*(a*d)+(-2)*(b*c))-(0)*((-2)*(a*c)+(-2)*(b*d)))) (C:=(-1*((2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))))
      (U:=(147/200:ℝ)) (V:=0) hz hzy ht
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h12 : |(((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z))|-|(((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))| ≤ (147/200:ℝ)*x+0*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h12p]) (by nlinarith only [h12m])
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

#check box8

set_option maxHeartbeats 0 in
theorem box12 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (351271/1000000:ℝ) ≤ b ∧ b ≤ (97223/250000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (351271/8000000:ℝ) ≤ c ∧ c ≤ (97223/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (97223/1000000:ℝ) := by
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

#check box12

set_option maxHeartbeats 0 in
theorem box16 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (162607/500000:ℝ) ≤ b ∧ b ≤ (380217/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : 0 ≤ c ∧ c ≤ (380217/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (162607/2000000:ℝ) ≤ d ∧ d ≤ (380217/2000000:ℝ) := by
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

#check box16

set_option maxHeartbeats 0 in
theorem box20 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (13587/40000:ℝ) ≤ b ∧ b ≤ (380217/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (13587/160000:ℝ) ≤ c ∧ c ≤ (1140651/8000000:ℝ) := by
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

#check box20

set_option maxHeartbeats 0 in
theorem box24 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (82289/250000:ℝ) ≤ b ∧ b ≤ (73901/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (82289/1000000:ℝ) ≤ c ∧ c ≤ (221703/1600000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (82289/1000000:ℝ) ≤ d ∧ d ≤ (221703/1600000:ℝ) := by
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

#check box24

set_option maxHeartbeats 0 in
theorem box28 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box28

set_option maxHeartbeats 0 in
theorem box32 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (909/3125:ℝ) ≤ b ∧ b ≤ (332347/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (2727/25000:ℝ) ≤ c ∧ c ≤ (332347/2000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (909/6250:ℝ) ≤ d ∧ d ≤ (332347/1600000:ℝ) := by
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

#check box32

set_option maxHeartbeats 0 in
theorem box36 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (154539/500000:ℝ) ≤ b ∧ b ≤ (350543/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (154539/1000000:ℝ) ≤ c ∧ c ≤ (350543/1600000:ℝ) := by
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

#check box36

set_option maxHeartbeats 0 in
theorem box40 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box40

set_option maxHeartbeats 0 in
theorem box44 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box44

set_option maxHeartbeats 0 in
theorem box48 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (55349/200000:ℝ) ≤ b ∧ b ≤ (308561/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (608839/3200000:ℝ) ≤ c ∧ c ≤ (925683/4000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (166047/1600000:ℝ) ≤ d ∧ d ≤ (308561/2000000:ℝ) := by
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

#check box48

set_option maxHeartbeats 0 in
theorem box52 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (259431/1000000:ℝ) ≤ b ∧ b ≤ (294949/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (1816017/8000000:ℝ) ≤ c ∧ c ≤ (294949/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : 0 ≤ d ∧ d ≤ (294949/4000000:ℝ) := by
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

#check box52

set_option maxHeartbeats 0 in
theorem box56 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (124193/500000:ℝ) ≤ b ∧ b ≤ (307447/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (372579/2000000:ℝ) ≤ c ∧ c ≤ (307447/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (124193/2000000:ℝ) ≤ d ∧ d ≤ (307447/2000000:ℝ) := by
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

#check box56

set_option maxHeartbeats 0 in
theorem box60 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box60

set_option maxHeartbeats 0 in
theorem box64 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (9/16:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (142583/500000:ℝ) ≤ b ∧ b ≤ (320001/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (142583/1000000:ℝ) ≤ c ∧ c ≤ (2880009/16000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (142583/1000000:ℝ) ≤ d ∧ d ≤ (320001/1600000:ℝ) := by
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

#check box64

set_option maxHeartbeats 0 in
theorem box68 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box68

set_option maxHeartbeats 0 in
theorem box72 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (68237/250000:ℝ) ≤ b ∧ b ≤ (305979/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (68237/400000:ℝ) ≤ c ∧ c ≤ (3365769/16000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (68237/500000:ℝ) ≤ d ∧ d ≤ (305979/1600000:ℝ) := by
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

#check box72

set_option maxHeartbeats 0 in
theorem box76 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (267131/1000000:ℝ) ≤ b ∧ b ≤ (293653/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (267131/1600000:ℝ) ≤ c ∧ c ≤ (3230183/16000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (267131/1600000:ℝ) ≤ d ∧ d ≤ (3230183/16000000:ℝ) := by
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

#check box76

set_option maxHeartbeats 0 in
theorem box80 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box80

set_option maxHeartbeats 0 in
theorem box84 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (244183/1000000:ℝ) ≤ b ∧ b ≤ (10989/40000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (2686013/16000000:ℝ) ≤ c ∧ c ≤ (32967/160000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (732549/4000000:ℝ) ≤ d ∧ d ≤ (76923/320000:ℝ) := by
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

#check box84

set_option maxHeartbeats 0 in
theorem box88 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box88

set_option maxHeartbeats 0 in
theorem box92 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box92

set_option maxHeartbeats 0 in
theorem box96 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box96

set_option maxHeartbeats 0 in
theorem box100 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box100

set_option maxHeartbeats 0 in
theorem box104 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (232749/1000000:ℝ) ≤ b ∧ b ≤ (260153/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (698247/3200000:ℝ) ≤ c ∧ c ≤ (260153/1000000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (232749/1600000:ℝ) ≤ d ∧ d ≤ (780459/4000000:ℝ) := by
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

#check box104

set_option maxHeartbeats 0 in
theorem box108 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (122297/500000:ℝ) ≤ b ∧ b ≤ (3279/12500:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (366891/2000000:ℝ) ≤ c ∧ c ≤ (42627/200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (366891/2000000:ℝ) ≤ d ∧ d ≤ (42627/200000:ℝ) := by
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

#check box108

set_option maxHeartbeats 0 in
theorem box112 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box112

set_option maxHeartbeats 0 in
theorem box116 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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
  have h21p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box116

set_option maxHeartbeats 0 in
theorem box120 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box120

set_option maxHeartbeats 0 in
theorem box124 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (22911/100000:ℝ) ≤ b ∧ b ≤ (50327/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (297843/1600000:ℝ) ≤ c ∧ c ≤ (352289/1600000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (160377/800000:ℝ) ≤ d ∧ d ≤ (150981/640000:ℝ) := by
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

#check box124

set_option maxHeartbeats 0 in
theorem box128 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box128

set_option maxHeartbeats 0 in
theorem box132 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (22911/100000:ℝ) ≤ b ∧ b ≤ (50327/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (160377/800000:ℝ) ≤ c ∧ c ≤ (150981/640000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (297843/1600000:ℝ) ≤ d ∧ d ≤ (352289/1600000:ℝ) := by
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

#check box132

set_option maxHeartbeats 0 in
theorem box136 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box136

set_option maxHeartbeats 0 in
theorem box140 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box140

set_option maxHeartbeats 0 in
theorem box144 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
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

#check box144

set_option maxHeartbeats 0 in
theorem box148 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (44871/200000:ℝ) ≤ b ∧ b ≤ (240349/1000000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (314097/1600000:ℝ) ≤ c ∧ c ≤ (721047/3200000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (314097/1600000:ℝ) ≤ d ∧ d ≤ (721047/3200000:ℝ) := by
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

#check box148

set_option maxHeartbeats 0 in
theorem box152 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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
    have ht' := triangle3 (A:=(1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((-2)*(a*c)+(2)*(b*d))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01m : -1*(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((2)*(a*d)+(2)*(b*c))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((-2)*(a*c)+(2)*(b*d))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h01 : |(((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h01p]) (by nlinarith only [h01m])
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
  have h21p : 1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(1*((-2)*(a*c)+(-2)*(b*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21m : -1*(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))-(0)*(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := by
    have ht' := triangle3 (A:=(-1*((-2)*(a*c)+(-2)*(b*d))-(0)*((2)*(a*d)+(-2)*(b*c)))) (B:=(-1*((-2)*(a*b)+(2)*(c*d))-(0)*((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2)))) (C:=(-1*((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))-(0)*((2)*(a*b)+(2)*(c*d))))
      (U:=(13/25:ℝ)) (V:=(13/25:ℝ)) ht₁ ht₂ ht₃
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
      (by linarith only [hn,hbb.1,hbb.2,hcc.1,hcc.2,hdd.1,hdd.2,hab.1,hab.2,hac.1,hac.2,had.1,had.2,hbc.1,hbc.2,hbd.1,hbd.2,hcd.1,hcd.2])
    convert ht' using 1 <;> ring
  have h21 : |(((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z))|-|(((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z))| ≤ (13/25:ℝ)*x+(13/25:ℝ)*y := pair_bound (s:=0) (by norm_num) (by nlinarith only [h21p]) (by nlinarith only [h21m])
  have hs := span_bound (by positivity : 0 ≤ (13/25:ℝ)*x+(13/25:ℝ)*y) h01 h02 h10 h12 h20 h21
  apply finish0 hx hy
  nlinarith only [hs]

#check box152

set_option maxHeartbeats 0 in
theorem box156 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hn' : a^2+b^2*(1+B^2+C^2)=1 := by rw [hc,hd] at hn; nlinarith only [hn]
  have hbnd : (109793/500000:ℝ) ≤ b ∧ b ≤ (47029/200000:ℝ) := b_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha hB hC hn' (by norm_num) (by norm_num)
  have hcnd : (768551/4000000:ℝ) ≤ c ∧ c ≤ (141087/640000:ℝ) := by
    rw [hc]
    convert product_bounds (by norm_num) (by norm_num) hbnd hB using 1 <;> norm_num
  have hdnd : (329379/1600000:ℝ) ≤ d ∧ d ≤ (47029/200000:ℝ) := by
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

#check box156

set_option maxHeartbeats 0 in
theorem box160 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box160

set_option maxHeartbeats 0 in
theorem box164 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box164

set_option maxHeartbeats 0 in
theorem box168 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box168

set_option maxHeartbeats 0 in
theorem box172 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (31/32:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box172

set_option maxHeartbeats 0 in
theorem box176 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ))
    (hC : (31/32:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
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

#check box176

set_option maxHeartbeats 0 in
theorem box180 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (31/32:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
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

#check box180

end QuaternionBalance
