import Mathlib
namespace QuaternionBalance

def span (x y z : ℝ) := max |x| (max |y| |z|)-min |x| (min |y| |z|)

theorem span_nonneg (x y z : ℝ) : 0 ≤ span x y z := by
  have h1 : min |x| (min |y| |z|)  ≤  |x| := min_le_left _ _
  have h2 : |x|  ≤  max |x| (max |y| |z|) := le_max_left _ _
  exact sub_nonneg.mpr (h1.trans h2)

theorem span_bound {a b c H : ℝ} (hH : 0 ≤ H)
    (hab : |a|-|b| ≤ H) (hac : |a|-|c| ≤ H) (hba : |b|-|a| ≤ H)
    (hbc : |b|-|c| ≤ H) (hca : |c|-|a| ≤ H) (hcb : |c|-|b| ≤ H) : span a b c ≤ H := by
  rcases le_total |a| |b| with hab' | hba'
  · rcases le_total |b| |c| with hbc' | hcb'
    · simpa [span,max_eq_right hab',max_eq_right hbc',min_eq_left hab',min_eq_left hbc',
        max_eq_right (hab'.trans hbc'),min_eq_left (hab'.trans hbc')] using hca
    · rcases le_total |a| |c| with hac' | hca'
      · simpa [span,max_eq_right hab',max_eq_left hcb',min_eq_left hac',min_eq_right hcb'] using hba
      · simpa [span,max_eq_right hab',max_eq_left hcb',min_eq_right hca',min_eq_right hcb'] using hbc
  · rcases le_total |a| |c| with hac' | hca'
    · simpa [span,max_eq_right (hba'.trans hac'),max_eq_right hac',min_eq_left (hba'.trans hac'),
        min_eq_right hba'] using hcb
    · rcases le_total |b| |c| with hbc' | hcb'
      · simpa [span,max_eq_right hbc',max_eq_left hca',min_eq_left hbc',min_eq_right hba'] using hab
      · simpa [span,max_eq_left hba',max_eq_left hcb',min_eq_right (hcb'.trans hba'),min_eq_right hcb'] using hac

theorem pair_bound {a b H s : ℝ} (hs : s=-1 ∨ s=0 ∨ s=1)
    (hp : a-s*b ≤ H) (hm : -a-s*b ≤ H) : |a|-|b| ≤ H := by
  have ha : |a| ≤ H+s*b := abs_le.mpr ⟨by linarith,by linarith⟩
  rcases hs with rfl | rfl | rfl
  · nlinarith [neg_le_abs b]
  · nlinarith [abs_nonneg b]
  · nlinarith [le_abs_self b]

theorem triangle0 {x y z A B C U V : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : 2*y ≤ x)
    (h1 : 2*A ≤ 2*U) (h2 : 2*A+B ≤ 2*U+V) (h3 : 2*A+B+C ≤ 2*U+V) :
    A*x+B*y+C*z ≤ U*x+V*y := by
  have h₁ := mul_nonneg (show 0 ≤ x/2-y by linarith) (sub_nonneg.mpr h1)
  have h₂ := mul_nonneg (show 0 ≤ y-z by linarith) (sub_nonneg.mpr h2)
  have h₃ := mul_nonneg hz (sub_nonneg.mpr h3)
  nlinarith only [h₁,h₂,h₃]

theorem triangle1 {x y z A B C U V : ℝ} (hz : 0 ≤ z) (hyx : y ≤ x) (hyz : x ≤ 2*(y-z))
    (h1 : 2*A+B ≤ 2*U+V) (h2 : 2*A+2*B ≤ 2*U+2*V) (h3 : 2*A+2*B+C ≤ 2*U+2*V) :
    A*x+B*y+C*z ≤ U*x+V*y := by
  have h₁ := mul_nonneg (show 0 ≤ x-y by linarith) (sub_nonneg.mpr h1)
  have h₂ := mul_nonneg (show 0 ≤ y-x/2-z by linarith) (sub_nonneg.mpr h2)
  have h₃ := mul_nonneg hz (sub_nonneg.mpr h3)
  nlinarith only [h₁,h₂,h₃]

theorem triangle2 {x y z A B C U V : ℝ} (hzy : z ≤ y) (hyx : y ≤ x) (hzx : x ≤ 2*z)
    (h1 : 2*A+B+C ≤ 2*U+V) (h2 : 2*A+2*B+C ≤ 2*U+2*V) (h3 : 2*A+2*B+2*C ≤ 2*U+2*V) :
    A*x+B*y+C*z ≤ U*x+V*y := by
  have h₁ := mul_nonneg (show 0 ≤ x-y by linarith) (sub_nonneg.mpr h1)
  have h₂ := mul_nonneg (show 0 ≤ y-z by linarith) (sub_nonneg.mpr h2)
  have h₃ := mul_nonneg (show 0 ≤ z-x/2 by linarith) (sub_nonneg.mpr h3)
  nlinarith only [h₁,h₂,h₃]

theorem triangle3 {x y z A B C U V : ℝ} (hxy : x ≤ 2*y) (hzx : 2*z ≤ x) (hyz : 2*(y-z) ≤ x)
    (h1 : 2*A+B ≤ 2*U+V) (h2 : 2*A+B+C ≤ 2*U+V) (h3 : 2*A+2*B+C ≤ 2*U+2*V) :
    A*x+B*y+C*z ≤ U*x+V*y := by
  have h₁ := mul_nonneg (show 0 ≤ x/2-z by linarith) (sub_nonneg.mpr h1)
  have h₂ := mul_nonneg (show 0 ≤ x/2-y+z by linarith) (sub_nonneg.mpr h2)
  have h₃ := mul_nonneg (show 0 ≤ y-x/2 by linarith) (sub_nonneg.mpr h3)
  nlinarith only [h₁,h₂,h₃]

theorem norm_identity (a b c d x y z : ℝ) :
    ((a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z)^2+
    (2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z)^2+
    (2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z)^2 =
    (a^2+b^2+c^2+d^2)^2*(x^2+y^2+z^2) := by ring

theorem product_bounds {x y l u v w : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v)
    (hx : l ≤ x ∧ x ≤ u) (hy : v ≤ y ∧ y ≤ w) : l*v ≤ x*y ∧ x*y ≤ u*w := by
  have hx0 : 0 ≤ x := hl.trans hx.1
  have hy0 : 0 ≤ y := hv.trans hy.1
  exact ⟨mul_le_mul hx.1 hy.1 hv hx0,mul_le_mul hx.2 hy.2 hy0 (hx0.trans hx.2)⟩

theorem b_bounds {a b B C al ah Bl Bh Cl Ch bl bh : ℝ}
    (ha0 : 0 ≤ al) (hBl : 0 ≤ Bl) (hCl : 0 ≤ Cl) (hbl : 0 ≤ bl) (hbh : 0 ≤ bh)
    (hb : 0 ≤ b) (ha : al ≤ a ∧ a ≤ ah) (hB : Bl ≤ B ∧ B ≤ Bh) (hC : Cl ≤ C ∧ C ≤ Ch)
    (hn : a^2+b^2*(1+B^2+C^2)=1)
    (hlo : bl^2*(1+Bh^2+Ch^2) ≤ 1-ah^2)
    (hhi : 1-al^2 ≤ bh^2*(1+Bl^2+Cl^2)) : bl ≤ b ∧ b ≤ bh := by
  have ha' := product_bounds ha0 ha0 ha ha
  have hB' := product_bounds hBl hBl hB hB
  have hC' := product_bounds hCl hCl hC hC
  simp only [←sq] at ha' hB' hC'
  have hlu : 1+Bl^2+Cl^2 ≤ 1+B^2+C^2 := by linarith [hB'.1,hC'.1]
  have huu : 1+B^2+C^2 ≤ 1+Bh^2+Ch^2 := by linarith [hB'.2,hC'.2]
  have hmullo := mul_le_mul_of_nonneg_left hlu (sq_nonneg b)
  have hmulhi := mul_le_mul_of_nonneg_left huu (sq_nonneg b)
  have hlo' : bl^2*(1+Bh^2+Ch^2) ≤ b^2*(1+Bh^2+Ch^2) := by linarith [ha'.2]
  have hhi' : b^2*(1+Bl^2+Cl^2) ≤ bh^2*(1+Bl^2+Cl^2) := by linarith [ha'.1]
  have ht : 0<1+Bh^2+Ch^2 := by positivity
  have hs : 0<1+Bl^2+Cl^2 := by positivity
  exact ⟨(sq_le_sq₀ hbl hb).mp ((mul_le_mul_iff_left₀ ht).mp hlo'),
    (sq_le_sq₀ hb hbh).mp ((mul_le_mul_iff_left₀ hs).mp hhi')⟩

theorem finish0 {a b c x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : span a b c ≤ (13/25:ℝ)*(x+y)) :
    11*(span a b c)^2 ≤ 6*(x^2+y^2+z^2) := by
  have hs := span_nonneg a b c
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (13/25:ℝ)*(x+y)+span a b c by positivity)
  nlinarith [sq_nonneg (x-y),sq_nonneg z]

theorem finish1 {a b c x y z : ℝ} (hx : 0 ≤ x)
    (h : span a b c ≤ (147/200:ℝ)*x) :
    11*(span a b c)^2 ≤ 6*(x^2+y^2+z^2) := by
  have hs := span_nonneg a b c
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (147/200:ℝ)*x+span a b c by positivity)
  nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]

end QuaternionBalance

namespace QuaternionBalance

set_option maxHeartbeats 0 in
theorem box0 (a b c d B C x y z : ℝ)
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

end QuaternionBalance
