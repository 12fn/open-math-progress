import MetricThree
namespace FourSquareRefinement.Blade
variable {b : Bool} {f d u v : Spin}

lemma noLinear (hf : 0<wt f) (hd : Dir b f d)
    (hu : On b 1 0 f u) (hv : On b 0 1 f v)
    {a c x y m : ℤ} (hm : m≠0)
    (h1 : a^2+cost d*x^2=m^2*entry b d u u)
    (h2 : a*c+cost d*x*y=m^2*entry b d u v)
    (h3 : c^2+cost d*y^2=m^2*entry b d v v) : False := by
  have hdd : metric b d d=0 := by simpa using On.metricEq hf hd.hom
  have h := determinant hf hd hu hv
  apply Pell.nonsquare (a:=a*y-c*x) (b:=4*m^2) (squareObstruction hdd hd.1) (by positivity)
  apply mul_left_cancel₀ (hd.pos hf).ne'
  linear_combination (c^2+cost d*y^2)*h1 + m^2*entry b d u u*h3 -
    (a*c+cost d*x*y+m^2*entry b d u v)*h2 + m^4*h

end FourSquareRefinement.Blade
