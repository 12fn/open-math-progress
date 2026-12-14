import Compute
open OpenMath.A299896
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Cached
open CoreScan BarData

def points (bound : ℕ) (c : Fin 128) : List Vec :=
  (List.range 4).flatMap fun r₀ => (List.range 4).flatMap fun r₁ =>
  (List.range 4).flatMap fun r₂ =>
    if divisible4 (coeffPoint c r₀ r₁ r₂) then
      (List.range (widthAt bound c 0 r₀)).flatMap fun m₀ =>
      (List.range (widthAt bound c 1 r₁)).flatMap fun m₁ =>
      (List.range (widthAt bound c 2 r₂)).flatMap fun m₂ =>
        let p := point c r₀ r₁ r₂ m₀ m₁ m₂
        if FastChart.locate p == c then [p] else []
    else []

 theorem all_points (bound : ℕ) (ok : Vec → Bool) (c : Fin 128) :
    (points bound c).all ok = checkConeAt bound ok c := by
  simp only [points, checkConeAt, checkRowAt, List.all_flatMap]
  congr 1
  funext r₀
  congr 1
  funext r₁
  congr 1
  funext r₂
  split <;> simp_all
  congr 1
  funext m₀
  congr 1
  funext m₁
  congr 1
  funext m₂
  split <;> simp_all

end Cached
