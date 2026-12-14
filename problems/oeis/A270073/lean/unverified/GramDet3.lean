import BladeMetric
namespace FourSquareRefinement.Blade
open Matrix

abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

def metricMat (b : Bool) : Mat :=
  !![1,0,0,0; 0,1,-2*sg b,0; 0,-2*sg b,1,0; 0,0,0,2*sg b]
def altMat (b : Bool) : Mat :=
  !![1,0,0,0; 0,0,-4*sg b,0; 0,-4*sg b,0,0; 0,0,0,4*sg b]
def listV (v : Spin) : Fin 4 → ℤ := ![v.a,v.b,v.c,v.d]
def rows (a : Fin 4 → Spin) : Mat := Matrix.of (fun i => listV (a i))
def gramMat (g : Spin → Spin → ℤ) (a : Fin 4 → Spin) : Mat :=
  Matrix.of (fun i j => g (a i) (a j))

lemma metricGram (b : Bool) (a : Fin 4 → Spin) :
    (gramMat (metric b) a).det=(-6*sg b)*(rows a).det^2 := by
  have he : gramMat (metric b) a=rows a*metricMat b*(rows a)ᵀ := by
    ext i j
    simp [gramMat,rows,listV,metricMat,metric,Matrix.mul_apply,Fin.sum_univ_four]
    ring
  have hm : (metricMat b).det = -6*sg b := by
    cases b <;> rw [det_succ_row_zero,Fin.sum_univ_four] <;>
      simp only [det_fin_three] <;> decide +kernel
  rw [he,det_mul,det_mul,det_transpose,hm]
  ring

lemma altGram (b : Bool) (a : Fin 4 → Spin) :
    (gramMat (alt b) a).det=(-64*sg b)*(rows a).det^2 := by
  have he : gramMat (alt b) a=rows a*altMat b*(rows a)ᵀ := by
    ext i j
    simp [gramMat,rows,listV,altMat,alt,metric,inner,Matrix.mul_apply,Fin.sum_univ_four]
    ring
  have hm : (altMat b).det = -64*sg b := by
    cases b <;> rw [det_succ_row_zero,Fin.sum_univ_four] <;>
      simp only [det_fin_three] <;> decide +kernel
  rw [he,det_mul,det_mul,det_transpose,hm]
  ring

end FourSquareRefinement.Blade
