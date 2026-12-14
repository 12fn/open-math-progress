import BladeStep
namespace FourSquareRefinement.Blade

def cost (p : Spin) := p.a^2+2*p.b^2+2*p.c^2
def inner (p d : Spin) := p.a*d.a+2*p.b*d.b+2*p.c*d.c

variable {b : Bool} {f d p : Spin} {n : ℕ} {r s : ℤ}

lemma Dir.pos (hd : Dir b f d) (hf : 0 < wt f) : 0 < cost d := by
  by_contra! h
  unfold cost at h
  have ha : d.a=0 := by nlinarith [sq_nonneg d.b,sq_nonneg d.c]
  have hb : d.b=0 := by nlinarith [sq_nonneg d.c]
  have hc : d.c=0 := by nlinarith
  have he := sufficient hd.hom hf
  have hu : d.d=0 := by
    rw [coordsRel] at he
    cases b <;> norm_num [signs,row,grid,frame,plus,minus,ha,hb,hc] at he <;> nlinarith
  obtain ⟨x,y,z,w,hp⟩ := hd.1
  simp [ha,hb,hc,hu] at hp

lemma costStep (p d : Spin) (k : ℤ) :
    cost (step p d k)=cost p+2*k*inner p d+cost d*k^2 := by
  simp only [cost,step,Spin.addMul,inner]
  ring

lemma innerStep (p d : Spin) (k : ℤ) :
    inner (step p d k) d=inner p d+k*cost d := by
  simp only [cost,step,Spin.addMul,inner]
  ring

def Reduced (p d : Spin) := 2*|inner p d| ≤ cost d

lemma centered (hd : Dir b f d) (hf : 0 < wt f) (hp : On b r s f p) :
    ∃ q, On b r s f q ∧ Reduced q d ∧ cost q ≤ cost p := by
  obtain ⟨k,hl,hu⟩ := center (cost d) (inner p d) (hd.pos hf)
  refine ⟨step p d (-k),hp.stepOn hd.hom _,?_,?_⟩
  · rw [Reduced,innerStep,neg_mul,mul_comm k,← sub_eq_add_neg]
    rw [← abs_of_nonneg (by decide : (0:ℤ)≤2),← abs_mul,abs_le]
    exact ⟨hl,hu⟩
  rw [costStep]
  rcases lt_trichotomy k 0 with h|h|h
  · nlinarith only [mul_le_mul_of_nonpos_left hu h.le,
      mul_nonneg (hd.pos hf).le (show 0 ≤ k^2+k by nlinarith [show k≤-1 by omega])]
  · simp [h]
  nlinarith only [mul_le_mul_of_nonneg_left hl h.le,
    mul_nonneg (hd.pos hf).le (show 0 ≤ k^2-k by nlinarith [show 1≤k by omega])]

end FourSquareRefinement.Blade
