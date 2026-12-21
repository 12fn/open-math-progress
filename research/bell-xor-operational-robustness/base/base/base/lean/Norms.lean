import Phases
import Peaks

namespace Bell
noncomputable section
open Complex

def A22 : Coeff := ⟨5,-1,1,3⟩
def B22 : Coeff := ⟨-3,-1,1,3⟩
def A279 : Coeff := ⟨3,-3,-1,1⟩
def A319 : Coeff := ⟨1,1,1,1⟩
def B319 : Coeff := ⟨5,1,-3,1⟩
def A360 : Coeff := ⟨4,0,0,-4⟩
def B360 : Coeff := ⟨-2,2,2,-2⟩

set_option maxHeartbeats 800000
private lemma norm_powers {z : ℂ} (hz : ‖z‖ = 1) :
    z.im^2 = 1-z.re^2 ∧ z.im^4 = (1-z.re^2)^2 ∧ z.im^6 = (1-z.re^2)^3 := by
  have he : z.im^2 = 1-z.re^2 := by rw [← sq_norm_sub_sq_re, hz,one_pow]
  exact ⟨he,by rw [←he,←pow_mul],by rw [←he,←pow_mul]⟩

local macro "diag_norm " u:ident v:ident : tactic => `(tactic| (
  intro z hz
  obtain ⟨he,hf,hg⟩ := norm_powers hz
  unfold $u $v
  simp [
    Coeff.diag, tri, Complex.sq_norm, normSq_apply, mul_re, mul_im]
  ring_nf
  simp only [hg,hf,he]
  ring))

theorem normA22 : HasNorm A22 a22 := by diag_norm A22 a22
theorem normB22 : HasNorm B22 b22 := by diag_norm B22 b22
theorem normA279 : HasNorm A279 a279 := by diag_norm A279 a279
theorem normA319 : HasNorm A319 a319 := by diag_norm A319 a319
theorem normB319 : HasNorm B319 b319 := by diag_norm B319 b319
theorem normA360 : HasNorm A360 a360 := by diag_norm A360 a360
theorem normB360 : HasNorm B360 b360 := by diag_norm B360 b360
end
end Bell
