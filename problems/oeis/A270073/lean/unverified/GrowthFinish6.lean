import GrowthTransfer6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}


variable {t : ℝ}
theorem Data.gain (z : Data X f h r) (b : Band X A B Y t) (hf : 14*H h Y≤H h X) :
    t/100≤log B*(H f B-H f A) := by
  have hh := z.toModel.one b.xpos le_rfl
  have ht : 0≤H h X := by linarith
  have hd : t*H h X/25≤log B*(H h B-H h A) := by
    linarith only [z.main b hf,z.adjust b,mul_le_mul_of_nonneg_left (z.close b) b.pos.le,
      mul_nonneg b.pos.le ht]
  have h₁ := (abs_le.mp (z.endpoint b b.hb le_rfl)).1
  have h₂ := (abs_le.mp (z.endpoint b le_rfl b.hb)).2
  have hl := Weight.lower ((b.xpos.trans_le b.ha).trans_le b.hb)
  have he := mul_le_mul hd hl (by norm_num) ((show 0≤t*H h X/25 by have := b.pos;positivity).trans hd)
  linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_right b.ht ht,
    mul_le_mul_of_nonneg_left hh b.pos.le,ht]

def D : ℕ := 8*2^24

lemma params (hp : 0<L) (hl : 10^6≤log L) :
    Band (L^D) (L^(D+6)) (L^(D+8)) (L^8) (log L) := by
  refine ⟨hl,by positivity,Nat.pow_le_pow_right hp (by decide),
    Nat.pow_le_pow_right hp (by omega),Nat.pow_le_pow_right hp (by omega),?_,?_,?_,?_⟩
  · rw [pow_add]
  all_goals simp only [Nat.cast_pow,log_pow,Nat.cast_add];norm_num [D];linarith

theorem lower {p : ℕ} [Fact p.Prime] (hp : 0<L) (hl : 10^6≤log L)
    (hx : L^D<p) (he : excludes p (L^D)) (ht : Residue.extra p (L^D)) :
    (1:ℝ)/10^11≤ H (probe p false) (L^(D+8))-H (probe p false) (L^(D+6)) := by
  obtain ⟨h,z⟩ := production hx he ht
  have hh := z.gain (params hp hl) (z.factor hp hl (by rw [← pow_mul];exact le_rfl))
  rw [Nat.cast_pow,log_pow] at hh
  have hd : ((D+8:ℕ):ℝ)=134217736 := by norm_num [D]
  rw [hd] at hh
  apply le_of_mul_le_mul_left _ (show 0<log L by linarith)
  linarith only [hh,hl]

end FourSquareRefinement.Growth
