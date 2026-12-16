import TransPower6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}
variable {p q : ℕ} [Fact p.Prime]


lemma duo (hx : X<p) (h : excludes p X) (hn : N≤X) :
    H (diff p false) N+H (diff p true) N=mass N-twist N := by
  unfold H total mass twist
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [← add_div,(pair hx h ((mem_Icc.mp hd).2.trans hn)).2,coeff]
  ring

lemma selection (hp : 0<L) (hl : 30≤log L) (hx : L^144<p)
    (h : excludes p (L^144)) :
    ∃ b : Bool, log L≤H (diff p b) (L^140)-H (diff p b) (L^136) := by
  have hu := duo hx h (Nat.pow_le_pow_right hp (show 140≤144 by decide))
  have hv := duo hx h (Nat.pow_le_pow_right hp (show 136≤144 by decide))
  have ha := (mass_estimate (show 0<L^140 by positivity)).1
  have hb := (mass_estimate (show 0<L^136 by positivity)).2
  rw [Nat.cast_pow,log_pow] at ha hb
  norm_num at ha hb
  have hd := (abs_le.mp (twist_bound (show 0<L^140 by positivity))).2
  have he := (abs_le.mp (twist_bound (show 0<L^136 by positivity))).1
  by_contra! ho
  linarith only [ho false,ho true,hu,hv,ha,hb,hd,he,hl]

theorem transfer (hp : 0<L) (hl : 10^24≤log L) (hx : L^144<p)
    (h : excludes p (L^144)) :
    ∃ b : Bool, 1/1000≤H (probe p b) (L^144)-H (probe p b) (L^136) := by
  obtain ⟨b,hb⟩ := selection hp (by linarith) hx h
  have hm : ∃ t, Model (L^144) (probe p b) t (diff p b) := by
    apply model_of (probe_one _) (probe_mul _)
    intro d hd
    rw [← diff_val]
    exact (pair hx h hd).1 b
  obtain ⟨t,ht⟩ := hm
  exact ⟨b,ht.gain hp hl hb⟩

end FourSquareRefinement.Transfer
