import MomentPair5
namespace FourSquareRefinement.Moment
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

noncomputable def win (V : Finset F) (x : F) := ∑ a∈V, χ (x+a)

lemma expand (V : Finset F) (x : F) :
    win V x ^ 4= ∑ a∈V, ∑ b∈V, ∑ c∈V, ∑ d∈V, χ (x+a)*χ (x+b)*χ (x+c)*χ (x+d) := by
  rw [show win V x^4=win V x*win V x*win V x*win V x by ring]
  unfold win
  simp only [← mul_sum,← sum_mul]

lemma move (V : Finset F) :
    (∑ x : F, win V x^4)=∑ a∈V, ∑ b∈V, ∑ c∈V, ∑ d∈V, corr a b c d := by
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl;intro a _
  rw [sum_comm]
  apply sum_congr rfl;intro b _
  rw [sum_comm]
  apply sum_congr rfl;intro c _
  rw [sum_comm]; rfl

lemma tie_sum {V : Finset F} (ha : a∈V) : ∑ b∈V, tie a b=1 := by
  simp [tie,ha]

lemma triple {V : Finset F} (ha : a∈V) :
    (∑ b∈V, ∑ c∈V, ∑ d∈V, (tie a b*tie c d+tie a c*tie b d+tie a d*tie b c)) =
    3*(V.card:ℝ) := by
  have he (b c : F) (hb : b∈V) (hc : c∈V) :
      (∑ d∈V, (tie a b*tie c d+tie a c*tie b d+tie a d*tie b c)) =
       tie a b+tie a c+tie b c := by
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,
      tie_sum hc,tie_sum hb,tie_sum ha];ring
  have hf (b : F) (hb : b∈V) :
      (∑ c∈V, ∑ d∈V, (tie a b*tie c d+tie a c*tie b d+tie a d*tie b c)) =
      V.card*tie a b+1+1 := by
    rw [sum_congr rfl (fun c hc => he b c hb hc),sum_add_distrib,sum_add_distrib,
      tie_sum ha,tie_sum hb,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl hf,sum_add_distrib,sum_add_distrib,← mul_sum,tie_sum ha,sum_const,
    nsmul_eq_mul]
  ring

end FourSquareRefinement.Moment
