import MomentPower5
namespace FourSquareRefinement.Moment
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

variable [CharP F p]

theorem fourth (hc : Fintype.card F=p^2) (hp : 20≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^2) :
    (∑ x : F, win V x^4)≤204*(p:ℝ)*V.card^4 := by
  rw [move]
  apply (sum_le_sum (s:=V) (fun a _ => sum_le_sum (s:=V) (fun b _ =>
    sum_le_sum (s:=V) (fun c _ => sum_le_sum (s:=V) (fun d _ =>
      estimate hc hp ho a b c d))))).trans
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have ht : (∑ a∈V, ∑ b∈V, ∑ c∈V, ∑ d∈V, (tie a b*tie c d+tie a c*tie b d+tie a d*tie b c)) =
      (V.card:ℝ)*(3*V.card) := by
    rw [sum_congr rfl (fun a ha => triple ha),sum_const,nsmul_eq_mul]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
  have hh := mul_le_mul_of_nonneg_left (show (p:ℝ)≤(V.card:ℝ)^2 by exact_mod_cast hv)
    (show 0≤3*(p:ℝ)*V.card^2 by positivity)
  linarith only [hh,ht,congrArg (fun t : ℝ => (p:ℝ)^2*t) ht]

lemma cauchy {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ a∈S, f a)^2≤S.card*∑ a∈S, (f a)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

end FourSquareRefinement.Moment
