import HighDiag5
namespace FourSquareRefinement.High
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}

lemma expend {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ) {A B : ℝ} (ha : 0≤A) (hf : ∀ i, f i≤B) (hs : ∀ i∉S, f i≤A) :
    (∑ i, f i) ≤ Fintype.card ι*A+S.card*B := by
  have hu : (∑ i, f i) ≤ ∑ i, (A+(if i∈S then B else 0)) := by
    apply sum_le_sum
    intro i _
    split
    · exact (hf i).trans (le_add_of_nonneg_left ha)
    next h => simpa using hs i h
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_filter,
    filter_mem_eq_inter,univ_inter] using hu

lemma expand_power (V : Finset F) (n : ℕ) :
    (∑ x : F, win V x^n) = ∑ a : Fin n → V, ∑ x : F, ∏ j, χ (x+(a j:F)) := by
  rw [sum_comm (s:=(univ : Finset (Fin n → V)))]
  apply sum_congr rfl
  intro x _
  have he := Fintype.prod_sum (κ:=fun _ : Fin n => ↥V) (fun _ v => χ (x+(v:F)))
  rw [prod_const,card_univ,Fintype.card_fin] at he
  have hv : (∑ v : V, χ (x+(v:F)))=win V x := by
    exact V.sum_attach (fun v => χ (x+v))
  rw [hv] at he
  exact he

lemma crude {n : ℕ} (hc : Fintype.card F=p^2) (a : Fin n → F) :
    (∑ x : F, ∏ j, χ (x+a j))≤(p:ℝ)^2 := by
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · simp [hc]
  intro x _
  rw [← chi_prod]
  exact (le_abs_self _).trans (Moment.abs_le _)

end FourSquareRefinement.High
