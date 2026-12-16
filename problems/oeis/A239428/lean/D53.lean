import D52
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


omit [NeZero P] in
theorem permuted (w : ZMod P → ℝ) (f : Fin r → ZMod P) (σ : Equiv.Perm (Fin r)) :
    mass w f (f ∘ σ) = (multi w f)^2 := by
  have he : freq (f ∘ σ) = freq f := Equiv.sum_comp σ f
  have hh : multi w (f ∘ σ) = multi w f := Equiv.prod_comp σ (fun i => w (f i))
  rw [mass,if_pos he,hh,sq]

theorem orbit {u w : ZMod P → ℝ} (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, 0 ≤ u z)
    (hle : ∀ z, u z ≤ w z ^ 2) (f : Fin r → ZMod P) :
    (r.factorial:ℝ)*fresh u f ≤ ∑ g, mass w f g := by
  have hn (g : Fin r → ZMod P) : 0 ≤ mass w f g := by
    have hm (j : Fin r → ZMod P) : 0 ≤ multi w j := prod_nonneg fun _ _ => hw _
    rw [mass]
    split
    · exact mul_nonneg (hm _) (hm _)
    · exact le_rfl
  rw [fresh]
  split
  · rename_i hf
    let G := fun σ : Equiv.Perm (Fin r) => f ∘ σ
    have hg : Function.Injective G := by
      intro σ τ he
      apply Equiv.ext
      intro i
      exact hf (congrFun he i)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image G))
      (fun i _ _ => hn i))
    rw [sum_image hg.injOn]
    have ht : multi u f ≤ multi w f ^ 2 := by
      rw [multi,multi,← prod_pow]
      exact prod_le_prod (fun _ _ => hu _) fun _ _ => hle _
    simp only [G,permuted,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  · rw [mul_zero]
    exact sum_nonneg fun g _ => hn g

theorem lower_moment {w u : ZMod P → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, 0 ≤ u z) (hle : ∀ z, u z ≤ w z ^ 2)
    {ε : ℝ} (he : 0 < ε) (hm : 2*ε ≤ ∑ z, u z)
    (hs : ∀ z, (r:ℝ)*u z ≤ ε) :
    (P:ℝ)*(r.factorial*ε^r) ≤
      ∑ t : ZMod P, ‖synth (fun z => (w z:ℂ)) t‖^(2*r) := by
  rw [moment_identity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (distinct_mass hu he hm hs) (by positivity :
    (0:ℝ) ≤ r.factorial)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  exact fun f _ => orbit hw hu hle f

end

end A239428.Spectrum
