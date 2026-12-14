import D51
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def fresh (u : ZMod P → ℝ) (f : Fin r → ZMod P) :=
  if Function.Injective f then multi u f else 0

theorem extend_sum (u : ZMod P → ℝ) (r : ℕ) :
    (∑ f : Fin (r+1) → ZMod P, fresh u f) =
    ∑ f : Fin r → ZMod P, fresh u f * ∑ z ∈ univ \ univ.image f, u z := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => ZMod P)
  rw [← e.sum_comp (fresh u),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro f _
  rw [show (univ \ univ.image f) = univ.filter (fun z => z ∉ Set.range f) by
    ext z; simp [Set.mem_range],sum_filter,mul_sum]
  apply sum_congr rfl
  intro z _
  change fresh u (Fin.cons z f) = _
  by_cases hf : Function.Injective f <;> by_cases hz : z ∈ Set.range f <;>
    simp [fresh,Fin.cons_injective_iff,hf,hz,multi,Fin.prod_univ_succ,mul_comm]

theorem distinct_mass {u : ZMod P → ℝ} (hu : ∀ z, 0 ≤ u z)
    {ε : ℝ} (he : 0 < ε) (hw : 2*ε ≤ ∑ z, u z)
    (hs : ∀ z, (r:ℝ)*u z ≤ ε) : ε^r ≤ ∑ f : Fin r → ZMod P, fresh u f := by
  induction r with
  | zero =>
    have h (f : Fin 0 → ZMod P) : fresh u f = 1 := by
      simp [fresh,multi,Function.Injective]
    simp [h]
  | succ r ih =>
    have hl (z) : (r:ℝ)*u z ≤ ε := by
      have := hs z
      rw [Nat.cast_add_one] at this
      linarith [hu z]
    rw [extend_sum,pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih hl) he.le).trans
    rw [sum_mul]
    apply sum_le_sum
    intro f _
    have hf : 0 ≤ fresh u f := by
      rw [fresh,multi]
      split
      · exact prod_nonneg fun _ _ => hu _
      · exact le_rfl
    apply mul_le_mul_of_nonneg_left _ hf
    have ht : ∑ z ∈ univ.image f, u z ≤ ε := by
      have hh := sum_le_sum (s := univ.image f) fun z _ => hs z
      rw [← mul_sum,sum_const,nsmul_eq_mul] at hh
      have hc : (univ.image f).card ≤ r+1 :=
        card_image_le.trans (by simp)
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(r+1:ℕ) by positivity)
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he.le)
    rw [sum_sdiff_eq_sub (subset_univ _)]
    linarith

end

end A239428.Spectrum
