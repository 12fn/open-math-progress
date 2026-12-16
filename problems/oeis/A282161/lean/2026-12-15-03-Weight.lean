import Band
namespace A282161.Brun
open Finset

structure Rule where
  bad : ℕ → Finset ℕ
  size : ∀ p, (bad p).card ≤ 4
  small : ∀ p, ∀ r ∈ bad p, r<p

def valid (p : ℕ) := p.Prime ∧ 11 ≤ p

namespace Rule
variable (f : Rule)

noncomputable def δ (p : ℕ) : ℝ := (f.bad p).card / (p:ℝ)
noncomputable def W (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1-f.δ p)
noncomputable def F (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1+2*f.δ p)

lemma nonneg (p : ℕ) : 0 ≤ f.δ p := by unfold δ; positivity

lemma half {p : ℕ} (hp : valid p) : f.δ p ≤ 1/2 := by
  have h : (11:ℝ) ≤ p := by exact_mod_cast hp.2
  have h' : ((f.bad p).card:ℝ) ≤ 4 := by exact_mod_cast f.size p
  rw [δ,div_le_div_iff₀ (by linarith : (0:ℝ)<p) (by norm_num)]
  linarith

lemma weight_pos {S : Finset ℕ} (h : ∀ p ∈ S, valid p) : 0 < f.W S :=
  prod_pos fun p hp => by linarith [f.half (h p hp)]

lemma weight_le (S : Finset ℕ) (h : ∀ p ∈ S, valid p) : f.W S ≤ 1 := by
  unfold W
  exact prod_le_one (fun p hp => by linarith [f.half (h p hp)])
    (fun p _ => by linarith [f.nonneg p])

lemma one_le (S : Finset ℕ) : 1 ≤ f.F S :=
  one_le_prod (fun p _ => by linarith [f.nonneg p])

lemma bound {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ)
    (h : ∀ p ∈ S, valid p ∧ L<p ∧ p ≤ L^2) :
    f.F S ≤ 2^192*f.W S := by
  have hs : (∑ p ∈ S, 6*f.δ p) ≤ 96 := by
    have hl := log_band hL S (fun p hp => ⟨(h p hp).1.1,(h p hp).2⟩)
    calc
      _ ≤ ∑ p ∈ S, 24*(1/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        rw [δ,← mul_div_assoc,← mul_div_assoc]
        have : ((f.bad p).card:ℝ) ≤ 4 := by exact_mod_cast f.size p
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by rw [← mul_sum];linarith
  have he : Real.exp 96 ≤ 2^192 := by
    rw [show (96:ℝ)=↑(96:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul,
        show 192=2*96 by decide,pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc
    f.F S ≤ ∏ p ∈ S, (Real.exp (6*f.δ p)*(1-f.δ p)) := by
      apply prod_le_prod
      · intro p _; linarith [f.nonneg p]
      intro p hp
      have hp' := f.half (h p hp).1
      have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (6*f.δ p))
        (by linarith : 0 ≤ 1-f.δ p)
      nlinarith [f.nonneg p]
    _ = Real.exp (∑ p ∈ S, 6*f.δ p)*f.W S := by rw [prod_mul_distrib,Real.exp_sum,W]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hs).trans he)
      (f.weight_pos (fun p hp => (h p hp).1)).le

end Rule
end A282161.Brun
