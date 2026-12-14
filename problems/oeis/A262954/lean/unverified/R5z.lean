import R5y
open OMA.S_oeis_a262954
namespace A262954
namespace RootMoment
open Finset Sift SplitSieve
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P₀ Q U L d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}
open Shield (weight weight_nonneg weight_total weighted_major)

def coef : ℕ → ℝ
  | 0 => 1
  | k+1 => C (2*k) * (coef k + 1)

theorem coef_pos (k : ℕ) : 0 < coef k := by
  induction k with
  | zero => norm_num [coef]
  | succ k ih => rw [coef]; exact mul_pos (C_pos _) (by positivity)

theorem raise_step (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (k : ℕ) :
    z*coef (k+1)*x^(k+1) + C (2*k)*y*(z*coef k*x^k + z*y^k) ≤
      z*coef (k+1)*(y+x)^(k+1) := by
  have hc := C_pos (2*k)
  have hf := coef_pos k
  have h₁ : x^k ≤ (y+x)^k := pow_le_pow_left₀ hx (le_add_of_nonneg_left hy) _
  have h₂ : y^k ≤ (y+x)^k := pow_le_pow_left₀ hy (le_add_of_nonneg_right hx) _
  rw [coef,pow_succ,pow_succ (y+x)]
  calc
    _ ≤ z*(C (2*k)*(coef k+1))*((y+x)^k*x) +
          C (2*k)*y*(z*coef k*(y+x)^k + z*(y+x)^k) := by gcongr
    _ = _ := by ring

theorem Grid.down (hg : Grid Q U (2*(k+1))) (hp : 0 < Q) : Grid Q U (2*k) :=
  ⟨hg.pos,(Nat.pow_le_pow_right hp (by omega : 2*k ≤ 2*(k+1))).trans hg.large⟩

theorem moment_le (hg : Grid Q U (2*k)) (hs : S ⊆ primes Q) :
    moment U k S ≤ overall U * coef k * (variance S)^k := by
  induction k generalizing S with
  | zero => simp [moment_zero hg.pos,coef]
  | succ k ih =>
    induction S using Finset.induction_on with
    | empty =>
      rw [moment_empty]
      exact mul_nonneg (mul_nonneg (overall_nn _) (coef_pos _).le)
        (pow_nonneg (var_nn _) _)
    | @insert p S he ihS =>
      obtain ⟨hp,ht⟩ := insert_subset_iff.mp hs
      have hq := (mem_primes.mp hp).1.pos.trans_le (mem_primes.mp hp).2.2
      have h₁ := ih (hg.down hq) ht
      rw [show variance (insert p S) = entry p + variance S from sum_insert he]
      exact (moment_add hg hp ht he).trans ((add_le_add (ihS ht) (mul_le_mul_of_nonneg_left
        (add_le_add h₁ le_rfl) (mul_nonneg (C_pos _).le (entry_nn _)))).trans
          (raise_step (var_nn _) (entry_nn _) (overall_nn _) k))

theorem major (hg : Grid Q U (2*k)) (hs : S ⊆ primes Q) :
    ∑ n ∈ range U, drift S n ^ (2*k) ≤ 64*U*coef k*(variance S)^k := by
  have hl := Nat.factorial_pos U
  have ht := weighted_major hg.pos hl (show points U=16*U*U.factorial from rfl)
    (fun n => drift S n ^ (2*k)) (fun _ => (even_two_mul k).pow_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (U.factorial:ℝ)^2)
  apply (ht.trans (mul_le_mul_of_nonneg_left (moment_le hg hs) (by norm_num))).trans
  unfold overall points
  push_cast
  exact le_of_eq (by ring)


theorem entry_shift (hi : 0 < i) :
    entry (i+1) ≤ 1/(i:ℝ)-1/((i+1:ℕ):ℝ) := by
  have ht : 0 < (i:ℝ) := by exact_mod_cast hi
  unfold entry
  push_cast
  field_simp
  linarith

theorem var_max (hp : 0 < P₀) (hs : S ⊆ Ioc P₀ Q) : variance S ≤ 1/(P₀:ℝ) := by
  rcases le_total P₀ Q with hl|hl
  · apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => entry_nn _)).trans
    rw [show ∑ i ∈ Ioc P₀ Q, entry i = ∑ i ∈ Ico P₀ Q, entry (i+1) by
      exact (sum_bij (fun i _ => i+1) (fun i hi => by simp at *; omega)
        (fun i _ j _ h => Nat.succ.inj h) (fun i hi => ⟨i-1,by simp at *; omega,by simp at *; omega⟩)
        (fun _ _ => rfl)).symm]
    apply (sum_le_sum fun i hi => entry_shift (hp.trans_le (mem_Ico.mp hi).1)).trans
    let f : ℕ → ℝ := fun i => -(1/(i:ℝ))
    have hu := sum_Ico_sub f hl
    simp only [f,sub_neg_eq_add,neg_add_eq_sub] at hu
    rw [hu]
    exact sub_le_self _ (by positivity)
  have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
    have := mem_Ioc.mp (hs hi); omega
  rw [variance,he,sum_empty]
  positivity

def price (k : ℕ) := 64*coef k*100000^(2*k)

theorem price_pos (k : ℕ) : 0 < price k := by
  unfold price
  have := coef_pos k
  positivity

theorem rare (hg : Grid Q U (2*k)) (hp : 0 < P₀) (hs : S ⊆ pool P₀ Q)
    (ht : T ⊆ range U) (he : ∀ n ∈ T, 0.00001 ≤ drift S n) :
    T.card * (P₀:ℝ)^k ≤ price k * U := by
  have h₁ : S ⊆ primes Q := by
    rw [Uniform.pool_sdiff] at hs; exact hs.trans sdiff_subset
  have h₂ : S ⊆ Ioc P₀ Q := by
    intro p h
    obtain ⟨_,_,ha,hb⟩ := mem_pool.mp (hs h)
    exact mem_Ioc.mpr ⟨hb,ha⟩
  have hl : ∑ _n ∈ T, (0.00001:ℝ)^(2*k) ≤ ∑ n ∈ range U, drift S n^(2*k) := by
    apply (sum_le_sum fun n hn => pow_le_pow_left₀ (by norm_num) (he n hn) (2*k)).trans
    exact sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => (even_two_mul k).pow_nonneg _
  have ha := (hl.trans (major hg h₁)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (var_nn _) (var_max hp h₂) k)
    (mul_nonneg (by positivity) (coef_pos _).le))
  rw [sum_const,nsmul_eq_mul,div_pow,one_pow,← mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity)] at ha
  rw [show (0.00001:ℝ) = 1/100000 by norm_num,div_pow,one_pow,
    ← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ha
  exact ha.trans_eq (by unfold price; ring)

end
end RootMoment



end A262954
