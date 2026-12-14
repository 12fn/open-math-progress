import Diff
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem moment_step (hg : Grid Q U (2*(k+1))) (hs : S ⊆ primesTo Q) :
    moment U (k+1) S ≤ ∑ p ∈ S, (2*k+1:ℝ)*16*entry p*(moment U k S + moment U k (S.erase p)) := by
  apply le_trans _ (sum_le_sum (fun p hp => erase_step hg hp hs))
  rw [sum_comm]
  apply le_of_eq
  unfold moment
  apply sum_congr rfl
  intro n _
  rw [← mul_sum,← mul_sum,show 2*(k+1)=2*k+1+1 by omega,pow_succ]
  rfl

theorem moment_le (hg : Grid Q U (2*k)) (hs : S ⊆ primesTo Q) (hk : k ≤ B)
    (ht : S ⊆ Ioc P Q) (hp : 0<P) (hq : 0<Q) :
    moment U k S ≤ overall U * (64*B/(P:ℝ))^k := by
  induction k generalizing S with
  | zero => simp [moment,all_weight hg.pos]
  | succ k ih =>
    have h' := hg.down hq
    have hB := ih h' hs (by omega) ht
    have hB' (p : ℕ) := ih h' ((erase_subset p S).trans hs) (by omega)
      ((erase_subset p S).trans ht)
    have hz := overall_nn U
    have hl : 2*(k:ℝ)+1 ≤ 2*B := by exact_mod_cast (by omega : 2*k+1 ≤ 2*B)
    let A := overall U * (64*B/(P:ℝ))^k
    have ha : 0 ≤ A := by unfold A; positivity
    apply (moment_step hg hs).trans
    calc
      _ ≤ ∑ p ∈ S, ((2*B:ℝ)*16*(A+A))*entry p := by
        apply sum_le_sum
        intro p _
        have hv := entry_nn p
        apply (mul_le_mul_of_nonneg_left (add_le_add hB (hB' p)) (by positivity :
          0 ≤ (2*k+1:ℝ)*16*entry p)).trans
        change (2*k+1:ℝ)*16*entry p*(A+A) ≤ _
        rw [mul_right_comm _ (entry p)]
        gcongr
      _ ≤ ((2*B:ℝ)*16*(A+A))*(1/P) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (var_max hp ht) (by positivity)
      _ = _ := by unfold A; ring

theorem major (hg : Grid Q U (2*k)) (hs : S ⊆ primesTo Q) (hk : k ≤ B)
    (ht : S ⊆ Ioc P Q) (hp : 0<P) (hq : 0<Q) :
    ∑ n ∈ range U, drift S n ^ (2*k) ≤ 64*U*(64*B/(P:ℝ))^k := by
  have hl := Nat.factorial_pos U
  have ht' := weighted_major hg.pos hl (show points U=16*U*U.factorial from rfl)
    (fun n => drift S n ^ (2*k)) (fun _ => (even_two_mul k).pow_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (U.factorial:ℝ)^2)
  apply (ht'.trans (mul_le_mul_of_nonneg_left (moment_le hg hs hk ht hp hq) (by norm_num))).trans
  unfold overall points
  push_cast
  exact le_of_eq (by ring)

theorem count_bad (hg : Grid Q U (2*k)) (hs : S ⊆ primesTo Q) (hk : k ≤ B)
    (ht : S ⊆ Ioc P Q) (hp : 0<P) (hq : 0<Q) (hb : 0<B)
    (hf : T ⊆ range U) (hd : ∀ n ∈ T, 1/(B:ℝ) ≤ |drift S n|) :
    P^k*T.card ≤ 64*U*(64*B^3)^k := by
  have hl : (T.card:ℝ)*(1/B:ℝ)^(2*k) ≤ ∑ n ∈ range U, drift S n ^ (2*k) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hf fun i _ _ => (even_two_mul k).pow_nonneg (drift S i))
    exact sum_le_sum fun n h => by
      rw [← (even_two_mul k).pow_abs (drift S n)]
      exact pow_le_pow_left₀ (by positivity) (hd n h) _
  have he := mul_le_mul_of_nonneg_left (hl.trans (major hg hs hk ht hp hq))
    (show (0:ℝ) ≤ ((P:ℝ)*B^2)^k by positivity)
  have hh : (P:ℝ)^k*T.card ≤ 64*U*(64*(B:ℝ)^3)^k := by
    convert he using 1
    · rfl
    · rw [mul_pow,← pow_mul (B:ℝ),one_div,inv_pow]
      field_simp
    · rw [mul_pow,div_pow,mul_pow,mul_pow]
      field_simp
      <;> ring
  exact_mod_cast hh
end
end A262954.Typical
