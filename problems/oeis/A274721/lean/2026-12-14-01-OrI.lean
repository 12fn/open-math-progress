import OrG
import OrH
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

theorem card_col (K : ℕ) : Fintype.card (Col K) = 2*K := by
  simp [Col,two_mul]

theorem piece_bound {A : ℂ} {E : Col K → ℕ} {err : Col K → ℂ} (s : Pick K N)
    (ha : ‖(1+A)/2‖ ≤ 1) (hb : ‖(1-A)/2‖ ≤ 1/136)
    {d : ℕ} (hd : K = 2*d) (hn : N = 2*K+23) (hc : H N ≤ (1/42:ℝ)^K * 72^K)
    (hE : ∀ r, E r ≤ N) (hi : Function.Injective E) (herr : ∀ r, ‖err r‖ ≤ (1/42:ℝ)^K) :
    ‖(pieces s E err A).det‖ ≤ (2*K).factorial *
      (Z N^(2*K+24) * (((1/42:ℝ)^K)^K * 72^(d*d))) := by
  have zp' := zp N
  by_cases hne : (pieces s E err A).det = 0
  · rw [hne,norm_zero]; positivity
  have v := Sharp.det_estimate (pieces s E err A) (fun r => Z N / W N (E r))
    (fun j => W N (idx j) * loss s j) (by
      intro r j
      rw [div_mul_eq_mul_div,le_div_iff₀ (wp (hE r)),mul_comm,← mul_assoc]
      exact entry_bound s ha hb (by omega) hc hE herr r j)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    card_col,← mul_assoc (_ / _),div_mul_eq_mul_div] at v
  refine v.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (loss_total hne hd)
    (Finset.prod_nonneg fun j _ => (loss_pos s j).le) (by positivity)) (by positivity))
  rw [div_le_iff₀ (Finset.prod_pos fun i _ => wp (hE i)),pow_add,mul_assoc,
    mul_comm (Z N ^ 24)]
  exact mul_le_mul_of_nonneg_left (wprod hn hE hi) (by positivity)

def cost (N K d : ℕ) : ℝ :=
  (N+2:ℝ)^K * ((2*K).factorial *
    (2^(K*K+24*K+12*N) * (((1/42:ℝ)^K)^K * 72^(d*d))))

theorem det_bound {A : ℂ} {E : Col K → ℕ} {err : Col K → ℂ}
    (ha : ‖(1+A)/2‖ ≤ 1) (ha' : (1+A)/2 ≠ 0) (hb : ‖(1-A)/2‖ ≤ 1/136)
    {d : ℕ} (hd : K = 2*d) (hn : N = 2*K+23) (hc : H N ≤ (1/42:ℝ)^K * 72^K)
    (hE : ∀ r, E r ≤ N) (hi : Function.Injective E) (herr : ∀ r, ‖err r‖ ≤ (1/42:ℝ)^K) :
    ‖(m0 E (fun r => A^E r + err r)).det‖ ≤ cost N K d := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(K*(K-1)) by positivity)
  rw [← det_m1 _ _ hE,expand_det _ _ _ ha' hE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun s _ => piece_bound s ha hb hd hn hc hE hi herr)).trans ?_)
  have hc' : Fintype.card (Pick K N) = (N+2)^K := by
    simp [Pick]
  have z : Z N^(2*K+24) = (2:ℝ)^(K*K+24*K+12*N)*2^(K*(K-1)) := by
    rw [show 2*K+24 = 2*(K+12) by omega,pow_mul,Z,Real.sq_sqrt (by positivity),
      ← pow_mul,← pow_add]
    congr 1
    rw [hn]
    cases K with
    | zero => norm_num
    | succ k => rw [Nat.succ_sub_one]; ring
  rw [Finset.sum_const,Finset.card_univ,hc',nsmul_eq_mul,z,cost]
  push_cast
  exact le_of_eq (by ring)

end
end OMA.A274721.Rotation
