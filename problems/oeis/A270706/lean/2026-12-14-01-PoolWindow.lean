import Sparse
namespace A270706.Average
open Finset Real Filter Smooth Fine Fourier
noncomputable section
set_option exponentiation.threshold 5000

lemma profit {u d K : ℝ} (hu : 12000 ≤ u) (hd : 0 < d) (hK : 0 < K)
    (hl : 1+log (6*d) ≤ u) {A : ℝ} (ha0 : 0 ≤ A) (ha : A ≤ u) :
    1920^2 * (4*(K*u^5*((1+K*u^5/K)*(A*(1+log (6*d))))) * (8*(6*d)^2)) * K ≤
      (10000000000*d^2*u^6)*(K*u^3)^2 := by
  have h : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have he : 1+K*u^5/K ≤ 2*u^5 := by
    rw [mul_comm K,mul_div_cancel_right₀ _ hK.ne']
    linarith [one_le_pow₀ (n:=5) h]
  have hh : A*(1+log (6*d)) ≤ u*u :=
    (mul_le_mul_of_nonneg_left hl ha0).trans (mul_le_mul_of_nonneg_right ha hu0.le)
  apply le_trans (b:=1920^2 * (4*(K*u^5*((2*u^5)*(u*u))) * (8*(6*d)^2)) * K)
  · have h2 := (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+K*u^5/K)).trans
      (mul_le_mul_of_nonneg_right he (by positivity))
    gcongr
  · ring_nf;gcongr;norm_num

theorem window_count {E : Finset ℕ} {u K m : ℕ} (hu : 12000 ≤ u)
    (hk : 2 ≤ K) (ht : penalty (6*boundD m) ≤ u) (hw : penalty K ≤ u)
    (hm : 128*(K*u^5)^4 ≤ m) (hm' : 1+log (6*(boundD m:ℝ)) ≤ u) (hL : 10*(u^3)^6 ≤ K*u^5)
    (hw' : ∀ n ∈ E, 3*m ≤ 4*n ∧ n < m) (hf : ∀ n ∈ E, (score n:ℝ) ≤ (K:ℝ)*u^3)
    (he : ∀ n ∈ E, 1/(4*(u:ℝ)) ≤ ∑ q ∈ Icc 1 K, coeffMean n q) :
    E.card*K ≤ 20000000000*m*u^6 := by
  let D := boundD m
  have hu0 : 0 < u := by omega
  have hu1 : 12000 ≤ (u:ℝ) := by exact_mod_cast hu
  have hk0 : 1 ≤ K := by omega
  have hX : K ≤ K*u^5 := Nat.le_mul_of_pos_right _ (pow_pos hu0 _)
  have hXu : u ≤ K*u^5 := (Nat.le_self_pow (by decide) u).trans (Nat.le_mul_of_pos_left _ hk0)
  have hm0 : 12000 ≤ m := (hu.trans hXu).trans ((Nat.le_self_pow (by decide) _).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans hm))
  obtain ⟨hx,hD,ha⟩ := setup_window hm0 hm (by omega)
  have hd : 0 < D := by unfold D;omega
  have hh (n) (hn : n ∈ E) := ha n (hw' n hn).1 (hw' n hn).2
  have hwt := weight_interval hd
  have hl (n) (hn : n ∈ E) :
      (K:ℝ)*u^3 + debit (K*u^5) (u^3) K ≤
        (K*u^5:ℕ)*lead D (Icc 1 K) n := by
    have hv : ((K*u^5/u^3:ℕ):ℝ) ≤ K*(u:ℝ)^2 := by
      rw [show K*u^5 = K*u^2*u^3 by ring, Nat.mul_div_cancel _ (by positivity),Nat.cast_mul,Nat.cast_pow]
    rw [debit,Smooth.loss,lead,Nat.cast_mul,Nat.cast_pow]
    exact principal hu1 (by exact_mod_cast hk0) hwt.1 hw (he n hn) hv
  have hi := sparse (D := D) (E := E) (fun n hn => (hh n hn).1)
    (fun n hn => (hh n hn).2) hL (by positivity) hx (by omega : 0 < K)
    (Subset.refl (Icc 1 K)) (Subset.refl _) hk (hX.trans hx)
    (by positivity : 0 < (K:ℝ)*u^3) hf hl
  have hj := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (K:ℝ))
  rw [volume,pool,Nat.cast_mul,Nat.cast_pow] at hj
  have hk' := hj.trans (profit hu1 (by positivity) (by positivity) (by change 1+log (6*(D:ℝ)) ≤ u at hm';exact hm') (penalty_pos (show 2 ≤ 6*D by omega)).le ht)
  rw [mul_right_comm (E.card:ℝ)] at hk'
  have hr' : (E.card:ℝ) * K ≤ 10000000000*(D:ℝ)^2*u^6 :=
    le_of_mul_le_mul_right hk' (by positivity)
  have hb' : E.card*K ≤ 10000000000*D^2*u^6 := by exact_mod_cast hr'
  exact hb'.trans (Nat.mul_le_mul_right _ (by change D^2 ≤ 2*m at hD; omega))

end
end A270706.Average
