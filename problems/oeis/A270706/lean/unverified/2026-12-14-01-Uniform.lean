import Avoid
namespace A270706.Fourier
open Finset Real Filter Fine
open A270706.Moment (depth magnify magnify_ge level order order_id order_even piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

open Smooth
lemma save {u d K : ℝ} (hu : 12000 ≤ u) (hd : 0 < d) (hK : 0 < K)
    (hl : 1+log (6*d) ≤ u^6) {A : ℝ} (ha : A ≤ u) :
    960^2 * (4*(K*u^5*(1+log (6*d)+K*u^5*(A/K))) * (8*(6*d)^2)) * K ≤
      (2200000000*d^2*u^5)*(K*u^3)^2 := by
  have h : 0 < u := by linarith
  have h1 : K*u^5*(A/K) ≤ u^6 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ha hK.le) (by positivity))
    field_simp
    exact le_of_eq (by ring)
  calc
    _ ≤ 960^2 * (4*(K*u^5*(u^6+u^6)) * (8*(6*d)^2)) * K := by gcongr
    _ ≤ _ := by
      ring_nf
      gcongr
      norm_num

lemma principal {u K A P U V : ℝ} (hu : 12000 ≤ u) (hK : 1 ≤ K)
    (ha : 1/2 ≤ A) (hp : P ≤ u) (hh : 1/(4*u) ≤ U) (hv : V ≤ K*u^2) :
    K*u^3 + (1+3*(V+1) + 3840*K*P) ≤ K*u^5*(A*U) := by
  have h : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hj : K*u^5*(1/2*(1/(4*u))) = K*u^4/8 := by field_simp;ring
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul ha hh (by positivity) (by linarith)) (by positivity))
  rw [hj]
  have h1 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (n := 3) h)
  have h2 : K*u^2 ≤ K*u^3 := by gcongr; norm_num
  have h3 : K*P ≤ K*u^3 := (mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ K)).trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide)) (by linarith))
  have h4 := mul_le_mul_of_nonneg_left hu (show 0 ≤ K*u^3 by positivity)
  have h5 := mul_le_mul_of_nonneg_left hu (show 0 ≤ K*u^2 by positivity)
  have h6 : K*P*12000 ≤ K*u^3 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (by linarith : 0 ≤ K)) (by norm_num : (0:ℝ) ≤ 12000)).trans
    apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K*u)).trans
    exact le_trans (le_of_eq (by ring : K*u*u = K*u^2)) h2
  linarith

lemma log_cost {u D a : ℕ} (hu : 12000 ≤ u) (ha : a+1 ≤ u)
    (hd : 0 < D) (h : D^2 ≤ 2*u^a) :
    1+log (6*D:ℝ) ≤ (u:ℝ)^6 := by
  have hu' : 12000 ≤ (u:ℝ) := by exact_mod_cast hu
  have ht : 6*D ≤ u^(a+1) := by
    rw [pow_succ]
    have hh := Nat.le_self_pow (by decide : 2 ≠ 0) D
    nlinarith [Nat.mul_le_mul_left (u^a) hu]
  have hv := log_le_log (by positivity : (0:ℝ) < 6*D)
    (show (6:ℝ)*D ≤ (u:ℝ)^(a+1) by exact_mod_cast ht)
  rw [Real.log_pow] at hv
  have ha' : ((a+1:ℕ):ℝ) ≤ u := by exact_mod_cast ha
  have hu1 : (1:ℝ) ≤ u := by linarith
  have hl := mul_le_mul ha' (Real.log_le_sub_one_of_pos (show (0:ℝ) < u by linarith))
    (Real.log_nonneg hu1) (by positivity)
  nlinarith [pow_le_pow_right₀ hu1 (by decide : 2 ≤ 6)]


lemma setup_window {m X : ℕ} (hm : 12000 ≤ m) (h : 128*X^4 ≤ m) (hX : 0 < X) :
    X ≤ boundD m ∧ (boundD m)^2 ≤ 2*m ∧
    ∀ n, 3*m ≤ 4*n → n < m → window n X (boundD m) ∧ 3*X^4 ≤ n := by
  obtain ⟨hl,hu⟩ := boundD_sq hm
  have hD : 0 < boundD m := by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh] at hl;omega
  have h2 := (G_le hX).trans h
  have h3 : X^2 ≤ X^4 := Nat.pow_le_pow_right hX (by decide)
  refine ⟨?_,by omega,?_⟩
  · nlinarith
  intro n hn hn'
  exact ⟨⟨hD,by omega,by omega⟩,by omega⟩

theorem count_window {E : Finset ℕ} {u K m b : ℕ} (hu : 12000 ≤ u) (hb : b+1 ≤ u)
    (hk : 2 ≤ K) (ht : (tauMax (K*u^5):ℝ) ≤ u) (hw : penalty K ≤ u)
    (hm : 128*(K*u^5)^4 ≤ m) (hm' : m ≤ u^b) (hL : 10*(u^3)^6 ≤ K*u^5)
    (hw' : ∀ n ∈ E, 3*m ≤ 4*n ∧ n < m) (hf : ∀ n ∈ E, ¬DoubleRep n)
    (he : ∀ n ∈ E, 1/(4*(u:ℝ)) ≤ ∑ q ∈ Icc 1 K, coeffMean n q) :
    E.card*K ≤ 4400000000*m*u^5 := by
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
  have hD' : D^2 ≤ 2*u^b := hD.trans (by omega)
  have hh (n) (hn : n ∈ E) := ha n (hw' n hn).1 (hw' n hn).2
  have hwt := weight_interval hd
  have hl (n) (hn : n ∈ E) :
      (K:ℝ)*u^3 + debit (K*u^5) (u^3) K ≤
        (K*u^5:ℕ)*lead D (Icc 1 K) n := by
    have hv : ((K*u^5/u^3:ℕ):ℝ) ≤ K*(u:ℝ)^2 := by
      rw [show K*u^5 = K*u^2*u^3 by ring, Nat.mul_div_cancel _ (by positivity),Nat.cast_mul,Nat.cast_pow]
    rw [debit,Smooth.loss,lead,Nat.cast_mul,Nat.cast_pow]
    exact principal hu1 (by exact_mod_cast hk0) hwt.1 hw (he n hn) hv
  have hi := exceptional (D := D) (E := E) (fun n hn => (hh n hn).1)
    (fun n hn => (hh n hn).2) hL (by positivity) hx (by omega : 0 < K)
    (Subset.refl (Icc 1 K)) (Subset.refl _) hk (hX.trans hx)
    hf (by positivity : 0 < (K:ℝ)*u^3) hl
  have hj := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (K:ℝ))
  rw [cost,Smooth.budget,Nat.cast_mul,Nat.cast_pow] at hj
  have hk' := hj.trans (save hu1 (by positivity) (by positivity) (log_cost hu hb hd hD') ht)
  rw [mul_right_comm (E.card:ℝ)] at hk'
  have hr' : (E.card:ℝ) * K ≤ 2200000000*(D:ℝ)^2*u^5 :=
    le_of_mul_le_mul_right hk' (by positivity)
  have hb' : E.card*K ≤ 2200000000*D^2*u^5 := by exact_mod_cast hr'
  exact hb'.trans (Nat.mul_le_mul_right _ (by change D^2 ≤ 2*m at hD; omega))

end
end A270706.Fourier
