import Tensor
namespace A270706
namespace Moment
open Finset Real
noncomputable section

def damp (p : ℕ) := 1/(p:ℝ)^(3/5:ℝ)
def rateP (p : ℕ) := 1/(p:ℝ)^(6/5:ℝ)
lemma damp_sq {p : ℕ} (hp : 0 < p) : damp p * damp p = rateP p := by
  unfold damp rateP
  rw [div_mul_div_comm,one_mul,←Real.rpow_add (by positivity),show (3/5:ℝ)+3/5=6/5 by norm_num]

lemma raised_bound {p q m : ℕ} (hp : p.Prime) (hd : q ∣ p^m) (n : ℕ) (h : q ≠ 1) :
    |raised n q| ≤ gain q * damp p := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  cases k with
  | zero => simp at h
  | succ k =>
    simpa [damp,div_eq_mul_inv] using raised_pp hp n k

lemma raised_le {p q m : ℕ} (hp : p.Prime) (hd : q ∣ p^m) (n : ℕ) :
    |raised n q| ≤ gain q := by
  by_cases h : q=1
  · rw [h,raised_one]
    norm_num [gain]
  apply (raised_bound hp hd n h).trans
  apply mul_le_of_le_one_right (gain_nonneg _)
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  exact div_le_self zero_le_one (Real.one_le_rpow hp' (by norm_num))

lemma tensor_double {s p m : ℕ} (hp : p.Prime) {u : Fin s → ℕ} (hu : u ∈ box s (p^m))
    {i j : Fin s} (hi : u i ≠ 1) (hj : u j ≠ 1) (he : i ≠ j) (n : ℕ) :
    |tensor u n| ≤ (∏ a, gain (u a))*rateP p := by
  have hd (a) := (Nat.mem_divisors.mp (mem_box.mp hu a)).1
  let t (i a : Fin s) := if i=a then damp p else 1
  have ht (i : Fin s) : ∏ a, t i a = damp p := by simp [t]
  have e : rateP p = (∏ a, t i a)*(∏ a, t j a) := by rw [ht,ht,damp_sq hp.pos]
  rw [e]
  rw [tensor,Finset.abs_prod,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro a ha
  by_cases h1 : i=a
  · subst a
    simpa [t,he.symm] using raised_bound hp (hd i) n hi
  by_cases h2 : j=a
  · subst a
    simpa [t,he] using raised_bound hp (hd j) n hj
  simpa [t,h1,h2] using raised_le hp (hd a) n

lemma tensor_single {s p m : ℕ} (hp : p.Prime) {u : Fin s → ℕ} (hu : u ∈ box s (p^m))
    (i : Fin s) (hi : u i ≠ 1) (h : ∀ j : Fin s, i ≠ j → u j = 1) :
    avg (p^m) (tensor u) = 0 := by
  have he : tensor u = fun n => raised n (u i) := by
    funext n
    rw [tensor,prod_eq_single i]
    · intro j _ hji; rw [h j hji.symm,raised_one]
    · simp
  have hd := (Nat.mem_divisors.mp (mem_box.mp hu i)).1
  have hp0 := hp.pos
  rw [he,avg_dvd (raised_cycle _) (by positivity) hd]
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  cases k with
  | zero => simp [hk] at hi
  | succ k => rw [hk]; exact raised_zero hp k

lemma local_estimate {s p m : ℕ} (hp : p.Prime) {u : Fin s → ℕ} (hu : u ∈ box s (p^m))
    (hne : u ≠ fun _ => 1) :
    |avg (p^m) (tensor u)| ≤ (∏ a, gain (u a))*rateP p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h0 := hp.pos
  by_cases h : ∀ j : Fin s, i ≠ j → u j = 1
  · rw [tensor_single hp hu i hi h,abs_zero]
    exact mul_nonneg (prod_nonneg fun _ _ => gain_nonneg _) (by unfold rateP; positivity)
  push Not at h
  obtain ⟨j,he,hj⟩ := h
  exact avg_abs (by positivity) (tensor_double hp hu hi hj he)

end
end Moment
end A270706
