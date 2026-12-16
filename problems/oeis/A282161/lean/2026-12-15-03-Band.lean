import Core
namespace A282161.Brun
open Finset

lemma powers (p : ℕ) (hp : 0<p) (k : ℕ) : p^k ∣ (p*k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    rw [Nat.mul_succ,hr,Nat.add_succ (r.succ*k) r,Nat.factorial_succ,pow_succ']
    apply Nat.mul_dvd_mul
    · rw [show r.succ*k+r+1=r.succ*(k+1) by rw [Nat.succ_eq_add_one];ring];exact dvd_mul_right _ _
    rw [← hr]
    exact ih.trans (Nat.factorial_dvd_factorial (by omega))

lemma prime_product {S : Finset ℕ} {n : ℕ} (h : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p^(n/p)) ≤ n^n := by
  have hd : (∏ p ∈ S, p^(n/p)) ∣ n.factorial := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [prod_insert hps]
      rw [Finset.forall_mem_insert] at h
      obtain ⟨hp,hs⟩ := h
      have hco : Nat.Coprime p (∏ q ∈ s, q^(n/q)) := by
        rw [hp.coprime_iff_not_dvd]
        intro hd
        obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
        exact hps (((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp
          (hp.dvd_of_dvd_pow hpq)).symm ▸ hq)
      exact (hco.pow_left _).mul_dvd_of_dvd_of_dvd
        ((powers p hp.pos _).trans (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))) (ih hs)
  exact (Nat.le_of_dvd (Nat.factorial_pos n) hd).trans (Nat.factorial_le_pow n)

lemma log_band {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ L<p ∧ p ≤ L^2) :
    (∑ p ∈ S, 1/(p:ℝ)) ≤ 4 := by
  have h₀ : (1:ℝ) < L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos h₀
  let n := L^2
  have h₁ : (0:ℝ) < (n:ℝ) := by unfold n;positivity
  have hprod : (∏ p ∈ S, (p:ℝ)^(n/p)) ≤ (n:ℝ)^n := by
    exact_mod_cast prime_product (n:=n) (fun p hp => (h p hp).1)
  have hp : ∀ p ∈ S, (0:ℝ) < p := fun p hp => by exact_mod_cast (h p hp).1.pos
  have h₂ := Real.log_le_log (prod_pos (fun p h => pow_pos (hp _ h) _)) hprod
  rw [Real.log_prod (fun p h => (pow_pos (hp _ h) _).ne'),Real.log_pow] at h₂
  have hn : Real.log n = 2*Real.log L := by unfold n; rw [Nat.cast_pow,Real.log_pow];norm_num
  rw [hn] at h₂
  apply le_of_mul_le_mul_left _ (mul_pos h₁ hlog)
  rw [mul_sum]
  calc
    _ ≤ 2*(∑ p ∈ S, Real.log ((p:ℝ)^(n/p))) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro p hps
      obtain ⟨hp',hpl,hpn⟩ := h p hps
      have h₃ : n ≤ 2*(n/p)*p := by
        have he := Nat.div_add_mod n p
        have hh := Nat.mod_lt n hp'.pos
        have h₄ := Nat.div_pos (show p ≤ n from hpn) hp'.pos
        nlinarith
      have h₄ : (n:ℝ) ≤ 2*(↑(n/p):ℝ)*p := by exact_mod_cast h₃
      have h₅ : Real.log L ≤ Real.log p :=
        Real.log_le_log (by linarith) (by exact_mod_cast hpl.le)
      rw [Real.log_pow,← mul_div_assoc,mul_one,div_le_iff₀ (hp _ hps)]
      calc
        _ ≤ 2*(↑(n/p):ℝ)*p*Real.log p := by gcongr
        _ = _ := by ring
    _ ≤ _ := by linarith
end A282161.Brun
