import TestE
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

variable {K : Type*} [Field K] (φ : GaussianInt →+* K)

theorem multiplicity_mod (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hs : ∀ h < m, SmallAt n d P h) (hz : φ c ≠ 0) :
    (X - C (φ (star c) / φ c)) ^ m ∣ (P.map φ) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro i hi
  rw [taylor_coeff,← hasse_map]
  exact vanishes_mod φ hc hn ((hs i hi).deriv hd (by omega)) hz

open OMA.S_oeis_a274721

theorem from_reductions (ht : (2:K) ≠ 0) (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d m P Q, Small n d P ∧ Small n m Q ∧ φ (P.coeff d) ≠ 0 ∧
      ∀ x : K, (P.map φ).eval x ≠ 0 ∨ (Q.map φ).eval x ≠ 0) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,m,P,Q,hp,hq,htop,red⟩ := cover n (exception_large e)
  have h := survives φ hc ht hn hp htop
  exact (red _).elim (· (vanishes_mod φ hc hn hp h)) (· (vanishes_mod φ hc hn hq h))

theorem from_mod_deriv (ht : (2:K) ≠ 0) (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P, 1 ≤ d ∧ Small n d P ∧ SmallAt n d P 1 ∧ φ (P.coeff d) ≠ 0 ∧
      IsCoprime (P.map φ) (derivative (P.map φ))) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  apply from_reductions φ ht
  intro n hn
  obtain ⟨d,P,hd,hp,ha,htop,cop⟩ := cover n hn
  refine ⟨d,d-1,P,derivative P,hp,ordinary_deriv ha hp.1 hd,htop,?_⟩
  rw [← hasseDeriv_one,hasse_map,hasseDeriv_one]
  exact fun x => (cop.map (evalRingHom x)).ne_zero_or_ne_zero

theorem from_mod17 (cover : ∀ n : ℕ, 105000000 < n → ∀ x : ZMod 17, x ≠ 0 →
    ∃ d P, Small n d P ∧ (P.map mod17).eval x ≠ 0) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨h₁,h₂⟩ := char17 (K := ZMod 17) mod17 hc
  obtain ⟨d,P,hp,h⟩ := cover n (exception_large e) _ (div_ne_zero h₂ h₁)
  exact h (vanishes_mod (K := ZMod 17) mod17 hc hn hp h₁)

end
end OMA.A274721.Interpolation.SmallPoly
