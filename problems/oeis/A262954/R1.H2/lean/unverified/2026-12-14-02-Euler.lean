import Prime
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

def euler (f : ℕ → ℕ → ℤ) (m : ℕ) : ℤ :=
  ∏ p ∈ m.primeFactors, f p (m.factorization p)

theorem peel (f : ℕ → ℕ → ℤ) (hp : p.Prime) (hd : p ∣ m) (hn : m ≠ 0) :
    euler f m = f p (m.factorization p) * euler f (m / p^m.factorization p) := by
  have he : (m / p^m.factorization p).primeFactors = m.primeFactors.erase p := by
    rw [← Nat.support_factorization, Nat.factorization_ordCompl,
      Finsupp.support_erase, Nat.support_factorization]
  unfold euler
  rw [← mul_prod_erase _ _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩), he]
  congr 1
  exact prod_congr rfl fun q hq => by
    rw [Nat.factorization_ordCompl,Finsupp.erase_ne (mem_erase.mp hq).1]

theorem shorter (hp : p.Prime) (hd : p ∣ m) (hn : m ≠ 0) :
    m / p^m.factorization p < m := by
  apply Nat.div_lt_self (Nat.pos_of_ne_zero hn)
  exact one_lt_pow₀ hp.one_lt (by
    rw [Ne, Nat.factorization_eq_zero_iff]
    tauto)

theorem split_power {f : ℕ → ℤ} {s : ℤ} (hp : 0 < p) (hd : ¬ p ∣ m)
    (hs : s^2=1)
    (hr : ∀ j : ℕ, f (p*(p^j*m)) + (if p ∣ p^j*m then f (p^j*m/p) else 0) =
      2*s*f (p^j*m)) (j : ℕ) :
    f (p^j*m) = (j+1 : ℤ)*s^j*f m := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := hr 0
    simp only [pow_zero,one_mul,if_neg hd,add_zero] at h
    rw [pow_one,h]
    push_cast
    ring
  | more j h₁ h₂ =>
    have h := hr (j+1)
    rw [if_pos (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _),
      pow_succ' p j, mul_assoc p (p^j),Nat.mul_div_cancel_left _ hp,
      ← mul_assoc p (p^j), ← pow_succ' p j, ← mul_assoc,← pow_succ',h₁,h₂] at h
    rw [pow_add s j 2,hs]
    rw [pow_succ s] at h
    push_cast at h ⊢
    linear_combination h + 2*(j+2)*s^j*f m*hs

def pairWeight (s : ℤ) (j : ℕ) : ℤ := if j%2=0 then s^(j/2) else 0

theorem pair_power {f : ℕ → ℤ} {s : ℤ} {Good : ℕ → Prop}
    (hp : 0 < p) (hd : ¬ p ∣ m)
    (hr : ∀ t : ℕ, Good (p*t) → f (p*t) = if p ∣ t then s*f (t/p) else 0)
    (hh : ∀ t, Good (p*(p*t)) → Good t)
    (j : ℕ) (hg : Good (p^j*m)) :
    f (p^j*m) = pairWeight s j * f m := by
  induction j using Nat.twoStepInduction with
  | zero => simp [pairWeight]
  | one =>
    rw [pow_one] at hg ⊢
    rw [hr _ hg,if_neg hd]
    simp [pairWeight]
  | more j h₁ _ =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at hg ⊢
    rw [hr _ hg,if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ hp,h₁ (hh _ hg)]
    unfold pairWeight
    rw [show (j+2)%2=j%2 by omega,show (j+2)/2=j/2+1 by omega,pow_succ]
    split <;> ring

end A262954.Twist
