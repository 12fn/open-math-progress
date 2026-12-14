import Mathlib
namespace OddSomos
def P (k : ℕ) : ℤ :=
  if k < 4 then (if k = 1 then -1 else if k = 2 then -3 else -9)
  else 4*P (k-1) - 4*P (k-2) + if k%2=0 then -P (k/2) else P (k/2)
termination_by k

def testA : ℕ → ℤ
  | 0 => 0
  | i+1 => 4 * testA i - 6 + 2*(1-((i+1:ℕ):ℤ))*P (i+1)


private lemma P_odd (k : ℕ) : P k % 2 = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [P]
    by_cases hk : k < 4
    · rw [if_pos hk]
      split_ifs <;> decide
    rw [if_neg hk]
    have t := ih (k/2) (by omega)
    split <;> omega

private lemma P_even (i : ℕ) (hi : 2 ≤ i) :
    P (2*i) = 4*P (2*i-1) - 4*P (2*i-2) - P i := by
  rw [P, if_neg (by omega), if_pos (by omega), show 2*i/2=i by omega]
  ring

private lemma P_pair (i : ℕ) (hi : 2 ≤ i) :
    (P (2*i)+P i)%8 = 0 ∧ (P (2*i+1)-P i)%8 = 0 := by
  have a := P_odd (2*i-2)
  have b := P_odd (2*i-1)
  have c := P_odd (2*i)
  have e : P (2*i+1) = 4*P (2*i) - 4*P (2*i-1) + P i := by
    rw [P, if_neg (by omega), if_neg (by omega), show (2*i+1)/2 = i by omega,
      show 2*i+1-1 = 2*i by omega,show 2*i+1-2 = 2*i-1 by omega]
  have t := P_even i hi
  omega

private lemma P_prev (i : ℕ) (hi : 3 ≤ i) :
    (P (2*i-2)+P (i-1))%8 = 0 ∧ (P (2*i-1)-P (i-1))%8 = 0 := by
  have e := P_pair (i-1) (by omega)
  rw [show 2*(i-1)+1=2*i-1 by omega, show 2*(i-1)=2*i-2 by omega] at e
  exact e

private lemma P_four (i : ℕ) (hi : 3 ≤ i) : (P (4*i) - P i)%32 = 0 := by
  have a := P_prev i hi
  have b := P_prev (2*i) (by omega)
  have c := P_even i (by omega)
  have d := P_even (2*i) (by omega)
  rw [show 4*i=2*(2*i) by omega]
  omega

private lemma P_strip (i r : ℕ) (hi : 3 ≤ i) : (P (i*4^r) - P i)%32 = 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have t : i ≤ i*4^r := Nat.le_mul_of_pos_right _ (by positivity)
    have e := P_four (i*4^r) (by omega)
    rw [pow_succ,← mul_assoc,mul_comm _ 4]
    omega

private lemma A_three (h : ℕ) (hh : 3 ≤ h) :
    testA h = 64*testA (h-3) - 126 + 2*(1-(h:ℤ))*P h +
      8*(2-(h:ℤ))*P (h-1) + 32*(3-(h:ℤ))*P (h-2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [add_comm 3 k]
  simp only [show k+3 = (k+1)+1+1 by omega, testA, Nat.add_sub_cancel,
    show k+1+1+1-3=k by omega, show k+1+1+1-2=k+1 by omega]
  push_cast
  ring

theorem strip_four (i r : ℕ) (hi : 3 ≤ i) (h : ℕ) (he : h = 2*(i*4^r))
    (m : ℤ) (hm : m ∣ 64) (mh : m ∣ (h:ℤ)) (ha : (h:ℤ) ∣ testA h) :
    m ∣ 2-2*P i := by
  let j := i*4^r
  have hj : 3 ≤ j := le_trans hi (Nat.le_mul_of_pos_right _ (by positivity))
  have eq : h = 2*j := he
  have last : P h = 4*P (h-1)-4*P (h-2)-P j := by rw [eq]; exact P_even j (by omega)
  have u : 8 ∣ P (h-1)+P (h-2) := by
    rw [eq]
    have := P_prev j hj
    omega
  have v : 32 ∣ P j-P i := by
    have := P_strip i r hi
    unfold j
    omega
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  have e : 2-2*P i = testA h + (h:ℤ)*(2*P h + 8*P (h-1) + 32*P (h-2)) -
      64*(testA (h-3)-2+P (h-2)+3*x-y) := by
    linear_combination -A_three h (by omega) - 2*last - 24*hx + 2*hy
  rw [e]
  exact dvd_sub (dvd_add (dvd_trans mh ha) (dvd_mul_of_dvd_left mh _)) (dvd_mul_of_dvd_left hm _)

theorem thrice_power {h k : ℕ} (he : h = 3 * 2^k) (hl : 256 < h)
    (ha : (h:ℤ) ∣ testA h) : False := by
  have hk : 6 ≤ k := by
    by_contra! t
    have l : 2^k ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have mh : (64:ℤ) ∣ (h:ℤ) := by
    have v : 2^6 ∣ (2:ℕ)^k := pow_dvd_pow _ hk
    have t : 64 ∣ h := he.symm ▸ dvd_mul_of_dvd_right v 3
    exact_mod_cast t
  obtain ⟨r,hr⟩ : ∃ r, k = 2*r+1 ∨ k = 2*r+2 := ⟨(k-1)/2,by omega⟩
  rcases hr with e|e
  · have g : h = 2*(3*4^r) := by rw [he,e,pow_succ,pow_mul]; ring
    have v := strip_four 3 r (by omega) h g 64 dvd_rfl mh ha
    rw [show P 3 = -9 by decide +kernel] at v
    norm_num at v
  · have g : h = 2*(6*4^r) := by rw [he,e,pow_add,pow_mul]; ring
    have v := strip_four 6 r (by omega) h g 64 dvd_rfl mh ha
    rw [show P 6 = -111 by decide +kernel] at v
    norm_num at v
#print axioms OddSomos.thrice_power
