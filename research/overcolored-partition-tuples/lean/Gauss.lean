import Theta

/-! A finite telescoping proof of Gauss's product for the signed square series. -/
noncomputable section
namespace OC
open PowerSeries Finset
set_option maxHeartbeats 1000000
def fac : ℕ → S
  | 0 => 1
  | n+1 => fac n * (1-X^(n+1))


lemma fsucc (n : ℕ) : fac (n+1) = fac n * (1-X^(n+1)) := rfl
lemma cf (n : ℕ) : constantCoeff (fac n) = 1 := by
  induction n with
  | zero => simp [fac]
  | succ n ih => simp [fac,ih]
lemma nf (n : ℕ) : fac n ≠ 0 := nz (cf n)

def term (k : ℕ) : S := C (chi k) * X^(k^2)
def T (n k : ℕ) : S :=
  if k ≤ n then term k * fac n ^ 2 * (fac (n-k)*fac (n+k))⁻¹ else 0
def G (n k : ℕ) : S := T n k * (X^(n-k)-X^(2*n))
def H (n : ℕ) : S := 2 * ∑ k ∈ range (n+1), T n k - 1

lemma Tspec {n k : ℕ} (h : k ≤ n) :
    T n k * (fac (n-k)*fac (n+k)) = term k * fac n ^ 2 := by
  rw [T, if_pos h, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [cf]), mul_one]

lemma Tzero (n : ℕ) : T n 0 = 1 := by
  apply mul_right_cancel₀ (mul_ne_zero (nf (n-0)) (nf (n+0)))
  rw [Tspec (Nat.zero_le _)]
  simp [term,chi,sq]

lemma term_next (k : ℕ) : term (k+1) = -term k * X^(2*k+1) := by
  have e : chi (k+1:ℕ) = -chi k := by
    simp only [chi,Nat.cast_add,Nat.cast_one]
    split_ifs <;> first | omega | simp
  rw [term,term,e,map_neg,show (k+1)^2 = k^2+(2*k+1) by ring, pow_add]; ring

/-- Vertical recursion in the finite summation triangle. -/
lemma down {n k : ℕ} (h : k ≤ n+1) :
    T n k * (1-X^(n+1))^2 =
    T (n+1) k * (1-X^(n+1-k)) * (1-X^(n+1+k)) := by
  by_cases hk : k ≤ n
  · have h1 := Tspec h
    rw [show n+1-k=n-k+1 by omega,show n+1+k=n+k+1 by omega,fsucc (n-k),
      fsucc (n+k), fsucc n] at h1
    apply mul_right_cancel₀ (mul_ne_zero (nf (n-k)) (nf (n+k)))
    rw [show n+1-k=n-k+1 by omega,show n+1+k=n+k+1 by omega]
    linear_combination (1-X^(n+1))^2 * Tspec hk - h1
  · rw [T,if_neg hk,show n+1-k=0 by omega,pow_zero]; ring

lemma across {n k : ℕ} (h : k ≤ n) :
    T n (k+1) * (1-X^(n+k+1)) = -T n k * X^(2*k+1) * (1-X^(n-k)) := by
  by_cases hk : k+1 ≤ n
  · have h1 := Tspec hk
    rw [← add_assoc,fsucc (n+k),term_next] at h1
    have h2 := Tspec h
    rw [show n-k=n-(k+1)+1 by omega,fsucc (n-(k+1))] at h2
    apply mul_right_cancel₀ (mul_ne_zero (nf (n-(k+1))) (nf (n+k)))
    rw [show n-k=n-(k+1)+1 by omega] at *
    linear_combination h1 + X^(2*k+1) * h2
  · rw [T,if_neg hk,show n-k=0 by omega,pow_zero]; ring

lemma Gnext {n k : ℕ} (h : k ≤ n) :
    G n (k+1) = -T n k * (X^(n+k) - X^(2*n)) := by
  by_cases hk : k+1 ≤ n
  · have e1 : (X:S)^(2*n) = X^(n-(k+1)) * X^(n+k+1) := by
      rw [← pow_add,show n-(k+1)+(n+k+1)=2*n by omega]
    have e2 : (X:S)^(2*n) = X^(n+k) * X^(n-k) := by
      rw [← pow_add,show n+k+(n-k)=2*n by omega]
    have e3 : (X:S)^(n+k) = X^(2*k+1) * X^(n-(k+1)) := by
      rw [← pow_add,show 2*k+1+(n-(k+1))=n+k by omega]
    unfold G
    conv_lhs => rw [e1]
    conv_rhs => rw [e2,e3]
    linear_combination X^(n-(k+1)) * across h
  · rw [G,T,if_neg hk,show n+k=2*n by omega]; ring

lemma telescope {n k : ℕ} (h : k ≤ n+1) :
    (1-X^(2*(n+1))) * T (n+1) k - (1-X^(n+1))^2 * T n k =
    G (n+1) k - G (n+1) (k+1) := by
  rw [Gnext h,G,mul_comm _ (T n k),down h,show (X:S)^(2*(n+1))=X^(n+1-k) * X^(n+1+k) by
    rw [← pow_add,show n+1-k+(n+1+k)=2*(n+1) by omega]]
  ring

lemma Hnext (n : ℕ) :
    (1-X^(2*(n+1))) * H (n+1) = (1-X^(n+1))^2 * H n := by
  have e := sum_congr (s₁ := range (n+1+1)) rfl
    (fun k hk => telescope (n:=n) (k:=k) (by rw [mem_range] at hk; omega))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_range_sub'] at e
  have z : T n (n+1) = 0 := by simp [T]
  have gz : G (n+1) (n+1+1) = 0 := by simp [G,T]
  rw [gz,sub_zero,G,Tzero,tsub_zero,one_mul,sum_range_succ (T n),z,add_zero] at e
  unfold H
  rw [mul_comm 2 (n+1),pow_mul] at e ⊢
  linear_combination 2*e

lemma finite_gauss (n : ℕ) : H n * E (fac n) = fac n ^ 2 := by
  induction n with
  | zero => simp [H,fac,Tzero]; ring
  | succ n ih =>
    rw [fac, map_mul, map_sub, map_one, map_pow, show E X = X^2 from expand_X _ _,
        ← pow_mul, mul_left_comm, mul_comm (H (n+1)), Hnext]
    linear_combination (1-X^(n+1))^2 * ih
end OC
