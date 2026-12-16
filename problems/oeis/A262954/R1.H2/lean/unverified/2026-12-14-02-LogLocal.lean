import LogAF

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def signOdd : AF := ⟨fun d => if d%2=1 then (chi 1 d:ℝ) else 0, by simp⟩
def oddId : AF := ⟨fun d => if d%2=1 then (1:ℝ) else 0, by simp⟩
def allId : AF := ⟨fun d => if d=0 then (0:ℝ) else 1, by simp⟩

theorem odd_product (m n : ℕ) : (m*n)%2=1 ↔ m%2=1 ∧ n%2=1 := by
  rw [Nat.mul_mod]
  rcases (show m%2=0 ∨ m%2=1 by omega) with h|h <;> rw [h] <;> simp

theorem sign_apply (m : ℕ) : signOdd m = if m%2=1 then (chi 1 m:ℝ) else 0 := rfl
theorem odd_apply (m : ℕ) : oddId m = if m%2=1 then (1:ℝ) else 0 := rfl
theorem all_apply (hm : 0 < m) : allId m = 1 := if_neg hm.ne'

theorem sign_one : signOdd 1=1 := by norm_num [sign_apply,chi,valid]
theorem odd_one : oddId 1=1 := by norm_num [odd_apply]

theorem sign_product (m n : ℕ) : signOdd (m*n) = signOdd m*signOdd n := by
  simp only [sign_apply,odd_product]
  split_ifs <;> simp_all [chi_mul]

theorem odd_product_af (m n : ℕ) : oddId (m*n)=oddId m*oddId n := by
  simp only [odd_apply,odd_product]
  split_ifs <;> simp_all

theorem sign_mult : signOdd.IsMultiplicative := ⟨sign_one,fun _ => sign_product _ _⟩
theorem odd_mult : oddId.IsMultiplicative := ⟨odd_one,fun _ => odd_product_af _ _⟩

theorem all_mult : allId.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  exact ⟨all_apply (by decide),fun {m n} hm hn _ => by
    rw [all_apply (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)),
      all_apply (Nat.pos_of_ne_zero hm),all_apply (Nat.pos_of_ne_zero hn),one_mul]⟩

theorem sign_res (m : ℕ) : signOdd m = if m%4=1 then 1 else if m%4=3 then -1 else 0 := by
  simp only [sign_apply,chi,DivSum.valid,if_true]
  split_ifs <;> first | omega | norm_num

theorem sign_pow (p k : ℕ) : signOdd (p^k)=signOdd p^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,sign_one]
  | succ k ih => rw [pow_succ,pow_succ,sign_product,ih]

theorem sign_sq (m : ℕ) : signOdd m^2 = oddId m := by
  rw [sign_apply,odd_apply,chi]
  split_ifs <;> norm_num

def plus : AF := makeAF fun p _ => if p%4=3 then 2 else 0
def base : AF := makeAF fun p k => if p%4=3 then 2*(-1)^k else 0
def dyad : AF := makeAF fun p _ => if p=2 then 1 else 0

theorem plus_mult : plus.IsMultiplicative := af_mult _
theorem base_mult : base.IsMultiplicative := af_mult _
theorem dyad_mult : dyad.IsMultiplicative := af_mult _

theorem plus_pow (hp : p.Prime) (hk : 0<k) :
    plus (p^k) = if p%4=3 then 2 else 0 := af_pow hp hk _
theorem base_pow (hp : p.Prime) (hk : 0<k) :
    base (p^k) = if p%4=3 then 2*(-1)^k else 0 := af_pow hp hk _
theorem dyad_pow (hp : p.Prime) (hk : 0<k) :
    dyad (p^k) = if p=2 then 1 else 0 := af_pow hp hk _

theorem plus_nn (n : ℕ) : 0≤plus n :=
  af_nonneg plus_mult (fun p k hp hk => by rw [plus_pow hp hk];split <;> norm_num) n
theorem dyad_nn (n : ℕ) : 0≤dyad n :=
  af_nonneg dyad_mult (fun p k hp hk => by rw [dyad_pow hp hk];split <;> norm_num) n

end
end A262954.LogMean

