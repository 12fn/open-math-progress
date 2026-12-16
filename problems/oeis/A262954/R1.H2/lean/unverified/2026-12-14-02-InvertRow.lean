import FixedRare

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open ArithmeticFunction (sum_eq_iff_sum_mul_moebius_eq moebius abs_moebius_le_one)

theorem mu_delta (hm : 0<M) :
    ∑ d∈M.divisors,(moebius d:ℝ) = if M=1 then 1 else 0 := by
  have hh (n : ℕ) (hn : 0<n) : ∑ d∈n.divisors,(if d=1 then (1:ℝ) else 0)=1 := by
    rw [sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩)]
  have ht := sum_eq_iff_sum_mul_moebius_eq.mp hh M hm
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => (moebius a:ℝ)*1)] at ht
  simpa only [mul_one] using ht

theorem mu_ratio (hm : 0<M) :
    ∑ d∈M.divisors,(moebius d:ℝ)/d = M.totient/(M:ℝ) := by
  have hh (n : ℕ) (_ : 0<n) : ∑ d∈n.divisors,(d.totient:ℝ)=(n:ℝ) := by
    exact_mod_cast Nat.sum_totient n
  have ht := sum_eq_iff_sum_mul_moebius_eq.mp hh M hm
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a:ℝ)*b)] at ht
  rw [← ht,sum_div]
  apply sum_congr rfl
  intro d hd
  have he := (Nat.mem_divisors.mp hd).1
  have hd' := Nat.pos_of_dvd_of_pos he hm
  rw [Nat.cast_div he (by positivity : (d:ℝ)≠0)]
  field_simp

theorem mu_coprime (hm : 0<M) (x : ℕ) :
    ∑ d∈M.divisors with d∣x,(moebius d:ℝ) = if x.Coprime M then 1 else 0 := by
  have hg := Nat.gcd_pos_of_pos_right x hm
  have hh : M.divisors.filter (fun d => d∣x) = (x.gcd M).divisors := by
    ext d
    simp [Nat.mem_divisors,hm.ne',hg.ne',Nat.dvd_gcd_iff,and_comm]
  rw [hh,mu_delta hg]

def multiples (S : Finset ℕ) (f : ℕ → ℕ) (d : ℕ) := S.filter fun i => d∣f i

theorem coprime_count (hm : 0<M) (S : Finset ℕ) (f : ℕ → ℕ) :
    ((S.filter fun i => (f i).Coprime M).card:ℝ) =
      ∑ d∈M.divisors,(moebius d:ℝ)*(multiples S f d).card := by
  simp only [multiples,← sum_boole,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_ite,mul_zero,mul_one,← sum_filter,mu_coprime hm]

end
end A262954.LogMean

