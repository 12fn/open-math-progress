import PlusMean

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

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

def bin (n A B : ℕ) (u : ℝ) :=
    (Ioc A B).filter fun d => d.Coprime (8*n+1) ∧ signOdd d=u

def rateBin (n A B : ℕ) (u : ℝ) :=
    ∑ d∈bin n A B u, ((blocked n d).card:ℝ)/d

def expected (n b L A B : ℕ) (u : ℝ) := cleanCount n b L*rateBin n A B u

def seen (n b L A B : ℕ) (u : ℝ) :=
    ∑ d∈bin n A B u, ((cleanHits n b L d).card:ℝ)

def outsize (n b L A B : ℕ) (t : ℝ) :=
    t*(cleanCount n b L+expected n b L A B 1) ≤ expected n b L A B 1-seen n b L A B 1 ∨
    t*(cleanCount n b L+expected n b L A B (-1)) ≤ seen n b L A B (-1)-expected n b L A B (-1)

theorem bin_gap (n b L A B : ℕ) (u : ℝ) :
    seen n b L A B u-expected n b L A B u =
    ∑ d∈Ioc A B, if d.Coprime (8*n+1) ∧ signOdd d=u then driftAt n b L d else 0 := by
  rw [seen,expected,rateBin,mul_sum,← sum_sub_distrib,← sum_filter]
  exact sum_congr rfl fun _ _ => by rw [driftAt,mul_div_assoc]

theorem sign_values (d : ℕ) : signOdd d=1 ∨ signOdd d= -1 ∨ signOdd d=0 := by
  rw [sign_res]
  split_ifs <;> simp

theorem plain_gap (n b L A B : ℕ) :
    plain n b L A B =
      (seen n b L A B 1-expected n b L A B 1) -
      (seen n b L A B (-1)-expected n b L A B (-1)) := by
  rw [plain,sum_filter,bin_gap,bin_gap,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rcases sign_values d with h|h|h <;> by_cases hd : d.Coprime (8*n+1) <;> norm_num [h,hd] <;> split <;> simp_all

theorem rate_eq (n A B : ℕ) :
    rateBin n A B 1 + rateBin n A B (-1) =
      ∑ d∈Ioc A B, |unram n d|/d := by
  rw [rateBin,rateBin,bin,bin,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [unram_eq]
  rcases sign_values d with h|h|h <;> by_cases hd : d.Coprime (8*n+1) <;>
    norm_num [h,hd] <;> split <;> simp_all

theorem rate_diff (n : ℕ) (h : A≤B) :
    rateBin n A B 1 + rateBin n A B (-1) = potential n B - potential n A := by
  rw [rate_eq,potential,potential,eq_sub_iff_add_eq,add_comm]
  have he (C : ℕ) : Icc 1 C = Ioc 0 C := by ext;simp;omega
  rw [he,he,sum_Ioc_consecutive _ (Nat.zero_le A) h]

end
end A262954.LogMean

