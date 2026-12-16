import InvertRow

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

def share (M : ℕ) := M.totient/(M:ℝ)

theorem count_cost (hm : 0<M) (S : Finset ℕ) (f : ℕ → ℕ)
    (hh : ∀ d∈M.divisors, |(↑(multiples S f d).card:ℝ)-u/d| ≤ 1) :
    |((S.filter fun i => (f i).Coprime M).card:ℝ) - u*share M| ≤ M.divisors.card := by
  rw [coprime_count hm,share,← mu_ratio hm,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _d∈M.divisors,(1:ℝ))
  · apply sum_le_sum
    intro d hd
    rw [show (moebius d:ℝ)*(multiples S f d).card-u*((moebius d:ℝ)/d) =
      (moebius d:ℝ)*((multiples S f d).card-u/d) by ring,abs_mul]
    have ha : |(moebius d:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=d)
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hh d hd)
  simp

theorem share_lower (hm : 0<M) : 1≤(M.divisors.card:ℝ)*share M := by
  have hp : 0<M.totient := Nat.totient_pos.mpr hm
  have hl : M ≤ M.divisors.card*M.totient := by
    calc
      M = ∑ d∈M.divisors,d.totient := (Nat.sum_totient M).symm
      _ ≤ ∑ _d∈M.divisors,M.totient := sum_le_sum fun _ hd =>
        Nat.le_of_dvd hp (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
      _ = _ := by simp
  rw [share,← mul_div_assoc,one_le_div (by positivity)]
  exact_mod_cast hl

def lane (n b L d r : ℕ) := (range L).filter fun i => point n (b+i)%d=r

theorem lane_cost (ho : d%2=1) (hr : r<d) (n b L : ℕ) :
    |((lane n b L d r).card:ℝ)-L/(d:ℝ)|≤1 := by
  have hc : d.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
  obtain ⟨j,hj,he⟩ := index_residue (a:=phase n+2*b) hc hr
  have hh : lane n b L d r = Bilinear.line L d j := by
    ext i
    rw [lane,Bilinear.line,mem_filter,mem_filter,point,mul_add,← add_assoc,he]
  rw [hh]
  simpa using (Rat.cast_le (K:=ℝ)).mpr (Bilinear.line_error L hj)

end
end A262954.LogMean

