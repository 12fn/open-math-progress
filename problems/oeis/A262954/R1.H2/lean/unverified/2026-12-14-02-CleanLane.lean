import CleanSize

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

def keptLane (n b L d r : ℕ) :=
    (lane n b L d r).filter fun i => (point n (b+i)).Coprime (8*n+1)

theorem lane_joint (ho : d%2=1) (hr : r<d) (hm : m%2=1) (hc : d.Coprime m)
    (n b L : ℕ) :
    |((multiples (lane n b L d r) (fun i => point n (b+i)) m).card:ℝ) -
      (L/(d:ℝ))/m| ≤ 1 := by
  let a := Nat.chineseRemainder hc r 0
  have ha : a.val<d*m := Nat.chineseRemainder_lt_mul hc r 0 (by omega) (by omega)
  have he (x : ℕ) : x%d=r ∧ m∣x ↔ x%(d*m)=a.val := by
    have ht : x%(d*m)=a.val ↔ x ≡ a.val [MOD d*m] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt ha]
    rw [ht,← Nat.modEq_and_modEq_iff_modEq_mul hc,Nat.dvd_iff_mod_eq_zero]
    have h₁ : a.val%d=r := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using a.property.1
    have h₂ : a.val%m=0 := by simpa [Nat.ModEq] using a.property.2
    simp only [Nat.ModEq,h₁,h₂]
  have hh : multiples (lane n b L d r) (fun i => point n (b+i)) m = lane n b L (d*m) a.val := by
    ext i
    simp only [multiples,lane,mem_filter,and_assoc,he]
  rw [hh,div_div,← Nat.cast_mul]
  exact lane_cost ((odd_product d m).mpr ⟨ho,hm⟩) ha n b L

theorem lane_est (ho : d%2=1) (hr : r<d) (hc : d.Coprime (8*n+1)) (b L : ℕ) :
    |((keptLane n b L d r).card:ℝ)-cleanCount n b L/d|≤2*(8*n+1).divisors.card := by
  have h : |((keptLane n b L d r).card:ℝ)-L/(d:ℝ)*share (8*n+1)| ≤ (8*n+1).divisors.card := by
    apply count_cost (by omega) (lane n b L d r) (fun i => point n (b+i))
    intro m hm
    have hv := (Nat.mem_divisors.mp hm).1
    exact lane_joint ho hr (odd_dvd (by omega) hv) (hc.of_dvd_right hv) n b L
  apply (abs_sub_le _ _ _).trans (add_le_add h ?_ |>.trans_eq (two_mul _).symm)
  rw [show L/(d:ℝ)*share (8*n+1)=L*share (8*n+1)/d by ring,abs_sub_comm,
    ← sub_div,abs_div,Nat.abs_cast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast (show 1≤d by omega))).trans (clean_est n b L)

end
end A262954.LogMean

