import D91
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


def endpoint (x : ℕ) := 6480*(x/6480)
def reach (m x : ℕ) :=
  (99*endpoint x - 100*(2 + 11*(m+1) + 2*2^(m/2+1)*(m+1))) / (100*(m+1))
def cutoff (m x : ℕ) := 30*(min (reach m x) (2^(m-4))/30)
def mass (m x : ℕ) :=
  596000 + (13*cutoff m x - 10*(2+3*(m-4))) / (10*(m-4))

theorem endpoint_le (x : ℕ) : endpoint x ≤ x := Nat.mul_div_le _ _

theorem endpoint_ge {x : ℕ} (hx : 2^24 ≤ x) : 8385361 ≤ endpoint x := by
  unfold endpoint
  omega

theorem reach_le {x : ℕ} (hx : 2^24 ≤ x) (hu : x ≤ 2^m) :
    reach m x ≤ intervalCount (endpoint x) := by
  have hh := endpoint_ge hx
  have hl := endpoint_le x
  have ht : 2*endpoint x ≤ 2^(m+1) := by rw [pow_succ];omega
  have hr : 2*endpoint x ≤ (2^(m/2+1))^2 := by
    rw [← pow_mul]
    exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := level_gap (by omega : 0 < endpoint x) (dvd_mul_right ..) ht hr
  unfold reach
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_assoc 100]
  omega

theorem mass_le {x : ℕ} (hx : 2^24 ≤ x) (hu : x ≤ 2^m) :
    mass m x ≤ 596000 + Nat.primeCounting (intervalCount (endpoint x)) := by
  have ht : cutoff m x ≤ min (reach m x) (2^(m-4)) := Nat.mul_div_le _ _
  have hh := many_levels (t:=cutoff m x) (dvd_mul_right ..) (ht.trans (min_le_right ..))
  have he := (ht.trans (min_le_left ..)).trans (reach_le hx hu)
  unfold mass
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.monotone_primeCounting he)
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_assoc]
  omega

end

end A239428.Explicit
