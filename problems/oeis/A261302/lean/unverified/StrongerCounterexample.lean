import Advanced
open OMA.S_oeis_a261302
namespace Investigation
theorem stronger_hypothetical_composite_family (t : ℕ) :
    Nat.gcd (7613+9660*t) (22747+28980*t) = 23 ∧
    Nat.gcd (7590+9660*t) (22749+28980*t) = 3 ∧
    Nat.gcd (7587+9660*t) (22751+28980*t) = 1 ∧
    Nat.gcd (7586+9660*t) (22753+28980*t) = 1 ∧
    Nat.gcd (7585+9660*t) (22755+28980*t) = 7585+9660*t ∧
    ¬ (22757+28980*t).Prime ∧ ¬ (37971+48300*t).Prime := by
  have hfirst : Nat.gcd (7613+9660*t) (22747+28980*t) = 23 := by
    rw [gcd_complement (7613+9660*t) (22747+28980*t) 92 3 (by omega)]
    rw [Nat.gcd_comm, show 7613+9660*t = 69+(82+105*t)*92 by omega,
      Nat.gcd_add_mul_right_right]
    norm_num
  have h := hypothetical_composite_family (18+23*t)
  have hrest : Nat.gcd (7590+9660*t) (22749+28980*t) = 3 ∧
      Nat.gcd (7587+9660*t) (22751+28980*t) = 1 ∧
      Nat.gcd (7586+9660*t) (22753+28980*t) = 1 ∧
      Nat.gcd (7585+9660*t) (22755+28980*t) = 7585+9660*t ∧
      ¬ (22757+28980*t).Prime := by
    convert h using 1 <;> ring_nf
  refine ⟨hfirst, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2, ?_⟩
  intro hp
  have hdiv : 3 ∣ 37971+48300*t := ⟨12657+16100*t, by omega⟩
  rcases hp.eq_one_or_self_of_dvd 3 hdiv with h | h <;> omega
end Investigation
#print axioms Investigation.stronger_hypothetical_composite_family
