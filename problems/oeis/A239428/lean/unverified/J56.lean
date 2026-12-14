import J55
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

def shifts (X d : ℕ) := X.primesLE.filter fun x => (x+d).Prime

def large (X Y d : ℕ) := (shifts X d).filter (Y < ·)

def keep (Y d : ℕ) := primes 8 Y \ d.primeFactors

theorem noncollision (hd : 0 < d) (hp : p ∈ keep Y d) :
    (support (large X Y d) p).card + 2 ≤ p := by
  obtain ⟨hp,h⟩ := mem_sdiff.mp hp
  obtain ⟨hp,_,hu⟩ := prime_info.mp hp
  have h₀ : d%p ≠ 0 := fun he => h (Nat.mem_primeFactors.mpr
    ⟨hp,Nat.dvd_iff_mod_eq_zero.mpr he,hd.ne'⟩)
  have h₁ := Nat.mod_lt d hp.pos
  refine support_two hp.pos (show p-d%p < p by omega) (by omega) ?_
  intro x hx
  obtain ⟨hh,hx⟩ := mem_filter.mp hx
  obtain ⟨hx',ha⟩ := mem_filter.mp hh
  have hb := (Nat.mem_primesLE.mp hx').2
  constructor
  · intro he
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he) hp.two_le
      (hu.trans_lt hx) hb
  · intro he
    apply Nat.not_prime_of_dvd_of_lt _ hp.two_le (show p < x+d by omega) ha
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,he,Nat.sub_add_cancel h₁.le,Nat.mod_self]

theorem reciprocal (hp : 8 < p) : 1 ≤ euler p * (1+8/(p:ℝ)) := by
  have ht : (8:ℝ)<p := by exact_mod_cast hp
  rw [euler]
  field_simp
  nlinarith only [ht,mul_lt_mul_of_pos_left ht (show 0 < (p:ℝ) by linarith)]

theorem omitted (d Y : ℕ) :
    1 ≤ dropFactor 8 Y (keep Y d) * Collision.weight 8 Y d := by
  have h : primes 8 Y \ keep Y d = primes 8 Y ∩ d.primeFactors := by
    ext x
    simp [keep]
  rw [dropFactor,h,Collision.weight,← prod_mul_distrib]
  exact one_le_prod fun p hp => reciprocal (prime_info.mp (mem_inter.mp hp).1).2.1

end
end A239428.Spread
