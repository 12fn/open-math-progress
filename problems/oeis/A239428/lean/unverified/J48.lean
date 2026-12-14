import J47
namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

def width (k : ℕ) := (2^k)^80

theorem enough_power (k : ℕ) : k ≤ (2^k)^40 :=
  (Nat.lt_two_pow_self).le.trans (Nat.le_self_pow (by decide) _)

theorem raw (hk : 3 ≤ k) (hl : (2^k)^40 ≤ L) (b : ℕ) :
    (primeCounting (b+L)-primeCounting b)*k ≤ 5001*L := by
  have hs := dyadic_sieve hk hl b
  have hy : 2^k*k ≤ L := by
    have ht : k ≤ 2^k := Nat.lt_two_pow_self.le
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 40)).trans hl
  have ht := Nat.mul_le_mul_right k (Nat.sub_le_iff_le_add'.mpr (pi_sub b L (2^k)))
  rw [Nat.add_mul] at ht
  omega

theorem raw_pad (hk : 3 ≤ k) (L b : ℕ) :
    (primeCounting (b+L)-primeCounting b)*k ≤ 5001*(L+(2^k)^40) := by
  refine le_trans ?_ (raw hk (Nat.le_add_left _ _) b)
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (monotone_primeCounting (by omega)) _)

theorem increase (h : b ≤ x) (hu : x ≤ b+H) :
    intervalCount x ≤ intervalCount b + (primeCounting (2*b+2*H)-primeCounting (2*b)) := by
  have h₁ := monotone_primeCounting h
  have h₂ := monotone_primeCounting (show 2*x ≤ 2*b+2*H by omega)
  unfold intervalCount
  omega

end
end A239428.Coarse
