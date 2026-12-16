import DetectRect
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def shallow (n X : ℕ) := ∀ p : ℕ, p.Prime → p^5≤X → ¬p^4∣8*n+1

theorem seven_case : GoalAt 123253234 := by
  apply ofTwo (x:=3) (y:=2367) (u:=5) (v:=5712)
  · exact ⟨by decide,10975,Or.inl (by decide)⟩
  · exact ⟨by decide,10341,Or.inl (by decide)⟩
  exact Or.inl (by decide)

theorem prime_large (hn : 40000000<n) (hf : ¬GoalAt n) (hd : d ∈ special)
    (ha : inertBase p d) (hm : 8*n+1=p^4*(8*d+1)) : 11≤p := by
  by_contra! hp
  unfold inertBase at ha
  have hh : p=3 ∨ p=7 := by omega
  simp [special] at hd
  rcases hh with rfl|rfl <;> rcases hd with h|h|h|h|h|h|h <;>
    subst d <;> norm_num at hm <;> try omega
  exact hf (by rw [show n=123253234 by omega];exact seven_case)

theorem special_small (hd : d ∈ special) : 8*d+1<642^2 := by
  simp [special] at hd;omega

theorem prime_ceiling (hp : 11≤p) (hd : d ∈ special)
    (hm : 8*n+1=p^4*(8*d+1)) : 2*spanT n < p^5 := by
  have hh : spanT n ≤ p^2*642 := by
    apply Nat.sqrt_lt'.mpr
    rw [hm,mul_pow,← pow_mul]
    exact Nat.mul_lt_mul_of_pos_left (special_small hd) (by positivity)
  have h₁ := Nat.pow_le_pow_left hp 3
  rw [show p^5=p^2*p^3 by ring]
  have h₂ := Nat.mul_le_mul_left (p^2) h₁
  have : 0<p^2 := by positivity
  norm_num at h₂
  omega

theorem shallow_of (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n) :
    shallow n (2*spanT n) := by
  intro p hp hx hm
  rcases ha with ha|⟨q,d,hq,hd,ha,_,hh⟩
  · exact ha p hp.one_lt hm
  by_cases he : p=q
  · subst q
    exact (prime_ceiling (prime_large hn hf hd ha hh) hd hh).not_ge hx
  have hc := ((Nat.coprime_primes hp hq).mpr he).pow 4 4
  rw [hh] at hm
  exact fourth_check hd p hp.one_lt (hc.dvd_of_dvd_mul_left hm)

end
end A262954.Wide
