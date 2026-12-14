import R5cn
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

def Near (n r i : ℕ) := ∃ p ∈ pool (bridge r) (r^315), p ∣ Sift.residual n i

def Gap (n r i : ℕ) := ∀ l : ℕ, l.Prime → l ∣ Sift.residual n i →
    l < r^207 ∨ r^315 < l

theorem tiny (h : Located Y r n) (he : Sift.residual n i = p*q*t)
    (hp : r^315 < p) (hq : p < q) : t < r^207 := by
  have hh := base_upper h.big h.below
  rw [step,limit,← pow_add] at hh
  have hu := (RedLog.residual_le n i).trans hh
  rw [he] at hu
  by_contra! hl
  have hc := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hp
    (show 0 < r^315 from pow_pos h.pos _)) (show 0 < r^207 from pow_pos h.pos _)
  rw [← pow_add,← pow_add] at hc
  exact hc.not_ge ((Nat.mul_le_mul (Nat.mul_le_mul_left p (hp.trans hq).le) hl).trans hu)

theorem split_pair (h : Located Y r n) (ha : Pair n i (bridge r)) :
    Near n r i ∨ Gap n r i := by
  obtain ⟨p,q,t,hp,hq,h₁,h₂,hb,hl,he,ht,_⟩ := ha
  rcases le_or_gt p (r^315) with hv|hv
  · exact .inl ⟨p,mem_pool.mpr ⟨hp,h₁,hv,hb⟩,he.symm ▸ dvd_mul_of_dvd_left
      (dvd_mul_right p q) t⟩
  right
  intro l ht' hd
  rw [he] at hd
  rcases ht'.dvd_mul.mp hd with hd|hd
  · rcases ht'.dvd_mul.mp hd with hd|hd
    · rw [(Nat.prime_dvd_prime_iff_eq ht' hp).mp hd]; exact .inr hv
    rw [(Nat.prime_dvd_prime_iff_eq ht' hq).mp hd]
    exact .inr (hv.trans hl)
  exact .inl ((Nat.le_of_dvd ht hd).trans_lt (tiny h he hv hl))

end
end LastPair


end A262954
