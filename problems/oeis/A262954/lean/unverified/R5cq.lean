import R5cp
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

theorem split_witness (h : Located Y r n) (hi : i ∈ clean n (r^315) (r^209))
    (ha : a.Prime) (hb : a%4=1) (hl : r^207 ≤ a) (hd : a ∣ Sift.residual n i) :
    ∃ y, P n (point n i) y := by
  by_contra hf
  have hm : 8*n+1 < (r^315)^4 := (fourth h).trans_le
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right h.pos (by decide : 210 ≤ 315)) _)
  obtain ⟨p,q,t,hp,hq,h₁,h₂,hb',hh,he,ht,_⟩ := pair_of_miss h.fits hi hm hf
  rw [he] at hd
  rcases ha.dvd_mul.mp hd with hd|hd
  · rcases ha.dvd_mul.mp hd with hd|hd
    · rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp hd] at hb; omega
    rw [(Nat.prime_dvd_prime_iff_eq ha hq).mp hd] at hb; omega
  exact (tiny h he hb' hh).not_ge (hl.trans (Nat.le_of_dvd ht hd))

end
end LastPair


end A262954
