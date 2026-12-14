import R5cq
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

theorem small_part (hi : i ∈ clean n N H) (hd : a ∣ Sift.residual n i)
    (ha : a%4=1) (hl : a ≤ N^2) : splitOnly a := by
  rcases hl.eq_or_lt with he|he
  · subst a
    intro p hp hv
    have hq : 0 < N := Nat.pos_of_ne_zero (by intro hb; rw [hb] at ha; norm_num at ha)
    have hb := Nat.le_of_dvd hq (hp.dvd_of_dvd_pow hv)
    have ht : p%4 ≠ 3 := fun h => (clean_spec.mp hi).2 p (mem_primes.mpr ⟨hp,h,hb⟩)
      (hv.trans hd)
    obtain ⟨c,hc⟩ := hv
    rw [hc,Nat.mul_mod] at ha
    have hh := Nat.mod_lt p (by decide : 0 < 4)
    interval_cases p%4 <;> omega
  exact cofactor ha he (fun p hp hv => (clean_spec.mp hi).2 p hp (hv.trans hd))

theorem big_part (hw : (2*H)^4 ≤ n) (hi : i ∈ clean n N H)
    (hd : a ∣ Sift.residual n i) (ha : a%4=1)
    (hl : Sift.residual n i ≤ a*N^2) (hh : a ≤ N^2 ∨ splitOnly a) :
    ∃ y, P n (point n i) y := by
  have hs : splitOnly a := hh.elim (small_part hi hd ha) id
  obtain ⟨b,hb⟩ := hd
  have hu : b ≤ N^2 := by
    rw [hb] at hl
    exact Nat.le_of_mul_le_mul_left hl (by omega)
  have ht : Sift.residual n i % 4=1 := by unfold Sift.residual; omega
  rw [hb,Nat.mul_mod,ha] at ht
  have hs' := small_part hi (show b ∣ Sift.residual n i from ⟨a,by rw [hb,mul_comm]⟩)
    (by simpa using ht) hu
  by_contra hf
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (factors n N i).card from
    (by decide : 0 < 2).trans_le (clean_many hw hi hf))
  obtain ⟨hp,hv⟩ := mem_filter.mp hp
  obtain ⟨hp,hr,_,_⟩ := mem_pool.mp hp
  rw [hb] at hv
  rcases hp.dvd_mul.mp hv with hd|hd
  · have := hs p hp hd; omega
  have := hs' p hp hd; omega

end
end LastPair


end A262954
