import R5cm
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

theorem two_fives (hw : (2*H)^4 ≤ n) (hi : i < H) (hf : ¬∃ y, P n (point n i) y)
    (hp : p.Prime) (hq : q.Prime) (hp₈ : p%8=3) (hq₈ : q%8=3)
    (he : Sift.residual n i = p*q*t) (ht : splitOnly t) :
    ∃ u v : ℕ, u.Prime ∧ t = u*v ∧ u%8=5 ∧ v%8=5 := by
  obtain ⟨hx,hh⟩ := phase_spec hw hi
  obtain ⟨d,hd,hv,_⟩ := obstruction hx hh hf
  have hr : Sift.residual n i % 8 = 1 := by unfold Sift.residual; omega
  have h : ¬Allowed (Sift.residual n i) 3 := fun ha =>
    (no_seven_iff hr).mpr (.inl ha) d hv hd
  rw [he] at h hr
  unfold Allowed at h
  push Not at h
  obtain ⟨u,hu,hv,h₁,h₂⟩ := h
  rcases hu.dvd_mul.mp hv with h|h
  · rcases hu.dvd_mul.mp h with h|h
    · exact (h₂ ((Nat.prime_dvd_prime_iff_eq hu hp).mp h ▸ hp₈)).elim
    · exact (h₂ ((Nat.prime_dvd_prime_iff_eq hu hq).mp h ▸ hq₈)).elim
  have h₅ : u%8=5 := by have := ht u hu h; omega
  obtain ⟨v,rfl⟩ := h
  rw [Nat.mul_mod,Nat.mul_mod p q,hp₈,hq₈,Nat.mul_mod u v,h₅] at hr
  exact ⟨u,v,hu,rfl,h₅,by omega⟩

end
end LastPair


end A262954
