import LongSmall6
namespace FourSquareRefinement.LongSum
open Finset Real Weight Transfer RationalSum
variable {p L d r N : ℕ}


variable [Fact p.Prime]
theorem band (hp : 4*10^24≤p) (ho : p%2=1)
    (hl : 10^11≤L) (he : 10^24≤log L) (hd : 4≤d) (hu : 2*(2*d+2)≤10^9)
    (h₁ : L^(2*d+12)<p) (h₂ : p≤L^(2*(2*d+2))) (b : Bool) :
    H (probe p b) (L^(d+8))-H (probe p b) (L^(d+6))<1/10^11 := by
  have hl' : 0<L := by omega
  have ha : L^(d+6)≤L^(d+8) := Nat.pow_le_pow_right hl' (by omega)
  have hk : 0< scale L := by unfold scale;linarith
  have hab := abel_aux (f:=probe p b) hk.le (by positivity) ha
    (fun _ hi hj => LongSum.cancellation hp ho hl he hd hu h₁ h₂ hi hj b)
  have hv : scale L*total (probe p b) (L^(d+8))/(L^(d+8):ℕ) ≤ 4 := by
    rw [div_le_iff₀ (by positivity : 0<((L^(d+8):ℕ):ℝ))]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hk.le).trans
      (LongSum.cancellation hp ho hl he hd hu h₁ h₂ ha le_rfl b)
  have hh : log (L^(d+8):ℕ)-log (L^(d+6):ℕ)=2*log L := by
    simp only [Nat.cast_pow,log_pow,Nat.cast_add]
    push_cast;ring
  apply lt_of_mul_lt_mul_left _ hk.le
  rw [hh] at hab
  apply hab.trans_lt
  unfold scale at hv ⊢
  linarith only [hv,he]

open Growth

theorem exclusion (hp : 4*10^24≤p) (ho : p%2=1)
    (hl : 10^11≤L) (he : 10^24≤log L)
    (h₁ : L^(2*D+12)<p) (h₂ : p≤L^(2*(2*D+2))) (h : excludes p (L^D)) :
    ¬Residue.extra p (L^D) := by
  have ht := LongSum.band hp ho hl he (by decide : 4≤D) (by decide) h₁ h₂ false
  have hl' : 0<L := by omega
  have hx : L^D<p := (Nat.pow_le_pow_right hl' (by omega)).trans_lt h₁
  exact fun hm => ht.not_ge (Growth.lower hl' (by linarith) hx h hm)

end FourSquareRefinement.LongSum
