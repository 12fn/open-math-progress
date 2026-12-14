import LongPay6
namespace FourSquareRefinement.LongSum
open Finset Real Weight Transfer RationalSum
variable {p L d r N : ℕ}


variable [Fact p.Prime]
theorem cancellation (hp : 4*10^24≤p) (ho : p%2=1)
    (hl : 10^11≤L) (he : 10^24≤log L) (hd : 4≤d) (hu' : 2*(2*d+2)≤10^9)
    (h₁ : L^(2*d+12)<p) (h₂ : p≤L^(2*(2*d+2)))
    (ha : L^(d+6)≤N) (hb : N≤L^(d+8)) (b : Bool) :
    scale L*|total (probe p b) N|≤4*(N:ℝ) := by
  have hl' : 0<L := by omega
  let P := Window.pool (L^(d+2)) (L^(d+4))
  have hh : Supply P (L^(d+2)) (L^(d+4)) :=
    ⟨fun _ h => (Window.pool_spec.mp h).2.2.1,fun _ h => (Window.pool_spec.mp h).1,
      fun _ h => (Window.pool_spec.mp h).2.1⟩
  have hP : L^(d+1)≤P.card := LongSum.pool_count hl (by linarith) (by omega) (by omega)
  have hs : N*L^(d+4)<p := lt_of_le_of_lt (Nat.mul_le_mul_right _ hb)
    (by rw [← pow_add,show d+8+(d+4)=2*d+12 by omega];exact h₁)
  have hu : L^(d+4)<p := lt_of_le_of_lt (Nat.pow_le_pow_right hl' (by omega)) h₁
  have hv : L<p := lt_of_le_of_lt (Nat.le_self_pow (by omega) _) h₁
  have hm : N≤(L^(d+2))^2 := hb.trans (by rw [← pow_mul];exact Nat.pow_le_pow_right hl' (by omega))
  obtain ⟨h0,hk,hc'⟩ := cost (by omega : 0<2*d+2) hu' hl' he
  have hP' : L≤P.card := (Nat.le_self_pow (by omega) _).trans hP
  have ht := LongSum.amplify (by omega) hu' hp ho hu hh hs hm hv h₂ b (scale L) h0
  have hQ : 0<P.card := by omega
  apply LongSum.pay (by positivity) (by positivity) (by positivity)
    ((show scale L≤L by linarith).trans (by exact_mod_cast hP'))
    (shift_cost ha hk) (main_cost hl' ha hP hc') ht

end FourSquareRefinement.LongSum
