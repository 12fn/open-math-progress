import RationalPay6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}
variable [Fact p.Prime]


open Real
set_option maxRecDepth 6000 in
theorem cancellation (hp : 6400≤p) (ho : p%2=1) (hl : 1000≤L) (he : 10^24≤log L)
    (h₁ : L^270<p) (h₂ : p≤L^512)
    (ha : L^136≤N) (hb : N≤L^144) (b : Bool) :
    amp L*|total (probe p b) N|≤4*(N:ℝ) := by
  have hl' : 0<L := by omega
  let P := Window.pool (L^124) (L^126)
  have hh : Supply P (L^124) (L^126) :=
    ⟨fun _ h => (Window.pool_spec.mp h).2.2.1,fun _ h => (Window.pool_spec.mp h).1,
      fun _ h => (Window.pool_spec.mp h).2.1⟩
  have hP : L^123≤P.card := High.pool_count hl (by linarith)
  have hs : N*L^126<p := lt_of_le_of_lt (Nat.mul_le_mul_right _ hb)
    (by rw [← pow_add];exact h₁)
  have hu : L^126<p := lt_of_le_of_lt (Nat.pow_le_pow_right hl' (by decide : 126≤270)) h₁
  have hv : L^8<p := lt_of_le_of_lt (Nat.pow_le_pow_right hl' (by decide : 8≤270)) h₁
  have hm : N≤(L^124)^2 := hb.trans (by rw [← pow_mul];exact Nat.pow_le_pow_right hl' (by decide))
  have hc : p≤(L^8)^64 := by rw [← pow_mul];exact h₂
  obtain ⟨h0,hk,hc'⟩ := amp_cost he
  have hP' : L≤P.card := (Nat.le_self_pow (by decide) _).trans hP
  have ht := amplify hp ho hu hh hs hm hv hc b (amp L) h0
  have hQ : 0<P.card := by omega
  apply pay (by positivity) (by positivity) (by positivity)
    (hk.trans (by exact_mod_cast hP')) _ (pay_cost hl' ha hP hc') ht
  exact pay_shift (by omega) ha hk

end FourSquareRefinement.RationalSum
