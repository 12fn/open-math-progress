import RationalAbel6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}
variable [Fact p.Prime]


open Real

theorem new_prime (hp : 6400≤p) (ho : p%2=1) (hl : 1000≤L) (he : 10^24≤log L)
    (h₁ : L^270<p) (h₂ : p≤L^512) :
    ∃ q, Sieve.Eligible p q ∧ q≤L^144 := by
  have hl' : 0<L := by omega
  have hx := lt_of_le_of_lt (Nat.pow_le_pow_right hl' (by decide : 144≤270)) h₁
  by_contra! h
  obtain ⟨b,hb⟩ := transfer hl' he hx (fun q hq h' => (h q h').not_ge hq)
  have ha : L^136≤L^144 := Nat.pow_le_pow_right hl' (by decide)
  have hk := (amp_cost he).1
  have hab := abel_aux (f:=probe p b) hk (by positivity) ha
    (fun _ hi hj => cancellation hp ho hl he h₁ h₂ hi hj b)
  have hu : amp L*total (probe p b) (L^144)/(L^144:ℕ) ≤ 4 := by
    rw [div_le_iff₀ (by positivity : 0<((L^144:ℕ):ℝ))]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hk).trans
      (cancellation hp ho hl he h₁ h₂ ha le_rfl b)
  have hw := mul_le_mul_of_nonneg_left hb hk
  simp only [Nat.cast_pow,log_pow] at hab
  norm_num at hab
  unfold amp at hw hab hu
  rw [Nat.cast_pow] at hu
  linarith only [hw,hab,hu,he]

end FourSquareRefinement.RationalSum
