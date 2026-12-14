import W4
open OMA.S_oeis_a262954
namespace A262954.Weights
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem upper (L : LocalWeights) (g : Setup Y Z N) (ht : 0 < t)
    (hu : Real.log t ≤ 3*Real.log N)
    (hk : ∀ p ∈ primes N, p.Coprime k) (hh : |(H:ℝ)-t| ≤ 2) (a : ℕ) :
    price N t * tally L N a k H ≤ 3.75 * Real.log N * t * density L N := by
  rcases le_total (1.01*Real.log N) (Real.log t) with hl|hl
  · exact long_upper L g.large ht hl hu hk hh a
  have hz := g.log
  have hv := density_pos L N
  rcases le_total (Real.log t) (0.02*Real.log N) with hh'|hh'
  · rw [price,max_eq_left (by linarith),zero_mul]
    positivity
  obtain ⟨m,hm,h₀,h₁,h₂⟩ := smaller g ht hh' hl
  have h₃ := tally_upper L h₀ h₁ (fun p hp => hk p (primes_mono hm hp)) hh a
  have h₄ := (tally_anti L hm a k H).trans h₃
  refine (mul_le_mul_of_nonneg_left h₄ (show 0 ≤ price N t from le_max_left ..)).trans ?_
  have he : price N t ≤ 1.01*Real.log (m+1:ℕ) := by rw [price,max_eq_right (by linarith)]; linarith
  have h₅ := mul_le_mul_of_nonneg_right he (density_pos L m).le
  linarith only [mul_le_mul_of_nonneg_left h₅ ht.le,
    mul_le_mul_of_nonneg_left (density_ratio L h₀ hm) ht.le,
    mul_pos (mul_pos hz ht) hv]

theorem upper_p (g : Setup Y Z N) (hw : (2*N^4)^4 ≤ n) (hp : p ∈ primes p) (hn : N < p) :
    price N ((↑(N^4:ℕ):ℝ) / p) * (∑ i ∈ clean n N (N^4), seen n i p) ≤
      3.75 * Real.log N * (↑(N^4:ℕ):ℝ) * volume n N * rate n p := by
  have h₀ := g.large.pos
  have h₁ := (mem_primes.mp hp).1.pos
  have hu : Real.log ((↑(N^4:ℕ):ℝ)/p) ≤ 3*Real.log N := by
    rw [Nat.cast_pow,Real.log_div (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_le_log (by exact_mod_cast h₀) (by exact_mod_cast hn.le : (N:ℝ) ≤ p)]
  rw [exact_sum hw hp,mul_sum]
  have h (j : ℕ) (hj : j ∈ blocked n p) :
      price N ((↑(N^4:ℕ):ℝ)/p) *
      (∑ i ∈ range (N^4) with (phase n + 2*i)%p=j, value (roots n) N (phase n + 2*i)) ≤
        3.75 * Real.log N * ((↑(N^4:ℕ):ℝ)/p) * volume n N := by
    obtain ⟨r,hr,he⟩ := index_residue (a:=phase n) (prime_odd hp)
      (mem_range.mp ((sparse_blocks n p hp).1 hj))
    simp only [he,sum_class _ _ _ _ hr]
    exact upper (roots n) g (by positivity) hu (fun q hq => Nat.coprime_mul_iff_right.mpr
      ⟨prime_odd hq,before hp hn hq⟩) ((len_real h₁).trans (by norm_num)) _
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,rate]
  exact le_of_eq (by ring)

end
end A262954.Weights
