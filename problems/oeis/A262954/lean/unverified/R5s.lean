import R5r
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
variable (L : LocalWeights)

theorem cost_generic (g₀ : Ready Y N) (W : ℝ) :
    100 * costBound Y N W * B N ≤ Real.exp (W+0.006*Real.log N) := by
  have hb := B_pos N
  rw [← Real.log_le_log_iff (by have := cost_pos Y N W; positivity)
    (Real.exp_pos _),Real.log_exp,costBound,
    show (100:ℝ)*(2*3^Y*Real.exp W*B N)*B N = 200*3^Y*Real.exp W*B N^2 by ring,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp,Real.log_pow,Nat.cast_ofNat]
  linarith only [g₀.loss,B_log g₀.pos g₀.log]

theorem control_tally (g₀ : Ready Y N) (hx : start h ≤ x)
    (hxw : x * 1.001 * Real.log N ≤ 25*W) (ht : Real.exp (W+0.006*Real.log N) ≤ t)
    (hk : ∀ p ∈ primes N, p.Coprime k) (hh : |(H:ℝ)-t| ≤ 2) (a : ℕ) :
    dir h (tally L N a k H - t*density L N) ≤
      t * (25 * profile h x / x + 0.01) * density L N := by
  have hp : 0 < Real.log Y := by linarith [log_huge g₀.large]
  have hc := coeff_pos hp
  have hpos : 0 < x := by
    have : (25:ℝ) ≤ start h := by exact_mod_cast start_big h
    linarith
  have ha : x ≤ level (coeff Y) N W := by
    rw [level,le_div_iff₀ (B_pos _),le_div_iff₀ hc]
    linarith only [hxw,mul_le_mul_of_nonneg_left (scale_hi g₀.base g₀.large g₀.above) hpos.le]
  have hw := level_forces hc (hx.trans ha)
  have ht' := (Real.exp_pos _).trans_le ht
  have he := sieve (complete L) hc g₀.above (fun _ => scale_lo g₀.base g₀.large)
    h W (hx.trans ha) a k H hk t ht'.le hh
  rw [norm_count,transfer] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (density_pos L N).le
  have hr : allowance h (coeff Y) N W * B N ≤ 25 * profile h x / x := by
    rw [allowance,div_eq_mul_inv _ W,le_div_iff₀ hpos]
    have h₁ := mul_le_mul_of_nonneg_right ha (div_nonneg hc.le hw.le)
    rw [level_scaled hc hw,le_div_iff₀ (B_pos _)] at h₁
    rw [div_eq_mul_inv] at h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ (profile_nn (hx.trans ha)),profile_anti hx ha]
  linarith only [(cost_generic g₀ W).trans ht,mul_le_mul_of_nonneg_left hr ht'.le]

theorem tally_lower (g₀ : Ready Y N) (ht : Real.exp (2.09*Real.log N) ≤ t)
    (hk : ∀ p ∈ primes N, p.Coprime k) (hh : |(H:ℝ)-t| ≤ 2) (a : ℕ) :
    0.01*t*density L N ≤ tally L N a k H := by
  have h₁ := control_tally L g₀ (h:=false) (x:=52) (W:=2.084*Real.log N)
    (by norm_num [start]) (by linarith only [log_huge g₀.log])
    (by rw [show 2.084*Real.log N+0.006*Real.log N = 2.09*Real.log N by ring]; exact ht : 
      Real.exp (2.084*Real.log N + 0.006*Real.log N) ≤ t) hk hh a
  rw [dir,if_neg (by decide : ¬false = true)] at h₁
  have ht' := (Real.exp_pos _).trans_le ht
  have hu := profile_target le_rfl
  linarith only [h₁,mul_le_mul_of_nonneg_right hu
    (mul_pos ht' (density_pos L N)).le,mul_pos ht' (density_pos L N)]


theorem first_node : node true 25 ≤ 2.69 := by
  have ht : val true 25 = 269000000 := by decide +kernel
  norm_num [node,ht]

theorem tally_upper (g₀ : Ready Y N) (ht : Real.exp (1.007*Real.log N) ≤ t)
    (hk : ∀ p ∈ primes N, p.Coprime k) (hh : |(H:ℝ)-t| ≤ 2) (a : ℕ) :
    tally L N a k H ≤ 3.7*t*density L N := by
  have h₁ := control_tally L g₀ (h:=true) (x:=25) (W:=1.001*Real.log N)
    (by norm_num [start]) (by linarith only)
    (by rw [show 1.001*Real.log N+0.006*Real.log N = 1.007*Real.log N by ring]; exact ht :
      Real.exp (1.001*Real.log N + 0.006*Real.log N) ≤ t) hk hh a
  rw [dir,if_pos rfl] at h₁
  have ht' := (Real.exp_pos _).trans_le ht
  have hu := profile_nat true (by decide : 25 ≤ 200)
  rw [Nat.cast_ofNat] at hu
  linarith only [h₁,mul_le_mul_of_nonneg_right (hu.trans_le first_node)
    (mul_pos ht' (density_pos L N)).le]

theorem progression (g₀ : Ready Y N) (hp : p ∈ primes p) (hn : N < p)
    (ht : Real.exp (1.007*Real.log N) ≤ (H:ℝ)/p) (hj : j < p) (a : ℕ) :
    ∑ i ∈ range H with (a+2*i)%p=j, value L N (a+2*i) ≤
      3.7*((H:ℝ)/p)*density L N := by
  obtain ⟨r,hr,he⟩ := index_residue (a:=a) (prime_odd hp) hj
  simp only [he,sum_class _ _ _ _ hr]
  exact tally_upper L g₀ ht (fun q hq => Nat.coprime_mul_iff_right.mpr
    ⟨prime_odd hq,before hp hn hq⟩) ((len_real (mem_primes.mp hp).1.pos).trans (by norm_num)) _

end
end Linear



end A262954
