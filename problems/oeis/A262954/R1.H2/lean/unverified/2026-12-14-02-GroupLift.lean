import ThinBands

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

variable {K C E F : ℕ}

structure Cluster (S : Finset ℕ) (Z P Q : ℕ) : Prop where
  start : Z<P
  prime : ∀ p∈S, p.Prime
  inside : ∀ p∈S, P≤p ∧ p≤Q

theorem Cluster.inj (g₀ : Cluster S Z P Q) (C D : ℕ) :
    Set.InjOn joinPd ↑(S ×ˢ Icc C D) := by
  rintro ⟨p,d⟩ h₁ ⟨q,e⟩ _ he
  have hp : p.Prime := g₀.prime _ (mem_product.mp h₁).1
  simp [joinPd] at he
  obtain ⟨he,rfl⟩ := he
  rw [Nat.eq_of_mul_eq_mul_left hp.pos he]

theorem Cluster.mem (g₀ : Cluster S Z P Q) (hc : 0<C) (D : ℕ) :
    (S ×ˢ Icc C D).image joinPd ⊆ space (P*C) (Q*D) Z := by
  rintro _ h
  obtain ⟨⟨p,d⟩,hpd,rfl⟩ := mem_image.mp h
  obtain ⟨hp,hd⟩ := mem_product.mp hpd
  have hpr := g₀.prime _ hp
  obtain ⟨hp₀,hp₁⟩ := g₀.inside _ hp
  obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
  have hd' : 0<d := hc.trans_le hd₀
  have hp' : 0<p := hpr.pos
  apply mem_sigma.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.mul_le_mul hp₀ hd₀,Nat.mul_le_mul hp₁ hd₁⟩,
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,dvd_mul_right p d,by
      change p*d≠0;positivity⟩,?_⟩⟩
  exact g₀.start.trans_le hp₀

theorem Cluster.lift (g₀ : Cluster S Z P Q) (hz : 1<Z) (hc : 0<C)
    (hl : Q*D≤Z^K) (n : ℕ) :
    fuel n S*bulk (unram n) C D ≤ (4*K:ℝ) * bulk (unram n) (P*C) (Q*D) := by
  have hs := g₀.mem hc D
  have hh := factor_cost hz (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) g₀.start) hc) hl n
  have ht := (sum_le_sum_of_subset_of_nonneg (f:=fun z : Σ _ : ℕ, ℕ => surplus n z.1/(z.1:ℝ)) hs
    (fun _ _ _ => div_nonneg (surplus_nn _ _) (by positivity))).trans hh
  rw [sum_image (g₀.inj C D),sum_product] at ht
  rw [mul_assoc 4]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤4))
  rw [fuel,sum_mul,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [bulk,mul_sum,mul_sum]
  apply sum_le_sum
  intro d hd
  have hd' := lt_of_lt_of_le hc (mem_Icc.mp hd).1
  have ha := prime_overlap (g₀.prime p hp) hd' n
  change surplus n p/p*(surplus n d/d) ≤ 4*(surplus n (p*d)/(↑(p*d:ℕ):ℝ))
  rw [Nat.cast_mul,div_mul_div_comm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ha (by positivity)

end
end A262954.LogMean

