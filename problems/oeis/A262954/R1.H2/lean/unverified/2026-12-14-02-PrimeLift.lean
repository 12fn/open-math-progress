import PrimeOverlap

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

def cloud (Z i j : ℕ) := (Ioc (Z^i) (Z^j)).filter Nat.Prime
def joinPd (z : ℕ×ℕ) : Σ _ : ℕ, ℕ := ⟨z.1*z.2,z.1⟩

theorem joinPd_inj (Z i j C D : ℕ) :
    Set.InjOn joinPd ↑(cloud Z i j ×ˢ Icc C D) := by
  rintro ⟨p,d⟩ h₁ ⟨q,e⟩ h₂ he
  have hp : p.Prime := (mem_filter.mp (mem_product.mp h₁).1).2
  simp [joinPd] at he
  obtain ⟨he,rfl⟩ := he
  rw [Nat.eq_of_mul_eq_mul_left hp.pos he]

theorem joinPd_mem (hz : 1<Z) (hi : 0< i) (C D : ℕ) :
    (cloud Z i j ×ˢ Icc (Z^C) (Z^D)).image joinPd ⊆
    space (Z^(i+C)) (Z^(j+D)) Z := by
  rintro _ h
  obtain ⟨⟨p,d⟩,hpd,rfl⟩ := mem_image.mp h
  obtain ⟨hp,hd⟩ := mem_product.mp hpd
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  obtain ⟨hp₀,hp₁⟩ := mem_Ioc.mp hp
  obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
  change Z^C≤d at hd₀
  have hd' : 0<d := lt_of_lt_of_le (by positivity) hd₀
  have hp' : 0<p := hpr.pos
  rw [space,pow_add,pow_add]
  apply mem_sigma.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.mul_le_mul hp₀.le hd₀,Nat.mul_le_mul hp₁ hd₁⟩,
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,dvd_mul_right p d,by
      change p*d≠0;positivity⟩,?_⟩⟩
  exact lt_of_le_of_lt (Nat.le_self_pow hi.ne' _) hp₀

set_option maxHeartbeats 1000000 in
theorem mass_shift (hz : 1<Z) (hi : 0< i) (hl : j+D≤K) (n C : ℕ) :
    fuel n (cloud Z i j)*bulk (unram n) (Z^C) (Z^D) ≤
      (4*K:ℝ) * bulk (unram n) (Z^(i+C)) (Z^(j+D)) := by
  have hs := joinPd_mem (j:=j) hz hi C D
  have hh := factor_cost hz (show 0<Z^(i+C) by positivity)
    (Nat.pow_le_pow_right (by omega : 0<Z) hl) n
  have ht := (sum_le_sum_of_subset_of_nonneg (f:=fun z : Σ _ : ℕ, ℕ => surplus n z.1/(z.1:ℝ)) hs
    (fun _ _ _ => div_nonneg (surplus_nn _ _) (by positivity))).trans hh
  rw [sum_image (joinPd_inj Z i j (Z^C) (Z^D)),sum_product] at ht
  rw [mul_assoc 4]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤4))
  rw [fuel,sum_mul,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [bulk,mul_sum,mul_sum]
  apply sum_le_sum
  intro d hd
  have hd' := lt_of_lt_of_le (show 0<Z^C by positivity) (mem_Icc.mp hd).1
  have ha := prime_overlap (mem_filter.mp hp).2 hd' n
  change surplus n p/p*(surplus n d/d) ≤ 4*(surplus n (p*d)/(↑(p*d:ℕ):ℝ))
  rw [Nat.cast_mul,div_mul_div_comm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ha (by positivity)

end
end A262954.LogMean

