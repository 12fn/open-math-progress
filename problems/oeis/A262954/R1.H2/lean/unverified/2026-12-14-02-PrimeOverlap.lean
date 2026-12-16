import LocalAnomaly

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

theorem prime_overlap (hp : p.Prime) (hd : 0<d) (n : ℕ) :
    surplus n p*surplus n d ≤ 4*surplus n (p*d) := by
  by_cases hc : p.Coprime d
  · rw [(surplus_mult n).map_mul_of_coprime hc]
    exact le_mul_of_one_le_left (mul_nonneg (surplus_nn _ _) (surplus_nn _ _)) (by norm_num)
  have hdiv := not_not.mp fun h => hc (hp.coprime_iff_not_dvd.mpr h)
  let i := d.factorization p
  let m := d/p^i
  have hi : 0< i := (hp.pow_dvd_iff_le_factorization hd.ne').mp (by rwa [pow_one])
  have h : p.Coprime m := Nat.coprime_ordCompl hp hd.ne'
  have he : p^i*m=d := Nat.ordProj_mul_ordCompl_eq_self d p
  have hh : surplus n (p*d)=surplus n d := by
    rw [← he,← mul_assoc,← pow_succ',(surplus_mult n).map_mul_of_coprime (h.pow_left _),
      (surplus_mult n).map_mul_of_coprime (h.pow_left _),surplus_const hp hi,
      surplus_const hp (Nat.succ_pos i)]
  rw [hh]
  exact mul_le_mul_of_nonneg_right (surplus_le hp n) (surplus_nn n d)

def largeFactors (Z d : ℕ) := d.primeFactors.filter fun p => Z<p

theorem factor_limit (hz : 1<Z) (hd : 0<d) (hh : d≤Z^K) :
    (largeFactors Z d).card ≤ K := by
  have h₁ : (∏ _p∈largeFactors Z d,Z) ≤ ∏ p∈largeFactors Z d,p :=
    prod_le_prod (fun _ _ => by omega) fun p hp => (mem_filter.mp hp).2.le
  rw [prod_const] at h₁
  have h₂ := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (show largeFactors Z d ⊆ d.primeFactors from filter_subset ..))
  apply (Nat.pow_le_pow_iff_right hz).mp
  exact h₁.trans ((Nat.le_of_dvd hd (h₂.trans (Nat.prod_primeFactors_dvd _))).trans hh)

def space (A B Z : ℕ) := (Icc A B).sigma (largeFactors Z)

theorem factor_cost (hz : 1<Z) (ha : 0<A) (hb : B≤Z^K) (n : ℕ) :
    ∑ z∈space A B Z,surplus n z.1/z.1 ≤ K * bulk (unram n) A B := by
  rw [space,sum_sigma,bulk,mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (factor_limit hz (ha.trans_le hd₁) (hd₂.trans hb)))
    (div_nonneg (surplus_nn _ _) (by positivity))

end
end A262954.LogMean

