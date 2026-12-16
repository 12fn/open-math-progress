import ExcessLocal

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open scoped ArithmeticFunction.vonMangoldt
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_ne_zero_iff vonMangoldt_sum)

theorem surplus_pp (hp : p.Prime) (hk : 0<k) (hd : 0<d) (n : ℕ) :
    surplus n (p^k*d) ≤ 4*surplus n d := by
  by_cases hc : p.Coprime d
  · rw [(surplus_mult n).map_mul_of_coprime (hc.pow_left k),surplus_const hp hk]
    exact mul_le_mul_of_nonneg_right (surplus_le hp n) (surplus_nn _ _)
  let i := d.factorization p
  let m := d/p^i
  have hi : 0 < i := by
    have hd' := not_not.mp (fun h => hc (hp.coprime_iff_not_dvd.mpr h))
    exact (hp.pow_dvd_iff_le_factorization hd.ne').mp (by rwa [pow_one])
  have h : p.Coprime m := Nat.coprime_ordCompl hp hd.ne'
  have he : p^i*m=d := Nat.ordProj_mul_ordCompl_eq_self d p
  rw [← he,← mul_assoc,← pow_add,(surplus_mult n).map_mul_of_coprime (h.pow_left _),
    (surplus_mult n).map_mul_of_coprime (h.pow_left _),surplus_const hp hi,
    surplus_const hp (by omega : 0<k+i)]
  exact le_mul_of_one_le_left (mul_nonneg (surplus_nn n p) (surplus_nn n m)) (by norm_num)

def reserve (n X : ℕ) := avg (surplus n) X
def moment (n X : ℕ) := ∑ d∈Icc 1 X, surplus n d/d * log d

theorem reserve_nn (n X : ℕ) : 0≤reserve n X := by
  unfold reserve avg
  exact sum_nonneg fun _ _ => div_nonneg (surplus_nn _ _) (by positivity)

theorem reserve_mono (h : Y≤X) (n : ℕ) : reserve n Y ≤ reserve n X :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
    (fun _ _ _ => div_nonneg (surplus_nn _ _) (by positivity))

theorem reserve_one (hx : 0<X) (n : ℕ) : 1≤reserve n X := by
  apply le_trans _ (reserve_mono hx n)
  simp [reserve,avg,(surplus_mult n).1]

theorem moment_upper (n X : ℕ) :
    moment n X ≤ 4 * ∑ q∈Icc 1 X, Λ q/q * reserve n (X/q) := by
  have h := Arc.hyp_sum X (fun q k => Λ q/q * (surplus n k/k))
  rw [show (∑ q∈Icc 1 X, Λ q/q * reserve n (X/q)) =
      ∑ q∈Icc 1 X,∑ k∈Icc 1 (X/q), Λ q/q * (surplus n k/k) by
        simp only [reserve,avg,mul_sum],← h,mul_sum,moment]
  apply sum_le_sum
  intro d hd
  have hd₀ := (mem_Icc.mp hd).1
  rw [← vonMangoldt_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro q hq
  by_cases hz : Λ q=0
  · rw [hz];ring_nf;exact le_rfl
  have he := (Nat.mem_divisors.mp hq).1
  have hq₀ := Nat.pos_of_dvd_of_pos he hd₀
  have hm := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd he) hd₀
  have hs : surplus n d ≤ 4 * surplus n (d/q) := by
    conv_lhs => rw [← Nat.mul_div_cancel' he]
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff q).mp (vonMangoldt_ne_zero_iff.mp hz)
    exact surplus_pp hp hk hm n
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs
    (Nat.cast_nonneg d)) vonMangoldt_nonneg).trans_eq
  have he' : (d:ℝ)=q*↑(d/q:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' he).symm
  rw [he']
  ring

end
end A262954.LogMean

