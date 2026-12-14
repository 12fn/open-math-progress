namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def ExpBound (p : PowerSeries ℝ) : Prop := ∃ C : ℝ, 0≤C ∧ ∃ k : ℕ,
  ∀ n, |coeff n p|≤C*((n:ℝ)+1)^k*7^n

lemma ExpBound.of_bound {p : PowerSeries ℝ} (C : ℝ) (hC : 0≤C) (h : ∀ n, |coeff n p|≤C*7^n) : ExpBound p :=
  ⟨C,hC,0,by simpa using h⟩
lemma ExpBound.of_absLE {p q : PowerSeries ℝ} (h : AbsCoeffLE p q) (hq : ExpBound q) : ExpBound p := by
  obtain ⟨C,hC,k,hk⟩ := hq
  exact ⟨C,hC,k,fun n => (h n).trans ((le_abs_self _).trans (hk n))⟩
lemma ExpBound.neg {p : PowerSeries ℝ} (hp : ExpBound p) : ExpBound (-p) := by
  simpa only [ExpBound,map_neg,abs_neg] using hp
lemma ExpBound.add {p q : PowerSeries ℝ} (hp : ExpBound p) (hq : ExpBound q) : ExpBound (p+q) := by
  obtain ⟨C,hC,k,hk⟩ := hp
  obtain ⟨D,hD,l,hl⟩ := hq
  refine ⟨C+D,add_nonneg hC hD,k+l,fun n => ?_⟩
  have hn : (1:ℝ)≤n+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hk' : ((n:ℝ)+1)^k≤((n:ℝ)+1)^(k+l) := pow_le_pow_right₀ hn (by omega)
  have hl' : ((n:ℝ)+1)^l≤((n:ℝ)+1)^(k+l) := pow_le_pow_right₀ hn (by omega)
  rw [map_add]
  calc
    _ ≤ |coeff n p|+|coeff n q| := abs_add_le _ _
    _ ≤ C*((n:ℝ)+1)^k*7^n+D*((n:ℝ)+1)^l*7^n := add_le_add (hk n) (hl n)
    _ ≤ (C+D)*((n:ℝ)+1)^(k+l)*7^n := by nlinarith [mul_le_mul_of_nonneg_left hk' hC,mul_le_mul_of_nonneg_left hl' hD,show (0:ℝ)≤7^n by positivity]
lemma ExpBound.sub {p q : PowerSeries ℝ} (hp : ExpBound p) (hq : ExpBound q) : ExpBound (p-q) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg
lemma ExpBound.mul {p q : PowerSeries ℝ} (hp : ExpBound p) (hq : ExpBound q) : ExpBound (p*q) := by
  obtain ⟨C,hC,k,hk⟩ := hp
  obtain ⟨D,hD,l,hl⟩ := hq
  refine ⟨C*D,mul_nonneg hC hD,k+l+1,fun n => ?_⟩
  rw [coeff_mul_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), |coeff i p| * |coeff (n-i) q| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (s:=Finset.range (n+1)) (f:=fun i => coeff i p*coeff (n-i) q)
    _ ≤ ∑ i ∈ Finset.range (n+1), C*D*((n:ℝ)+1)^(k+l)*7^n := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i≤n := by simpa using Finset.mem_range.mp hi
      have hi' : (i:ℝ)≤n := by exact_mod_cast hin
      have hni : ((n-i:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n i
      calc
        _ ≤ (C*((i:ℝ)+1)^k*7^i)*(D*((n-i:ℕ)+1)^l*7^(n-i)) :=
          mul_le_mul (hk i) (hl (n-i)) (abs_nonneg _) (by positivity)
        _ ≤ (C*((n:ℝ)+1)^k*7^i)*(D*((n:ℝ)+1)^l*7^(n-i)) := by
          apply mul_le_mul
          · gcongr
          · gcongr
          · positivity
          · positivity
        _ = C*D*((n:ℝ)+1)^(k+l)*7^n := by
          rw [pow_add,show n=i+(n-i) by omega,pow_add]
          simp only [Nat.add_sub_cancel_left]
          ring
    _ = C*D*((n:ℝ)+1)^(k+l+1)*7^n := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      ring
lemma ExpBound.C (c : ℝ) : ExpBound (PowerSeries.C c) := by
  apply ExpBound.of_bound |c| (abs_nonneg _)
  intro n
  cases n <;> simp [coeff_C,abs_nonneg]
lemma ExpBound.X : ExpBound (X:PowerSeries ℝ) := by
  apply ExpBound.of_bound 1 (by norm_num)
  intro n
  simp only [coeff_X]
  split_ifs with hn
  · subst n; norm_num
  · norm_num
lemma ExpBound.pow {p : PowerSeries ℝ} (hp : ExpBound p) (k : ℕ) : ExpBound (p^k) := by
  induction k with
  | zero => simpa using ExpBound.C 1
  | succ k ih => simpa only [pow_succ] using ih.mul hp
lemma ExpBound.polynomial (P : Polynomial ℝ) : ExpBound (P.eval₂ PowerSeries.C PowerSeries.X) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial k c => simpa using (ExpBound.C c).mul (ExpBound.X.pow k)
lemma ExpBound.geom (r : ℝ) (hr : |r|≤7) : ExpBound (mk (fun n => r^n)) := by
  apply ExpBound.of_bound 1 (by norm_num)
  intro n
  simp only [coeff_mk,abs_pow,one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hr n

lemma ExpBound.limit_zero {p : PowerSeries ℝ} (hp : ExpBound p) : CoeffLimit p 0 := by
  obtain ⟨C,hC,k,hk⟩ := hp
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (k+1) (r:=(7/8:ℝ)) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have ht' := ht.const_mul (C*(8/7))
  simp only [mul_zero] at ht'
  refine squeeze_zero_norm ?_ ht'
  · intro n
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_of_pos (by positivity : (0:ℝ)<8^n)]
    calc
      _ ≤ (n:ℝ)*(C*((n:ℝ)+1)^k*7^n)/8^n := by gcongr; exact hk n
      _ ≤ ((n:ℝ)+1)*(C*((n:ℝ)+1)^k*7^n)/8^n := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ = _ := by simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ,div_pow]; ring

end
end A264946Proof
