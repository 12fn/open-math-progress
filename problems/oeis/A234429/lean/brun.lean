import sieve_weights

open Finset
namespace A234429

lemma sieve_count_lower (a d L r : ℕ) (S : Finset ℕ)
    (hpr : ∀ p∈S, Nat.Prime p) (hc : ∀ p∈S, d.Coprime p) (hr : Odd r)
    (hmiss : ∀ i<L, ∃ p∈S, p∣a+d*i) :
    (L:ℝ)*(∑ T∈smallSets S r, signedWeight T) ≤ (smallSets S r).card := by
  classical
  let U := smallSets S r
  have hrow (i : ℕ) (hi : i∈range L) :
      (∑ T∈U, if rowProduct T∣a+d*i then (-1:ℝ)^T.card else 0) ≤ 0 := by
    obtain ⟨p,hp,hd⟩ := hmiss i (mem_range.mp hi)
    exact (bonferroni_row S r (a+d*i) hpr hr).trans_eq (if_neg (fun h => h p hp hd))
  have htotal : (∑ T∈U, (-1:ℝ)^T.card*(divisorCount a d L (rowProduct T):ℝ)) ≤ 0 := calc
    _ = ∑ T∈U, ∑ i∈range L, if rowProduct T∣a+d*i then (-1:ℝ)^T.card else 0 := by
      apply sum_congr rfl
      intro T _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ = _ := sum_comm
    _ ≤ ∑ _i∈range L, (0:ℝ) := sum_le_sum (fun i hi => hrow i hi)
    _ = 0 := by simp
  have hterm (T : Finset ℕ) (hT : T∈U) :
      (L:ℝ)*signedWeight T ≤ (-1:ℝ)^T.card*divisorCount a d L (rowProduct T)+1 := by
    have hsub := (mem_smallSets.mp hT).1
    have hm : 0 < rowProduct T := prod_pos (fun p hp => (hpr p (hsub hp)).pos)
    have hcop : d.Coprime (rowProduct T) := Nat.Coprime.prod_right (fun p hp => hc p (hsub hp))
    have he := divisorCount_approx a d L (rowProduct T) hm hcop
    have hW : inverseWeight T = (rowProduct T:ℝ)⁻¹ := by simp [inverseWeight,rowProduct]
    have he' := (abs_le.mp he)
    have hsign := neg_one_pow_eq_or ℝ T.card
    rw [signedWeight,hW,← div_eq_mul_inv] <;>
      rcases hsign with hh|hh <;> rw [hh] <;> ring_nf at * <;> linarith
  calc
    _ = ∑ T∈U, (L:ℝ)*signedWeight T := by rw [mul_sum]
    _ ≤ ∑ T∈U, ((-1:ℝ)^T.card*divisorCount a d L (rowProduct T)+1) :=
      sum_le_sum hterm
    _ = _ := by rw [sum_add_distrib]; simp [U]
    _ ≤ _ := add_le_of_nonpos_left htotal

theorem sieve_survivor (a d L z r : ℕ) (hcop : a.Coprime d) (hr : Odd r)
    (h : (r+1:ℕ)*((z+1:ℝ)^r) < (L:ℝ)*(1/(z+1:ℝ)-(z+2:ℝ)^2/2^r)) :
    ∃ i<L, ∀ p : ℕ, Nat.Prime p → p≤z+1 → ¬p∣a+d*i := by
  let S := (Nat.primesLE (z+1)).filter (fun p => ¬p∣d)
  have hS {p : ℕ} (hp : p∈S) := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hpr (p : ℕ) (hp : p∈S) := (hS hp).2
  have hcoprime (p : ℕ) (hp : p∈S) : d.Coprime p :=
    ((hpr p hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2).symm
  have hcard : S.card≤z+1 := by
    calc
      _ ≤ (Finset.Icc 1 (z+1)).card := Finset.card_le_card (fun p hp => mem_Icc.mpr ⟨(hpr p hp).pos,(hS hp).1⟩)
      _ = _ := by simp
  by_contra! hn
  have hmiss (i : ℕ) (hi : i<L) : ∃ p∈S, p∣a+d*i := by
    obtain ⟨p,hp,hpz,hdv⟩ := hn i hi
    have hd : ¬p∣d := by
      intro hd
      have ha := (Nat.dvd_add_left (dvd_mul_of_dvd_left hd i)).mp hdv
      have h1 := Nat.dvd_gcd ha hd
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpz,hp⟩,hd⟩,hdv⟩
  have huh := sieve_count_lower a d L r S hpr hcoprime hr hmiss
  have hh := sieve_tail z r S (fun p hp => ⟨(hpr p hp).two_le,(hS hp).1⟩)
  have h2 := smallSets_card_bound S r (z+1) hcard (by omega)
  have h3 : ((smallSets S r).card:ℝ) ≤ (r+1:ℕ)*(z+1:ℝ)^r := by exact_mod_cast h2
  exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg L)) (huh.trans h3))) h
end A234429
