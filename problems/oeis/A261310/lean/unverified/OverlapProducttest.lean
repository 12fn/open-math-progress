import WeightPairs
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {k m M : ℕ}

def overlapProduct (S : Finset ℕ) :=
    ∏ i ∈ S, ∏ j ∈ S.erase i, (g i).gcd (g j)

theorem overlap_divides (k : ℕ) (hm : 0 < M) (hf : ∀ i ∈ S, g i ∣ M) :
    (∏ i ∈ S, g i)^(2*k) ∣ M^(k*(k+1)) * overlapProduct S := by
  have hp (i) (_ : i ∈ S) : g i ≠ 0 := (g_positive i).ne'
  have hg (i) (j) (_ : j ∈ S.erase i) : Nat.gcd (g i) (g j) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (g_positive i)).ne'
  have h1 := prod_ne_zero_iff.mpr hp
  have h2 (i) (_ : i ∈ S) := prod_ne_zero_iff.mpr (hg i)
  have h3 := prod_ne_zero_iff.mpr h2
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ h1) (mul_ne_zero (pow_ne_zero _ hm.ne') h3)).mp
  apply Finsupp.le_def.mpr
  intro p
  unfold overlapProduct
  rw [Nat.factorization_pow,Nat.factorization_mul (pow_ne_zero _ hm.ne') h3,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
    Nat.factorization_prod_apply hp,Nat.factorization_prod_apply h2]
  apply le_trans (overlap_cost (S:=S) (A:=M.factorization p) k (fun i => (g i).factorization p)
    (fun i hi => Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd (hp i hi) hm.ne').mpr (hf i hi)) p))
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i hi
  rw [Nat.factorization_prod_apply (hg i)]
  apply sum_le_sum
  intro j hj
  rw [Nat.factorization_gcd (g_positive i).ne' (g_positive j).ne']
  exact le_rfl

theorem overlap_pos (S : Finset ℕ) : 0 < overlapProduct S :=
  prod_pos fun i _ => prod_pos fun j _ => Nat.gcd_pos_of_pos_left _ (g_positive i)

theorem Cycle.overlap_time (h : Cycle b n) (hs : S ⊆ events b n) :
    overlapProduct S ≤ (T b n)^((S.card-1)*S.card) := by
  have hh (i) (hi : i ∈ S) : (∏ j ∈ S.erase i, (g i).gcd (g j)) ≤ (T b n)^(S.card-1) := by
    have hp := prod_le_prod' (s:=S.erase i) (fun j hj =>
      span_gcd (span_all (D:=T b n) le_rfl) h.duration_one (hs hi) (hs (mem_erase.mp hj).2)
        (Ne.symm (mem_erase.mp hj).1))
    rwa [prod_const,card_erase_of_mem hi] at hp
  have hh' := prod_le_prod' hh
  rwa [prod_const,←pow_mul] at hh'

end ZeroSpacing

