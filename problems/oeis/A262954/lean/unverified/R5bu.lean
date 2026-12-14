import R5bt
open OMA.S_oeis_a262954
namespace A262954
namespace Plenty
open Finset Sift
noncomputable section
open scoped Classical

def Few (n : ℕ) := (a n)^100000000 ≤ n^24999999

def exceptions (X : ℕ) := {n ∈ range X | Few (n+1)}

theorem few_count {K n : ℕ} (hk : 40 ≤ K) (hn : n ≤ K^4000000002) (hf : Few n) :
    a n ≤ K^999999990 := by
  apply le_of_not_gt
  intro hh
  have he := Nat.pow_lt_pow_left hh (by decide : 100000000 ≠ 0)
  apply (he.trans_le (hf.trans (Nat.pow_le_pow_left hn 24999999))).not_ge
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem size_count {K n E : ℕ} (hk : 40 ≤ K) (hn : n ≤ K^4000000002) (he : E ≤ K)
    (hf : Few n) : 40*E*a n ≤ K^1000000000 := by
  apply (Nat.mul_le_mul (Nat.mul_le_mul hk he) (few_count hk hn hf)).trans
  rw [← sq,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem starter {w K H : ℕ} (hw : 4096 ≤ w) (hK : K=2^w) (hk : 400000001 ≤ K)
    (hh : H=K^1000000000) :
    ∃ T : Finset ℕ, ∃ E ≤ K, Icc 1 (K^2048) ⊆ T ∧
      ∀ n D : ℕ, H^4 ≤ n → (8*n).sqrt ≤ D → n ≤ K^4000000002 → Few n →
        8*(E:ℝ)*Arc.part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  let j := Nat.log 2 w
  have hj : 12 ≤ j := Nat.le_log_of_pow_le (by decide) hw
  have hp : 0 < K := by omega
  have hl : 2^j ≤ w := Nat.pow_log_le_self _ (by omega)
  have hu : w < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have he : 2^(120*(j+12)+1) ≤ K := by rw [hK]; exact Nat.pow_le_pow_right (by decide) ((Moment.size_j hj).trans hl)
  have hc : K^2048 ≤ cutoff (j+12) := by
    rw [hK,← pow_mul,cutoff,pow_add]
    rw [pow_succ] at hu
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc' : cutoff (j+12) ≤ K^4096 := by
    rw [hK,← pow_mul,cutoff,pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hl)
  obtain ⟨T,ht,_,ht'⟩ := Plenty.thin_tail (j+12)
  refine ⟨T,_,he,(Icc_subset_Icc_right hc).trans ht,?_⟩
  have hsize : 32*2^(120*(j+12)+1)*((cutoff (j+12))^65260)^2 ≤ H := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 32 ≤ K) he)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc' 65260) 2)).trans
    rw [hh,← pow_mul,← pow_mul,← sq K,← pow_add]
    exact Nat.pow_le_pow_right hp (by decide)
  intro n D hn hd hu' hf
  push_cast
  exact ht' n H D hn hsize hd (hh.symm ▸ size_count (by omega) hu' he hf)
end
end Plenty


end A262954
