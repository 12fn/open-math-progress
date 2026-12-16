import Dyad
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

def block (n H B : ℕ) := 18 ≤ H ∧ (5*H)^4 < n ∧ n ≤ (5*(H+1))^4 ∧
  B^288 ≤ H ∧ H < (B+1)^288

lemma block_exists {n : ℕ} (hn : 67108864 ≤ n) : ∃ H B,block n H B := by
  obtain ⟨H,_,h⟩ := set_size hn
  obtain ⟨B,hB,hB'⟩ := pick_level (fun u => u^288) H (by simp)
    ⟨H+1,lt_of_lt_of_le (by omega : H < H+1) (Nat.le_self_pow (by decide) _)⟩
  exact ⟨H,B,h.1,h.2.1,h.2.2.1,hB,hB'⟩

lemma block_top {n H B : ℕ} (h : block n H B) :
    8*n+1 ≤ 5001*(H+1)^4 := by
  have hu := h.2.2.1
  rw [mul_pow] at hu
  have ht : 0 < (H+1)^4 := by positivity
  norm_num at hu
  omega

lemma edge_high {n H B : ℕ} (h : block n H B) (hl : 100000 ≤ H) :
    8*n+1 < (edge B H + 1)^10 := by
  apply lt_of_le_of_lt (block_top h)
  unfold edge
  rcases le_total (floorP B ^ 128) (H/100) with h1|h1
  · rw [min_eq_left h1]
    have hz : 7 ≤ floorP B := le_max_left ..
    have h2 : H+1 ≤ (floorP B)^288 := h.2.2.2.2.trans_le (Nat.pow_le_pow_left (le_max_right ..) _)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4))
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (Nat.le_succ _) 10)
    rw [←pow_mul,←pow_mul,show 128*10 = 128+288*4 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hz 128)) (by positivity)
  · rw [min_eq_right h1]
    have h2 : H+1 ≤ 100*(H/100+1) := by omega
    have h3 : 1000 ≤ H/100+1 := by omega
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4))
    rw [mul_pow,←mul_assoc,show 10 = 6+4 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left h3 6)) (by positivity)

open scoped Classical
def distinct (m : ℕ) := m.primeFactors.filter Inert

lemma distinct_large {m J k : ℕ} (hm : 0 < m) (hu : m < (J+1)^k) :
    ((distinct m).filter fun p => J < p).card < k := by
  let s := (distinct m).filter fun p => J < p
  have hs : s ⊆ m.primeFactors :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hd : (∏ p ∈ s,p) ∣ m := by
    apply Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hs)
    exact Nat.prod_primeFactors_dvd m
  have he : (J+1)^s.card ≤ ∏ p ∈ s,p := by
    rw [←prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (mem_filter.mp hp).2)
  exact lt_of_not_ge (fun h => hu.not_ge ((Nat.pow_le_pow_right (by omega : 0 < J+1) h).trans
    (he.trans (Nat.le_of_dvd hm hd))))

end
end A270706.Grid
