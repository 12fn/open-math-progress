import Bucket
namespace FourSquareRefinement.Sieve
open Finset

lemma primeBand {p i s : ℕ} (hi : i<s) (hp : 2^(300*s) ≤ p) :
    299*s*#(bucket p i)*2^i ≤ 4*p := by
  have hlo (q : ℕ) (h : q ∈ bucket p i) : 2^(299*s) ≤ q := by
    have hu := (mem_filter.mp h).2
    have hh : (2:ℕ)^(299*s)*2^(i+1) ≤ 2^(300*s) := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr (by omega)
    exact le_of_mul_le_mul_right (hh.trans (by omega)) (by positivity : 0 < (2:ℕ)^(i+1))
  let t := 2*p/2^i
  have hpow : (2:ℕ)^(299*s*#(bucket p i)) ≤ 2^(2*t) := by
    calc
      _ = ∏ _ ∈ bucket p i, (2:ℕ)^(299*s) := by rw [prod_const,pow_mul]
      _ ≤ ∏ q ∈ bucket p i, q := prod_le_prod (fun _ _ => Nat.zero_le _) hlo
      _ ≤ ∏ q ∈ Nat.primesLE t, q := prod_le_prod_of_subset_of_one_le
        (filter_subset _ _) (fun _ _ => Nat.zero_le _) (fun _ ht _ => (Nat.mem_primesLE.mp ht).2.one_le)
      _ = primorial t := (primorial_eq_prod_primesLE t).symm
      _ ≤ 4^t := primorial_le_four_pow t
      _ = 2^(2*t) := by rw [pow_mul]; rfl
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
  have hu : t*2^i ≤ 2*p := Nat.div_mul_le_self _ _
  exact (Nat.mul_le_mul_right (2^i) hl).trans (by linarith)

variable {p : ℕ} [Fact p.Prime]

lemma bandCount {i s : ℕ} (hi : i<s) (hp : 2^(300*s) ≤ p) :
    299*s*#((bucket p i).biUnion fun q => chart p q (2^(i+1))) ≤ 144*p := by
  have hu : #((bucket p i).biUnion fun q => chart p q (2^(i+1))) ≤
      #(bucket p i)*(18*2^(i+1)) := by
    refine card_biUnion_le.trans ?_
    have h₁ := sum_le_sum (s:=bucket p i) (fun q _ => chart_bound p q (2^(i+1)) (by positivity))
    simpa using h₁
  apply (Nat.mul_le_mul_left (299*s) hu).trans
  rw [pow_succ]
  linarith [primeBand hi hp]

end FourSquareRefinement.Sieve
