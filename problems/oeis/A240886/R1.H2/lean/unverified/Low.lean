import Prefix
import Upper
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

def lowTerm (a i : ℕ) :=
  if Nat.gcd 210 (729*a+i) = 1 then
    let s := (Nat.digits 3 i).sum
    8^s * 7^(12-s)
  else 0

def lowSum (a : ℕ) := ((List.range 729).map (lowTerm a)).sum

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
theorem test_low : (List.range 70).all (fun a => decide (4*lowSum a ≤ 169^6)) = true := by
  decide +kernel

theorem low_period (a i : ℕ) : lowTerm a i = lowTerm (a%70) i := by
  have h : (729*a+i)%210 = (729*(a%70)+i)%210 := by omega
  unfold lowTerm
  simp only [Nat.gcd_rec 210 (729*a+i), Nat.gcd_rec 210 (729*(a%70)+i), h]

theorem low_bound (a : ℕ) : 4*(∑ i ∈ range 729, lowTerm a i) ≤ 169^6 := by
  have ok := of_decide_eq_true (List.all_eq_true.mp test_low (a%70)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  unfold lowSum at ok
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at ok
  simpa only [← low_period a] using ok

lemma wt_block (k a i : ℕ) (hi : i < 3^k) :
    wt (3^k*a+i) = wt a * wt i := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [this, wt]
  | succ k ih =>
    rw [pow_succ] at hi
    have ha := ih (i/3) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hi)
    have h := Nat.mod_lt i (by decide : 0 < 3)
    have rep : 3^(k+1)*a+i = 3*(3^k*a+i/3)+i%3 := by rw [pow_succ']; linarith [Nat.div_add_mod i 3]
    rw [rep, wt_append _ _ h, ha, ← mul_assoc, mul_comm _ (wt a), mul_assoc,
      ← wt_append _ _ h, Nat.div_add_mod]

