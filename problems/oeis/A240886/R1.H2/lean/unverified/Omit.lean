import Simple
namespace TernaryBound
open Finset OMA.R_oeis_a240886_R1

theorem omit_zero {k j v M : ℕ} (hk : 0 < k) (hj : 3 ∣ j) (hv : 2 ≤ v) :
    pcAP j (3^k) M * digitExtra v j = 0 := by
  by_cases he : ((range M).filter (fun i => (j+3^k*i).Prime)).Nonempty
  · obtain ⟨i,hi⟩ := he
    have hp := (mem_filter.mp hi).2
    have hd : 3 ∣ j + 3^k*i :=
      dvd_add hj (dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _)
    have hj3 : j ≤ 3 := by
      rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
    have d : (Nat.digits 3 j).sum ≤ 2 := by interval_cases j <;> decide
    simp [digitExtra,Nat.sub_eq_zero_of_le (d.trans hv)]
  · rw [pcAP, not_nonempty_iff_eq_empty.mp he, card_empty, zero_mul]

def eligible (v j : ℕ) := if 3 ∣ j then 0 else digitExtra v j

theorem eligible_exact {k v : ℕ} (hv : 2 ≤ v) (hv' : v ≤ 2*k+1) :
    ∑ j ∈ range (3^(k+1)), eligible v j =
    Short.trinum k (2*k+1-v) + Short.trinum k (2*k+2-v) := by
  rw [pow_succ', ← extra_exact, ← extra_exact, ← sum_add_distrib]
  induction (3^k) with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have e (d : ℕ) (hd : d < 3) : (Nat.digits 3 (3*m+d)).sum = d+(Nat.digits 3 m).sum :=
      by rw [add_comm, digit_append m d hd]
    unfold eligible digitExtra
    rw [if_pos (dvd_mul_right 3 m), if_neg (by omega : ¬3 ∣ 3*m+1),
        if_neg (by omega : ¬3 ∣ 3*m+2),e 1 (by decide), e 2 (by decide)]
    omega


theorem col_eligible {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 881)
    (hm : 3^(h-1) ≤ M) (v : ℕ) (hv : 2 ≤ v) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j : ℕ):ℝ) * h ≤
      3.01*(M:ℝ) * (∑ j ∈ range (3^k), eligible v j : ℕ) := by
  have e (j : ℕ) : pcAP j (3^k) M * digitExtra v j = pcAP j (3^k) M * eligible v j := by
    unfold eligible
    split
    · exact (omit_zero hk (by assumption) hv).trans (Nat.mul_zero _).symm
    · rfl
  simp_rw [e]
  push_cast
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (col_bound hk hh hh' hm j) (Nat.cast_nonneg _)

theorem col_eligible_bound {h M k t : ℕ} (hh : 150 ≤ h) (hh' : h ≤ 881)
    (hm : 3^(h-1) ≤ M) (ht : 1 ≤ t) (ht' : t ≤ k) :
    ((∑ j ∈ range (3^(k+1)), pcAP j (3^(k+1)) M * digitExtra (k+1+t) j : ℕ):ℝ) * h ≤
      3.01*(M:ℝ) * ((Short.trinum k (k-t) + Short.trinum k (k+1-t) : ℕ) : ℝ) := by
  have e := col_eligible (k := k+1) (by omega) hh hh' hm (k+1+t) (by omega)
  rw [eligible_exact (by omega) (by omega), show 2*k+1-(k+1+t) = k-t by omega,
      show 2*k+2-(k+1+t) = k+1-t by omega] at e
  exact e

def scalar (w : ℕ) : Bool :=
  let k := w/2
  let h := w-k
  let a := Short.value h (h-8)
  let b := Short.value (k-1) (k-10) + Short.value (k-1) (k-9)
  decide (257*(92100*(w+17)*k*h*3^w +
    1001*w*(201*a*h*3^k + 301*b*k*3^h)) < 256*100000*w*k*h*3^w)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem scalar_verified : (List.range 100).all (fun i => scalar (370+i)) = true := by decide +kernel
