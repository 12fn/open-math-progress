import Carry
namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

theorem pad (hl : K≤U) (w : ℕ) (f : ℕ → ℕ) :
    encode w K f = encode w U (fun i => if i<K then f i else 0) := by
  rw [encode,encode]
  apply sum_subset_zero_on_sdiff (range_mono hl)
  · intro i hi
    rw [if_neg (fun hi' => (mem_sdiff.mp hi).2 (mem_range.mpr hi')),mul_zero]
  intro i hi
  rw [if_pos (mem_range.mp hi)]

theorem extract (hj : j<w) (hf : ∀ i, f i < 2^w) (K i : ℕ) :
    (encode w K f).testBit (j+w*i) = if i<K then (f i).testBit j else false := by
  have hh : ∀ i, (if i<K then f i else 0) < 2^w := by intro i;split;apply hf;positivity
  rw [pad (show K ≤ K+i+1 by omega), Nat.testBit_add]
  have hd := digits (w:=w) (show i<K+i+1 by omega) hh
  have he := congrArg (fun a => a.testBit j) hd
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] at he
  rw [he];split <;> simp

theorem coeff_bit (hj : j<7) (A i : ℕ) :
    (coeff A i).testBit j = A.testBit (j+7*i) := by
  rw [coeff,Nat.testBit_mod_two_pow,Nat.testBit_add A,decide_eq_true hj,Bool.true_and]

theorem region (hw : 0<w) (hj : j<w) (hv : t≤w) (K i : ℕ) :
    ((2^t-1)*unitSum w K).testBit (j+w*i) = (decide (i<K) && decide (j<t)) := by
  have h : ∀ i : ℕ, (if i<K then 2^t-1 else 0) < 2^w := by
    have := Nat.pow_le_pow_right (show 0<2 by decide) hv
    have : 0<(2:ℕ)^w := by positivity
    intro i;split <;> omega
  rw [initial hw (le_refl K),extract hj h]
  split <;> simp_all [Nat.testBit_two_pow_sub_one]

theorem stripe_eq (K A r : ℕ) :
    stripe K A r = encode 28 K (fun i => coeff A (4*i+r)) := by
  have hf (i : ℕ) : coeff A (4*i+r)<2^28 :=
    (Nat.mod_lt _ (by decide : 0<2^7)).trans (by decide)
  apply Nat.eq_of_testBit_eq
  intro j
  let a := j%28
  let b := j/28
  have ha : a<28 := Nat.mod_lt _ (by decide)
  rw [show j=a+28*b from (Nat.mod_add_div j 28).symm, stripe,Nat.testBit_and,
    Nat.testBit_shiftRight,region (by decide : 0<28) ha (by decide : 7≤28),
    extract ha hf]
  by_cases h : b<K
  · by_cases ht : a<7
    · rw [if_pos h,coeff_bit ht,decide_eq_true ht,decide_eq_true h,
        Bool.true_and,Bool.and_true,show 7*r+(a+28*b) = a+7*(4*b+r) by omega]
    have hn : coeff A (4*b+r)<2^a :=
      (Nat.mod_lt _ (by decide : 0<2^7)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h,ht,Nat.testBit_eq_false_of_lt hn]
  simp [h]

theorem stripe_bound (K A j : ℕ) :
    stripe K A j % (2^28-1) ≤ ∑ i ∈ range K, coeff A (4*i+j) := by
  have h : stripe K A j ≡ ∑ i ∈ range K, coeff A (4*i+j) [MOD 2^28-1] := by
    rw [stripe_eq,encode]
    apply Nat.ModEq.sum
    intro i _
    simpa using ((Nat.modEq_sub (by decide : 1≤2^28)).pow i).mul_right (coeff A (4*i+j))
  exact (le_of_eq h).trans (Nat.mod_le ..)

theorem quartets (A K : ℕ) :
    ∑ i ∈ range (4*K), coeff A i =
    (∑ i ∈ range K, coeff A (4*i+0)) + (∑ i ∈ range K, coeff A (4*i+1)) +
      (∑ i ∈ range K, coeff A (4*i+2)) + (∑ i ∈ range K, coeff A (4*i+3)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_range_zero]
    omega

theorem checksum_bound (K A : ℕ) : checksum K A ≤ ∑ i ∈ range (4*K), coeff A i := by
  rw [checksum,quartets]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (stripe_bound ..) (stripe_bound ..))
    (stripe_bound ..)) (stripe_bound ..)

end
end A262954.Pack
