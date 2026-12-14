import J44
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

open A239428.Basis (defect defect_le)
open Triple (order)

theorem small_defect (hn : 53 ≤ n) (hm : order n < 128) : defect n ≤ 512 := by
  have ht : n < 2^128 := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by decide) hm)
  apply Explicit.defect_cap hn
  exact (Nat.mul_le_mul_left _ (show n-53 ≤ 2^128 by omega)).trans (by decide +kernel)

theorem defect_bound (n : ℕ) : defect n ≤ 5*allowance n := by
  by_cases hn : 53 ≤ n
  · rcases lt_or_ge (order n) 128 with hm|hm
    · apply (small_defect hn hm).trans
      have : 7 ≤ depth n := Nat.le_add_right ..
      unfold allowance lengthBound expense tours
      omega
    obtain ⟨j,hj,hr⟩ := short_pack (afford hm) (Nat.sub_le ..)
    exact (defect_le ⟨53,le_rfl,hn,Batch.through_pow23 le_rfl (by decide),hr⟩).trans hj
  simp [defect,hn]

theorem explicit_bound (n : ℕ) :
    defect n ≤ 5*(2 + 32*(depth n+2) + 524288*(22+order (depth n))*depth n) := by
  apply (defect_bound n).trans
  unfold allowance lengthBound expense repeats tours order
  exact le_of_eq (by ring)

end
end A239428.Cyclic
