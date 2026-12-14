import J41
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

open Triple (order)

def depth (n : ℕ) := 7+2*order (order n+2)
def allowance (n : ℕ) := lengthBound (depth n)

theorem depth_le (n : ℕ) : 25*(order n+2)^2 ≤ 2^depth n := by
  let x := order n+2
  have ht : x < 2^(order x+1) := Nat.lt_pow_succ_log_self (by decide) _
  calc
    _ ≤ 25*(2^(order x+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht.le _)
    _ = 100*2^(2*order x) := by rw [pow_succ 2 (order x), mul_pow,mul_comm 2 (order x),pow_mul];ring
    _ ≤ 2^depth n := by rw [depth,pow_add];exact Nat.mul_le_mul_right _ (by decide)

theorem capacity (hp : 2^23 ≤ P) (hu : P ≤ n) :
    P ≤ 2^depth n*(residues P).card := by
  rw [card_residues]
  apply (Explicit.quarter hp).trans
  apply Nat.mul_le_mul _ (card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.zero_le _))))
  apply le_trans _ (depth_le n)
  have hh : order P ≤ order n := Nat.log_mono_right hu
  gcongr

theorem cover (hp : 2^23 ≤ P) (hu : P ≤ n) (t : ZMod P) :
    Realized (allowance n) t :=
  diameter (by omega) available (capacity hp hu) t

omit [NeZero P] in
theorem Pack.multiple (hp : (intervalCount P).Prime) (k : ℕ) : Pack k (k*P) := by
  induction k with
  | zero => simpa using empty_pack 0
  | succ k ih =>
    rw [Nat.succ_mul]
    exact ih.join (single_pack hp)

omit [NeZero P] in
theorem lift (hp : (intervalCount P).Prime) (h : Realized k (n:ZMod P))
    (hl : k*P ≤ n) (hu : n < r*P) : Pack (k+r) n := by
  obtain ⟨x,hx,hx',he⟩ := h
  have hx'' := hx'.trans hl
  have hd : P ∣ n-x := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hx'',he,sub_self]
  obtain ⟨j,hj⟩ := hd
  rw [mul_comm] at hj
  have hj' : j ≤ r := by
    by_contra! hh
    have := Nat.mul_le_mul_right P hh.le
    omega
  have ht := hx.join ((Pack.multiple hp j).grow hj')
  rwa [← hj,Nat.add_sub_of_le hx''] at ht

end
end A239428.Cyclic
