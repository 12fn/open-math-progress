import OddCubeH
open Finset OMA.S_oeis_a268298
namespace A268298

def tableMod (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

def avoidsBlock (D x : ℕ) : ℝ := if D.Coprime x then 1 else 0

lemma tableMod_pos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) : 0 < tableMod S :=
  Finset.prod_pos (fun p hp => (hs p hp).pos)

lemma tableMod_coprime (S : Finset ℕ) (x : ℕ) :
    (tableMod S).Coprime x ↔ ∀ p ∈ S, Nat.Coprime p x := by
  induction S using Finset.induction_on with
  | empty => simp [tableMod]
  | @insert p S hp ih =>
    rw [tableMod,prod_insert hp,Nat.coprime_mul_iff_left,← tableMod,ih]
    simp

lemma tableMod_avoid (S : Finset ℕ) (x : ℕ) :
    ∏ p ∈ S, avoidsBlock p x = avoidsBlock (tableMod S) x := by
  simp only [avoidsBlock,prod_boole,tableMod_coprime]

lemma tableMod_totient {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (↑(tableMod S).totient:ℝ) = (tableMod S:ℝ) * ∏ p ∈ S, (1-1/(p:ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp [tableMod]
  | @insert p S hp ih =>
    have h1 := hs p (mem_insert_self _ _)
    have h2 : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (tableMod S) := by
      apply Nat.Coprime.symm
      rw [tableMod_coprime]
      exact fun q hq => (Nat.coprime_primes (h2 q hq) h1).mpr (by rintro rfl;contradiction)
    rw [show tableMod (insert p S)=p*tableMod S from prod_insert hp,Nat.totient_mul hc,
      Nat.cast_mul,Nat.cast_mul,ih h2,Nat.totient_prime h1,Nat.cast_sub h1.pos,
      Nat.cast_one,prod_insert hp]
    have h3 : (p:ℝ) ≠ 0 := by exact_mod_cast h1.ne_zero
    field_simp

lemma avoidsBlock_sum (D j : ℕ) :
    ∑ x ∈ range (j*D), avoidsBlock D x = (j:ℝ)*D.totient := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    simp only [avoidsBlock,add_comm (j*D),Nat.coprime_add_mul_right_right,
      sum_boole,Nat.totient_eq_card_coprime]

lemma tableMod_mean {S : Finset ℕ} {B : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hd : tableMod S ∣ B) :
    ∑ x ∈ range B, ∏ p ∈ S, avoidsBlock p x = (B:ℝ)*∏ p ∈ S, (1-1/(p:ℝ)) := by
  obtain ⟨j,rfl⟩ := hd
  simp_rw [tableMod_avoid]
  rw [mul_comm (tableMod S),avoidsBlock_sum,tableMod_totient hs,Nat.cast_mul,mul_assoc]
#print axioms tableMod_mean
