import RootSum
namespace A270706
open Finset
noncomputable section

def representative (q : ℕ) (x : ℤ) := (x % q).toNat

lemma repr_spec {q : ℕ} (hq : 0 < q) (x : ℤ) :
    representative q x < q ∧ (representative q x:ℤ) ≡ x [ZMOD (q:ℤ)] := by
  have hh : (0:ℤ) < q := by omega
  have hlo := Int.emod_nonneg x hh.ne'
  have hhi := Int.emod_lt_of_pos x hh
  unfold representative
  refine ⟨by omega,?_⟩
  rw [Int.toNat_of_nonneg hlo]
  exact Int.emod_emod ..

lemma repr_equiv {q j : ℕ} (hq : 0 < q) (hj : j < q) (A : ℤ) (i : ℕ) :
    j = representative q (A+i) ↔ i ≡ representative q (j-A) [MOD q] := by
  have h := repr_spec hq (A+i)
  have h' := repr_spec hq (j-A)
  have hj' : (j:ℤ) % (q:ℤ) = j := Int.emod_eq_of_lt (by omega) (by omega)
  rw [←Int.natCast_modEq_iff]
  constructor
  · intro he
    have ht : (j:ℤ) ≡ A+i [ZMOD (q:ℤ)] := he.symm ▸ h.2
    apply Int.ModEq.trans _ h'.2.symm
    simpa using ht.symm.sub_right A
  · intro he
    have ht : A+(i:ℤ) ≡ j [ZMOD (q:ℤ)] := by
      simpa using (he.trans h'.2).add_left A
    have hh : (A+(i:ℤ)) % q = j := Eq.trans ht hj'
    simp [representative,hh]

def hit (n q : ℕ) (x : ℤ) : ℝ := if (q:ℤ) ∣ shift n x then 1 else 0
def incidences (n q X : ℕ) (A : ℤ) : ℝ := ∑ i ∈ range X, hit n q (A+i+1)

lemma hit_repr {q : ℕ} (hq : 0 < q) (n : ℕ) (x : ℤ) :
    hit n q (x+1) = ∑ j ∈ rootsAt n q, if j = representative q x then (1:ℝ) else 0 := by
  have h := repr_spec hq x
  have he := (shift_congr (n := n) (h.2.add_right 1)).dvd_iff
  rw [sum_ite_eq',hit]
  simp only [rootsAt,mem_filter,mem_range,h.1,true_and,he]

lemma incidences_eq {q : ℕ} (hq : 0 < q) (n X : ℕ) (A : ℤ) :
    incidences n q X A =
      ∑ j ∈ rootsAt n q, ((survivors n X ∅ q (representative q (j-A))).card:ℝ) := by
  classical
  unfold incidences
  simp_rw [hit_repr hq]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hjl := mem_range.mp (mem_filter.mp hj).1
  simp only [repr_equiv hq hjl,survivors,Avoids,notMem_empty,false_implies,
    implies_true,and_true,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

lemma incidences_error {q : ℕ} (hq : 0 < q) (n X : ℕ) (A : ℤ) :
    |incidences n q X A - ((rootsAt n q).card:ℝ)*(X/q:ℝ)| ≤ (rootsAt n q).card := by
  rw [incidences_eq hq,←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simpa using (sum_le_sum (s := rootsAt n q) fun j _ =>
    empty_estimate n X q (representative q (j-A)) hq)

end
end A270706
