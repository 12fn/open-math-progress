namespace OMA.A225552Work
open OMA.S_oeis_a225552

def centralWitness (n : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  let z : ℤ := ((n-1)/2 : ℕ)
  ((0,0),(z-1,z-1),(z,z))

lemma central_witness_start {n : ℕ} (hn : 5 ≤ n) :
    Start n (centralWitness n).1 (centralWitness n).2.1 (centralWitness n).2.2 := by
  simp only [centralWitness, Start, OnBoard, KAdj, attacked_coordinates,
    abs_le, ne_eq, Prod.ext_iff]
  omega

lemma central_witness_lower_bound {n k : ℕ} (hn : 5 ≤ n)
    (hw : Win n (k+1) (centralWitness n).1 (centralWitness n).2.1 (centralWitness n).2.2)
    (hprev : ¬ Win n k (centralWitness n).1 (centralWitness n).2.1 (centralWitness n).2.2) :
    k+1 ≤ a n := by
  exact least_length_le_a (central_witness_start hn) (least_of_win_not_prev hw hprev)

end OMA.A225552Work
