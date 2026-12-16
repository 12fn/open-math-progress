import Base
namespace OMA.S_oeis_a347943
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma sorted_check_200 :
    countsCheck 29696 (sortSafe 16 (allSums qArrayValue 200)) = true := by
  decide +kernel

lemma pairsBelow_eq_array {B n : ℕ} (hB : B ≤ 201) : pairsBelow B n =
    ((Finset.range B) ×ˢ (Finset.range B)).filter
      (fun ij => qArrayValue ij.1 + qArrayValue ij.2 = n) := by
  apply Finset.filter_congr
  intro ij hij
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  rw [Finset.mem_range] at hi hj
  rw [q_eq_array (by omega), q_eq_array (by omega)]

lemma bounded_claim {n : ℕ} (hn : 29696 < n) (hb : n ≤ 487067746) :
    a n ∈ ({0,1,2,4,6} : Finset ℕ) := by
  have h200 : q 200 = 487067746 := by rw [q_eq_array (by omega)]; decide
  rw [a_eq_card_pairsBelow (B := 200) (by omega), pairsBelow_eq_array (by omega)]
  exact safe_sums_check_sound qArrayValue 200 29696 16 (by norm_num) sorted_check_200 n hn

lemma a_cutoff : a 29696 = 3 := by
  have h70 : q 70 = 29927 := by rw [q_eq_array (by omega)]; decide
  rw [a_eq_card_pairsBelow (B := 70) (by omega), pairsBelow_eq_array (by omega)]
  decide +kernel

end OMA.S_oeis_a347943
