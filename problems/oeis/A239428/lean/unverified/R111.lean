import R110
namespace A239428.Scale
open OMA.S_oeis_a239428 Triple

theorem ratio211_drop {n : ℕ} (hn : 1000001 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, ∃ m ∈ shell n i, 111*(ordered (m+2^i)).card < 100*(ordered m).card := by
  obtain ⟨i,hi,h⟩ := ratio211_jump hn ha
  have h' : 211*(F n i:ℝ) < 100*F n (i+1) := by exact_mod_cast h
  obtain ⟨m,hm,ht⟩ := drop (n := n) (i := i) (by norm_num : (2:ℝ) ≤ 211/100)
    (by norm_num : (0:ℝ) ≤ 0) (by linarith)
  refine ⟨i,hi,m,hm,?_⟩
  have hu : 111*count (m+2^i) < 100*count m := by linarith
  unfold count at hu
  exact_mod_cast hu

theorem triple_drop {n : ℕ} (hn : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, ∃ m ∈ shell n i, 2*(ordered (m+2^i)).card + 1 < (ordered m).card := by
  obtain ⟨i,hi,h⟩ := triple_jump hn ha
  have h' : 3*(F n i:ℝ)+2^i < F n (i+1) := by exact_mod_cast h
  obtain ⟨m,hm,ht⟩ := drop (n := n) (i := i) (by norm_num : (2:ℝ) ≤ 3)
    (by norm_num : (0:ℝ) ≤ 1) (by linarith)
  refine ⟨i,hi,m,hm,?_⟩
  have hu : 2*count (m+2^i)+1 < count m := by linarith
  unfold count at hu
  exact_mod_cast hu

end A239428.Scale
