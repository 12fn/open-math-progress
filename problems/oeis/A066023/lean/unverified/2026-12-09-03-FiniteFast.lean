import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A066023Investigation

def checkBase (n : ℕ) : Bool :=
  (List.range' (n+1) (n^3-n-1)).all fun m => (m^7+1) % (n^7+1) != 0

lemma checkBase_correct {n : ℕ} (h : checkBase n = true) {m : ℕ}
    (hl : n < m) (hu : m < n^3) : ¬ n^7+1 ∣ m^7+1 := by
  unfold checkBase at h
  have hm : m ∈ List.range' (n+1) (n^3-n-1) := by
    simp only [List.mem_range']
    omega
  have hv := List.all_eq_true.mp h m hm
  simp only [bne_iff_ne, ne_eq] at hv
  exact Nat.not_dvd_of_mod_ne_zero hv

lemma checks_to_50 : (List.range' 2 49).all checkBase = true := by decide +kernel

lemma no_interior_to_50 {n m : ℕ} (hn : 2 ≤ n) (hN : n ≤ 50)
    (hl : n < m) (hu : m < n^3) : ¬ n^7+1 ∣ m^7+1 := by
  apply checkBase_correct (n := n) ?_ hl hu
  exact List.all_eq_true.mp checks_to_50 n (by simp only [List.mem_range']; omega)

end A066023Investigation
#print axioms A066023Investigation.no_interior_to_50
