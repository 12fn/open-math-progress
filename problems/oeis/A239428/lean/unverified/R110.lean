import R109
namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order)

theorem high_ratio211 {m n : ℕ} (hm : 40 ≤ m) (hn : 2^m ≤ n) :
    2*211^(m+1) < (good 0 (n/2)).card^2*100^(m+1) := by
  let R := (good 0 (n/2)).card
  have hs : 4^(m+1) < 4096*(m+1)^4*R^2 := by
    calc
      _ = (2^(m+1))^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl
      _ < (64*(m+1)^2*R)^2 := Nat.pow_lt_pow_left (half_mass (by omega) hn) (by decide)
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*(m+1)^4)
  calc
    _ = 8192*(m+1)^4*211^(m+1) := by ring
    _ ≤ 400^(m+1) := factor_ratio211 _ (by omega)
    _ = 4^(m+1)*100^(m+1) := by rw [← mul_pow];rfl
    _ < (4096*(m+1)^4*R^2)*100^(m+1) := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = _ := by unfold R;ring

theorem top_ratio211 {n : ℕ} (hn : 1000001 < n) :
    2*211^(order n+1) < F n (order n+1)*100^(order n+1) := by
  have ht := top_sum (lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hp := pow_log_le_self 2 (by omega : n ≠ 0)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ ht)
  rcases lt_or_ge (order n) 40 with hm|hm
  · exact low_ratio211 hn hp hm
  · exact high_ratio211 hm hp

theorem ratio211_iteration {n : ℕ} (ha : a n ≤ 1) {j : ℕ}
    (h : ∀ i < j, 100*F n (i+1) ≤ 211*F n i) :
    F n j*100^j ≤ 2*211^j := by
  induction j with
  | zero => simpa [F] using ordered_small ha
  | succ j ih =>
    have ht := Nat.mul_le_mul_right (100^j) (h j (by omega))
    have hs := Nat.mul_le_mul_left 211 (ih fun i hi => h i (by omega))
    rw [pow_succ 100,pow_succ 211]
    linarith only [ht,hs]

theorem ratio211_jump {n : ℕ} (hn : 1000001 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, 211*F n i < 100*F n (i+1) := by
  by_contra! h
  exact (top_ratio211 hn).not_ge (ratio211_iteration ha (fun i hi => h i (by omega)))

end A239428.Scale
