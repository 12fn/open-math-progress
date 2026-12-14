import R102
namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order order_tends)

def G (n i : ℕ) := F n i + 2^i

theorem quadratic {n : ℕ} (hm : 32 ≤ order n) :
    4^(order n+1) < 4096*(order n+1)^4*G n (order n+1) := by
  have hn : n ≠ 0 := by
    intro h
    simp [order,h] at hm
  have h := half_mass hm (pow_log_le_self 2 hn)
  have ht : (good 0 (n/2)).card^2 ≤ G n (order n+1) :=
    (top_sum (lt_pow_succ_log_self (by decide : 1 < 2) n)).trans (Nat.le_add_right _ _)
  calc
    _ = (2^(order n+1))^2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
    _ < (64*(order n+1)^2*(good 0 (n/2)).card)^2 := by gcongr
    _ = 4096*(order n+1)^4*(good 0 (n/2)).card^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht

theorem grow {n : ℕ} (ha : a n ≤ 1) {j : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ i < j, (G n (i+1) : ℝ) ≤ c * G n i) :
    (G n j : ℝ) ≤ 3*c^j := by
  induction j with
  | zero =>
    have hh := ordered_small ha
    simp [G,F]
    norm_cast
    omega
  | succ j ih =>
    apply (h j (by omega)).trans
    rw [pow_succ, ← mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega))) hc.le

end A239428.Scale
