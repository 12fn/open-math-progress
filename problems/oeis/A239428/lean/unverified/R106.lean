import R105
namespace A239428.Scale
open OMA.S_oeis_a239428 Filter
open Triple (order order_tends)

theorem margin_iteration {n : ℕ} (ha : a n ≤ 1) {j : ℕ} {B c : ℝ}
    (hb : 1 ≤ B) (hc : 2 ≤ c)
    (h : ∀ i < j, (F n (i+1):ℝ) ≤ c*F n i + (c-2)*B*2^i) :
    (F n j:ℝ)+B*2^j ≤ 3*B*c^j := by
  induction j with
  | zero =>
    have h₀ : F n 0 ≤ 2 := by simpa [F] using ordered_small ha
    have h' : (F n 0:ℝ) ≤ 2 := by exact_mod_cast h₀
    simp only [pow_zero,mul_one]
    linarith
  | succ j ih =>
    have hu := ih (fun i hi => h i (by omega))
    calc
      _ ≤ c*((F n j:ℝ)+B*2^j) := by rw [pow_succ]; linarith only [h j (by omega)]
      _ ≤ c*(3*B*c^j) := mul_le_mul_of_nonneg_left hu (by linarith)
      _ = _ := by rw [pow_succ]; ring

theorem margin {n : ℕ} (hm : 32 ≤ order n) (ha : a n ≤ 1)
    {c r : ℝ} (hc : 2 ≤ c) (hr : 1 ≤ r)
    (hp : 12288*((order n:ℝ)+1)^4*(c*r)^(order n+1) ≤ 4^(order n+1)) :
    ∃ i ≤ order n, c*F n i+(c-2)*r^(order n+1)*2^i < (F n (i+1):ℝ) := by
  by_contra! h
  have hq : (4:ℝ)^(order n+1) < 4096*((order n:ℝ)+1)^4*G n (order n+1) := by
    exact_mod_cast quadratic hm
  have hb := one_le_pow₀ hr (n := order n+1)
  have ht := margin_iteration ha hb hc (j := order n+1) fun i hi => h i (by omega)
  have hg : (G n (order n+1):ℝ) ≤ 3*r^(order n+1)*c^(order n+1) := by
    unfold G
    push_cast
    exact le_trans (add_le_add_right (le_mul_of_one_le_left (by positivity) hb) _) ht
  apply hq.not_ge
  calc
    _ ≤ 4096*((order n:ℝ)+1)^4*(3*r^(order n+1)*c^(order n+1)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 12288*((order n:ℝ)+1)^4*(c*r)^(order n+1) := by rw [mul_pow]; ring
    _ ≤ _ := hp

end A239428.Scale
