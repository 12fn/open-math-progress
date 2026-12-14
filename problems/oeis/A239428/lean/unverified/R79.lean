import R78
namespace A239428.Valley
open A239428.Grid
open Filter
open Triple (order order_tends)

def len (k : ℕ) := 2^(order k/64)
def width (k : ℕ) := (2^(order k/4-order k/64))^3

theorem len_pos (k : ℕ) : 0 < len k := by unfold len;positivity
theorem width_pos (k : ℕ) : 0 < width k := by unfold width;positivity

theorem len_tends : Tendsto len atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [order_tends.eventually (eventually_ge_atTop (64*b))] with k hk
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b ≤ order k / 64 by omega))

theorem len_root (k : ℕ) : len k ^ 16 ≤ root k := by
  rw [len,root,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem size_eq (k : ℕ) : len k ^ 3 * width k = side k := by
  rw [len,width,← mul_pow,← pow_add,show order k/64+(order k/4-order k/64)=order k/4 by omega]
  rfl

theorem width_le (k : ℕ) : width k ≤ side k :=
  (Nat.le_mul_of_pos_left _ (pow_pos (len_pos k) 3)).trans (size_eq k).le

theorem side_small {k : ℕ} (hk : 0 < k) : side k^4 ≤ k^3 := by
  unfold side
  rw [← pow_mul,mul_comm 3 4,pow_mul]
  exact Nat.pow_le_pow_left (root_low hk) _

theorem sizes {k : ℕ} (hk : 0 < k) :
    len k^3 ≤ k ∧ width k ≤ k ∧ width k ^ 4 ≤ k^3 := by
  have ht := Ramp.radius (side_small hk)
  have hh := width_le k
  exact ⟨(Nat.le_mul_of_pos_right _ (width_pos k)).trans ((size_eq k).le.trans ht),
    hh.trans ht,(Nat.pow_le_pow_left hh _).trans (side_small hk)⟩

theorem enough_space {A : ℝ} (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, 80*A*(k:ℝ)^2 * (len k:ℝ)^4 ≤ (width k:ℝ)^3 := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp len_tends).eventually
    (eventually_ge_atTop (20480*A))] with k hk
  change 20480*A ≤ (len k:ℝ) at hk
  have hv : 1 ≤ (len k:ℝ) := by exact_mod_cast len_pos k
  have hu : (len k:ℝ)^16 ≤ root k := by exact_mod_cast len_root k
  have ht : (k:ℝ) ≤ 16*(root k:ℝ)^4 := by exact_mod_cast root_high k
  have hs : (len k:ℝ)^3*width k = (root k:ℝ)^3 := by
    exact_mod_cast (show len k ^ 3 * width k = root k ^ 3 from size_eq k)
  have hm : 20480*A*(len k:ℝ)^13 ≤ root k :=
    (mul_le_mul_of_nonneg_right hk (by positivity)).trans (by
      rw [← pow_succ']
      exact (pow_le_pow_right₀ hv (by decide : 14 ≤ 16)).trans hu)
  apply le_of_mul_le_mul_left _ (show 0 < (len k:ℝ)^9 by positivity)
  linarith only [congrArg (fun x : ℝ => x^3) hs,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ (root k:ℝ)^8 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
      (by positivity : 0 ≤ A*(len k:ℝ)^13)]
end A239428.Valley
