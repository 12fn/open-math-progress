import Shift
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


open OMA.S_oeis_a262954

def scale (n : ℕ) := Nat.sqrt (2*n)
def size (n : ℕ) := Nat.sqrt (Nat.sqrt (n/2))

theorem size_spec (n : ℕ) : 2*(size n)^4 ≤ n := by
  rw [mul_comm,← Nat.le_div_iff_mul_le (by decide)]
  simpa [size,← pow_mul] using
    (Nat.le_sqrt'.mp (Nat.le_sqrt'.mp (le_refl (size n))))

theorem size_min (hn : 40000000<n) : 64 ≤ size n := by
  rw [size,Nat.le_sqrt',Nat.le_sqrt',Nat.le_div_iff_mul_le (by decide)]
  omega

theorem scale_size (n : ℕ) : 2*(size n)^2 ≤ scale n := by
  rw [scale,Nat.le_sqrt']
  nlinarith [size_spec n]

theorem bounds (hn : 40000000<n) (hx : x<size n) :
    2*scale n^2 ≤ res n x ∧ res n x ≤ 5*scale n^2 := by
  have ha := size_spec n
  have hb := Nat.pow_le_pow_left hx.le 4
  have hc : scale n^2 ≤ 2*n := Nat.le_sqrt'.mp le_rfl
  have hd : 2*n < (scale n+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have he : 20 ≤ scale n := by have := scale_size n; have := size_min hn; nlinarith
  unfold res
  constructor
  · omega
  · nlinarith [show n-x^4 ≤ n by omega]

theorem sig_bound (hh : H^4 ≤ n) :
    (∑ x ∈ range H, (sigma 2 (res n x):ℝ)) ≤ 8*(OMA.S_oeis_a262954.a n:ℝ) := by
  have hs (x : ℕ) (hx : x ∈ range H) :
      (sigma 2 (res n x):ℝ) ≤ 8*((atX n x).ncard:ℝ) := by
    have hp := atX_lower ((Nat.pow_lt_pow_left (mem_range.mp hx) (by decide : 4≠0)).trans_le hh)
    have h₁ := sigma_nonneg (Or.inl rfl) (show res n x%2 = 1 by unfold res; omega)
    by_cases ht : (atX n x).ncard = 0
    · have h₀ : sigma 2 (res n x) = 0 := by
        by_contra he
        exact (Set.ncard_pos (atX_fin n x) |>.mpr (of_sigma
          ((Nat.pow_lt_pow_left (mem_range.mp hx) (by decide : 4≠0)).trans_le hh) he)).ne' ht
      simp [h₀,ht]
    exact_mod_cast (show sigma 2 (res n x) ≤ 8*((atX n x).ncard:ℤ) by split at hp <;> omega)
  apply (sum_le_sum hs).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast sum_atX n (range H)) (by norm_num)

theorem center_le (hn : 40000000<n) (hb : 0 ≤ B)
    (h : ∀ l ≤ size n, ∀ i, scale n ≤ i → i ≤ 5*scale n →
      |rect (shift (res n) c) l i| ≤ B) :
    2*size n*c ≤ 8*OMA.S_oeis_a262954.a n+8*B := by
  have ha : Antitone (res n) := by
    intro x y hxy
    have := Nat.pow_le_pow_left hxy 4
    unfold res
    omega
  have ht : 0 < scale n := by have := size_min hn; have := scale_size n; nlinarith
  have h₁ := transfer ha (fun _ hx => (bounds hn hx).1) (fun _ hx => (bounds hn hx).2)
    (fun _ _ => by unfold res;omega) ht hb h
  have h₂ := sig_bound (show (size n)^4 ≤ n by have := size_spec n;omega)
  linarith only [h₂,(abs_le.mp h₁).1]

end
end A262954.BoxSum
