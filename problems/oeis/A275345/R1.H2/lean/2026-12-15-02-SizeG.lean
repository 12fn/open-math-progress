import EvalG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma small_choose {k j d : ℕ} (h : k ≤ j) (hb : 2*j ≤ d) :
    d.choose k ≤ d.choose j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

def weightSum (c : ℕ → ℤ) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r+1), ‖(c k : ℂ)‖ * 2^(r-k)

lemma weightSum_pos (c : ℕ → ℤ) (r : ℕ) : 0 ≤ weightSum c r :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma tower_low (c : ℕ → ℤ) {a r j d m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 2)
    (ha : a+r ≤ d) (hj : 2*j ≤ d) (hm : m ≤ j+1) (hr : m ≤ r+1) :
    ‖∑ k ∈ Finset.range m, (c k : ℂ) * ((a+k).choose k : ℂ) * z^(r-k)‖ ≤
      (d.choose j : ℝ) * weightSum c r := by
  rw [weightSum, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (g := fun k =>
    (d.choose j : ℝ) * (‖(c k : ℂ)‖ * 2^(r-k))) ?_).trans ?_
  · intro k hk
    have := Finset.mem_range.mp hk
    have hch : (a+k).choose k ≤ d.choose j :=
      (Nat.choose_le_choose _ (show a+k ≤ d by omega)).trans (small_choose (by omega) hj)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_comm ‖(c k : ℂ)‖, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hch)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity))
      (by positivity) (by positivity)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) (by intros; positivity)


lemma tower_bound (c : ℕ → ℤ) {a r : ℕ} {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ 2)
    (hr : 0 < r) (ha : r ≤ a) (hc : c r ≠ 0)
    (h : ‖tower c a r z‖ ≤ ((a+r).choose (r-1) : ℝ) * B) :
    (a : ℝ)+1 ≤ r * (B + weightSum c r) := by
  have hlo := tower_low c (a := a) (r := r) (d := a+r) (j := r-1) (m := r) hz
    le_rfl (by omega) (by omega) (by omega)
  let P := ∑ k ∈ Finset.range r, (c k : ℂ) * ((a+k).choose k : ℂ) * z^(r-k)
  have hlast : tower c a r z - P = (c r : ℂ) * ((a+r).choose r : ℂ) := by
    simp [tower, Finset.sum_range_succ, P]
  have htop : 1 ≤ ‖(c r : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hc
  have hle : ((a+r).choose r : ℝ) ≤ ((a+r).choose (r-1) : ℝ) * (B+weightSum c r) := by
    rw [mul_add]
    refine le_trans ?_ ((norm_sub_le (tower c a r z) P).trans (add_le_add h hlo))
    rw [hlast, norm_mul, Complex.norm_natCast]
    exact le_mul_of_one_le_left (by positivity) htop
  have hc1 : ((a+r).choose r : ℝ)*r = ((a+r).choose (r-1) : ℝ)*((a : ℝ)+1) := by
    have he := Nat.choose_succ_right_eq (a+r) (r-1)
    rw [Nat.sub_add_cancel hr, show a+r-(r-1) = a+1 by omega] at he
    exact_mod_cast he
  have hpos : (0 : ℝ) < (a+r).choose (r-1) := by exact_mod_cast Nat.choose_pos (by omega : r-1 ≤ a+r)
  apply le_of_mul_le_mul_left _ hpos
  rw [← hc1, mul_comm (r : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (by positivity)


lemma MatchAt.diff_bound {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hl : t.sum < s.sum) (ha : s.sum ≤ a) :
    (a : ℝ)+1 ≤ s.sum * (weightSum (ladder t) t.sum + weightSum (ladder s) s.sum) := by
  obtain ⟨z,_,hz,h1,he⟩ := h.equation hl.le
  have hd := h.hd
  rw [Multiset.sum_cons, Multiset.sum_cons] at hd
  apply tower_bound _ hz (by omega) ha (ladder_top s)
  rw [he, norm_mul, norm_pow]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1))
  exact tower_low (ladder t) (a := b) (r := t.sum) hz hd.ge (by omega) (by omega) le_rfl

end
end Granvik
