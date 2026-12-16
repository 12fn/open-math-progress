import SmallSet
namespace A270706.Pocket
open Finset Real Filter Smooth Average Curve
open scoped Topology
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma length_grows {B : ℕ} (hb : 0 < B) : Tendsto (lengthX B) atTop atTop := by
  have h : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (a:ℝ))] with m hm
  apply le_trans _ (Nat.le_mul_of_pos_left _ hb)
  exact_mod_cast (show (a:ℝ) ≤ ↑⌈1+log m⌉₊ from
    le_trans (by linarith : (a:ℝ) ≤ 1+log m) (Nat.le_ceil _))

lemma length_fits (B : ℕ) :
    ∀ᶠ m : ℕ in atTop, 128*lengthX B m ^4 ≤ m := by
  filter_upwards [eventually_ge_atTop 7,scaled_log (12*B) 4] with m hm hh
  have h := log_large hm
  have he := length_high (B:=B) (show 1 ≤ m by omega)
  have h1 : (lengthX B m:ℝ) ≤ 3*B*log m := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) B]
  have h2 : (128:ℝ)*↑(lengthX B m)^4 ≤ (12*B*log m)^4 := by
    apply le_trans (b := (4*(lengthX B m:ℝ))^4)
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  exact_mod_cast h2.trans hh

lemma list_short {B m n : ℕ} (hB : Large B) (hm : 12000 ≤ m) (hn : 3*m ≤ 4*n)
    (hn' : n < m) (hX : 128*lengthX B m^4 ≤ m) (hf : ¬Rich n (3*B)) :
    ((listX n (lengthX B m)).card:ℝ) ≤ (lengthX B m:ℝ)/(16*penalty B) := by
  have hb := hB.hb
  have hm' : 0 < n := by omega
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hm')
  have hl' := log_le_log (by positivity) (show (n:ℝ) ≤ m by exact_mod_cast hn'.le)
  have hl2 : log m ≤ 1+log n := by
    have hh := log_le_log (by positivity) (show (m:ℝ) ≤ 2*n by
      exact_mod_cast (show m ≤ 2*n by omega))
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht : (lengthX B m:ℝ) ≤ 3*B*(1+log n) := by
    have h1 := length_high (B:=B) (by omega : 1 ≤ m)
    nlinarith [Nat.cast_nonneg (α:=ℝ) B]
  have hp : 0 < penalty B := by linarith [hB.hP]
  have hd : 1+log n ≤ (lengthX B m:ℝ)/(16*penalty B) := by
    apply (add_le_add_right hl' 1).trans
    apply (length_low (by omega : 0 < B)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hB.hp])
  by_contra! he
  exact hf (rich_of_list (by omega) ht (hd.trans_lt he)
    (by exact_mod_cast (by linarith : (1:ℝ) < (listX n (lengthX B m)).card)))

theorem rich_window {B : ℕ} (hB : Large B) :
    ∀ᶠ m : ℕ in atTop, ∀ E : Finset ℕ, (∀ n ∈ E, 3*m ≤ 4*n ∧ n < m) →
      (∀ n ∈ E, ¬Rich n (3*B)) →
      (E.card:ℝ)*B ≤ 100000000000000*m*(penalty B)^3 := by
  have hb : 0 < B := by have := hB.hb;omega
  filter_upwards [length_fits B, (length_grows hb).eventually (eventually_ge_atTop
    ((ceilingK B)^2)),eventually_ge_atTop 12000] with m hX hx hm E he hf
  exact short_window hB hx hm hX (length_low hb) he
    (fun n hn => list_short hB hm (he n hn).1 (he n hn).2 hX (hf n hn))

end
end A270706.Pocket
