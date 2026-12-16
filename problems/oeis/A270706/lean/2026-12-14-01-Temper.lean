import LogList
namespace A270706.Independent
open Finset Real Filter A270706.Interval A270706.Selective A270706.Refine
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma temp {p : ℕ} (hp : 1 ≤ p) {l : ℝ} (hl : 0 < l) :
    1/(p:ℝ) ≤ w l p + log p / p / l := by
  have hh : 1 ≤ taper l p + log p/l := by
    rw [taper,neg_div]
    linarith [Real.add_one_le_exp (-(log p/l))]
  exact (div_le_div_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) p)).trans_eq (by unfold w;ring)

def factorLog (l : ℝ) (p : ℕ) := log (1+w l p) - log (1-w l p)
lemma factorPos {p : ℕ} (hi : Inert p) {l : ℝ} (hl : 0 < l) :
    0 < 1-w l p := by simpa [Interval.V] using V_pos hl (s := {p}) (by simpa using hi)

lemma log_gap {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1/5)
    (hy' : y < 1) (hd : x ≤ y+d) (hd0 : 0 ≤ d) :
    log (1+x) - log (1-x) ≤ log (1+y) - log (1-y) + 9/4*d := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (1+x)/(1+y) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1-y) (by linarith : 0 < 1-x))
  rw [Real.log_div (by positivity) (by positivity)] at h1
  rw [Real.log_div (by linarith) (by linarith)] at h2
  have h3 : (1+x)/(1+y) ≤ 1+d := by rw [div_le_iff₀ (by positivity)];nlinarith
  have h4 : (1-y)/(1-x) ≤ 1+5/4*d := by rw [div_le_iff₀ (by linarith)];nlinarith
  linarith

lemma log_level {l : ℝ} (hl : 0 < l) (b : ℕ) :
    log (level l b) = ∑ p ∈ headSet b, factorLog l p := by
  rw [level,Real.log_div (U_pos ..).ne' (V_pos hl (head_inert _)).ne',U,Interval.V,
    Real.log_prod (fun p _ => by have := w_nn l p;linarith),
    Real.log_prod (fun p hp => (factorPos (head_inert _ _ hp) hl).ne'),←sum_sub_distrib]
  rfl

lemma level_shift {l a : ℝ} (hl : 0 < l) (ha : 0 < a) {b : ℕ} (hb : 7 ≤ b) :
    log (level l b) ≤ log (level a b) + 9/4*(2*log b)/a := by
  have hp (p : ℕ) (h : p ∈ headSet b) := head_iff.mp h
  have h1 := sum_prime_logs (by omega : 1 ≤ b) (s:=headSet b)
    (fun p h => ⟨(hp p h).2.1,(hp p h).1⟩)
  rw [log_level hl,log_level ha]
  apply le_trans _ (add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 9/4)) ha.le) _)
  rw [mul_sum,sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro p h
  have hi := (hp p h).2
  have h5 : 5 ≤ p := by have := hi.2;omega
  have h0 : (0:ℝ) < p := by positivity
  have h2 := (w_le hl hi.1.pos).trans (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 5) (by exact_mod_cast h5))
  have hd : 0 ≤ log p := log_nonneg (by exact_mod_cast hi.1.pos)
  rw [mul_div_assoc]
  exact log_gap (w_nn l p) (w_nn a p) h2 (by linarith [factorPos hi ha])
    ((w_le hl hi.1.pos).trans (temp hi.1.pos ha)) (by positivity)


lemma level_upper {l : ℝ} (hl : 0 < l) (b : ℕ) :
    level l b ≤ (1+l/2)*100/99 := by
  rw [level,div_le_iff₀ (V_pos hl (head_inert _))]
  linarith [whole hl (head_inert b)]

lemma level_height {l : ℝ} (hl : 0 < l) {b : ℕ} (hb : 7 ≤ b) :
    level l b ≤ 10 * log b := by
  let a := 9/4*(2*log b)
  have h1 := log_large hb
  have h0 : 0 < a := by unfold a;linarith
  have h2 := level_shift hl h0 hb
  rw [div_self h0.ne'] at h2
  have h3 := Real.exp_le_exp.mpr h2
  rw [Real.exp_log (level_pos hl b),Real.exp_add,Real.exp_log (level_pos h0 b)] at h3
  apply h3.trans
  have hx := mul_le_mul (level_upper h0 b) Real.exp_one_lt_three.le
    (Real.exp_pos _).le (by positivity)
  unfold a at hx
  linarith

lemma floor_bound {H b p : ℕ} (h : Refine.Good H b) (hp : 7 ≤ p) (hb : b < p) :
    L H ≤ 400 * log p := by
  rcases h with ⟨h,_⟩|⟨hl,hb',hr,_⟩
  · linarith [log_large hp]
  linarith [level_height (by linarith : 0 < L H) hb',
    Real.log_le_log (by positivity : (0:ℝ)<b) (by exact_mod_cast hb.le : (b:ℝ) ≤ p)]

lemma prime_floor {H b p : ℕ} (h : Refine.Good H b) (hp : 7 ≤ p) (hb : b < p)
    (ht : 0 < H) : H ≤ p^600 := by
  have h1 := floor_bound h hp hb
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_pow,←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow]
  unfold L at *
  push_cast
  linarith

end
end A270706.Independent
