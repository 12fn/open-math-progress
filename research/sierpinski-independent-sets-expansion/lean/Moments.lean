import Entropy
noncomputable section
namespace Gasket
open Finset Real

def mass (n : ℕ) (r : ℝ) (k : ℕ) :=
  (n.choose k : ℝ) * (r^2)^k / (1+r^2)^n

lemma bin_sum (n : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    bin (prob r) n f = ∑ k ∈ range (n+1), mass n r k * f k := by
  have hd : 0 < 1+r^2 := by positivity
  induction n generalizing f with
  | zero => simp [bin, mass]
  | succ n ih =>
    rw [bin, ih, ih]
    unfold mix
    rw [Finset.mul_sum, Finset.mul_sum]
    have hs : ∑ i ∈ range (n+1), (1-prob r) * (mass n r i*f i) =
        ∑ i ∈ range (n+2), (1-prob r) * (mass n r i*f i) := by
      rw [sum_range_succ _ (n+1)]
      simp [mass]
    rw [hs, sum_range_succ' _ (n+1), sum_range_succ' _ (n+1)]
    rw [add_right_comm, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i _
      unfold mass prob
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ _ i, pow_succ _ n]
      field_simp
      ring
    · unfold mass prob
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, pow_succ]
      field_simp
      ring

lemma mass_nn (n : ℕ) (r : ℝ) (k : ℕ) : 0 ≤ mass n r k := by
  unfold mass
  positivity

lemma mass_small {n : ℕ} {r : ℝ} (hr : n*r^2 ≤ 1) (k : ℕ) :
    mass n r k ≤ 1 / (k.factorial : ℝ) := by
  have h : (k.factorial : ℝ) * n.choose k ≤ (n : ℝ)^k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k ▸
      Nat.descFactorial_le_pow n k : k.factorial * n.choose k ≤ n^k)
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (r^2)^k by positivity)
  rw [← mul_pow] at h'
  have h'' := h'.trans (pow_le_one₀ (by positivity) hr)
  unfold mass
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_pow₀ (show 1 ≤ 1+r^2 by nlinarith) (n:=n)]

lemma weight_pos (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ) : 0 < weight n r k :=
  div_pos (inv_pos _) (mul_pos (inv_pos _) (pow_pos hr _))

lemma weighted_small {n k : ℕ} {r : ℝ} (hr : 0 < r) (hk : k ≤ n) :
    mass n r k * weight n r k ^ 2 ≤ 1 / (k.factorial : ℝ) := by
  have hn := inv_pos n
  have hm := inv_pos (n-k)
  have h := one_le_pow₀ (show 1 ≤ 1+r^2 by nlinarith) (n:=n)
  calc
    _ = ((n.choose k : ℝ) * (invCount (n-k) / invCount n)^2) / (1+r^2)^n := by
      unfold mass weight
      rw [← pow_mul, mul_comm 2 k, pow_mul]
      field_simp
    _ ≤ (n.choose k : ℝ) * (invCount (n-k) / invCount n)^2 :=
      div_le_self (by positivity) h
    _ ≤ _ := factorial_bound hk

lemma mass_total (n : ℕ) (r : ℝ) :
    ∑ k ∈ range (n+1), mass n r k = 1 := by
  have h : bin (prob r) n (fun _ => 1) = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [bin, ih]
      unfold mix
      ring
  rw [bin_sum] at h
  simpa using h

lemma bin_quad (p a b c : ℝ) (n : ℕ) :
    bin p n (fun k => a+b*k+c*(k:ℝ)^2) =
      a + (b+c)*n*p + c*n*((n:ℝ)-1)*p^2 := by
  induction n generalizing a b c with
  | zero => simp [bin]
  | succ n ih =>
    rw [bin, ih]
    have h : (fun k : ℕ => a+b*↑(k+1)+c*(↑(k+1):ℝ)^2) =
        (fun k : ℕ => (a+b+c)+(b+2*c)*k+c*(k:ℝ)^2) := by
      funext k
      push_cast
      ring
    rw [h, ih]
    unfold mix
    push_cast
    ring

/-- A global substitute for truncating the exponential series. -/
lemma exp_gap (x : ℝ) : exp x - 1 - x ≤ (1+exp x)*x^2 := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  rcases le_total 0 x with hx|hx
  · have h₁ : exp x - 1 ≤ exp x * x := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h₁ hx, sq_nonneg x]
  · have h₁ := mul_le_mul_of_nonpos_right (add_one_le_exp x) hx
    linarith [mul_nonneg (exp_pos x).le (sq_nonneg x)]

/-- A summable majorant for both the linear and the exponential errors. -/
def cap (k : ℕ) := (64:ℝ)^k / k.factorial
def cost := ∑' k, cap k

lemma cap_pos (k : ℕ) : 0 ≤ cap k := by unfold cap; positivity

lemma cap_sum (n : ℕ) : ∑ k ∈ range (n+1), cap k ≤ cost :=
  (Real.summable_pow_div_factorial 64).sum_le_tsum _ (fun i _ => cap_pos i)

lemma point_bound {n k : ℕ} {r δ : ℝ} (hr : 0 < r) (hr' : n*r^2 ≤ 1)
    (hk : k ≤ n) (y : ℝ)
    (ha : |2*log (weight n r k)-y| ≤ δ * 64^k)
    (hb : (2*log (weight n r k))^2 ≤ δ * 64^k) :
    mass n r k * y - δ * cap k ≤ mass n r k * (2*log (weight n r k)) ∧
    mass n r k * (weight n r k)^2 - mass n r k ≤ mass n r k * y + 3 * δ * cap k := by
  let m := mass n r k
  let w := weight n r k
  let x := 2*log w
  have h₀ : 0 ≤ m := mass_nn _ _ _
  have hw : 0 < w := weight_pos _ hr _
  have hex : exp x = w^2 := by
    unfold x
    rw [two_mul, Real.exp_add, Real.exp_log hw, sq]
  have hn := (sq_nonneg _).trans hb
  have h₁ : m * (δ * 64^k) ≤ δ * cap k := by
    refine (mul_le_mul_of_nonneg_right (mass_small hr' k) hn).trans (le_of_eq ?_)
    unfold cap
    ring
  have h₂ : m * w^2 * (δ * 64^k) ≤ δ * cap k := by
    refine (mul_le_mul_of_nonneg_right (weighted_small hr hk) hn).trans (le_of_eq ?_)
    unfold cap
    ring
  have h₃ : m * (x-y) ≤ δ * cap k :=
    (mul_le_mul_of_nonneg_left (abs_le.mp ha).2 h₀).trans h₁
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 h₀
  have h₅ := exp_gap x
  rw [hex] at h₅
  have h₆ := mul_le_mul_of_nonneg_left
    (h₅.trans (mul_le_mul_of_nonneg_left hb (by positivity))) h₀
  change m*y - δ*cap k ≤ m*x ∧ m*w^2-m ≤ m*y + 3*δ*cap k
  constructor <;> linarith

def quad (n : ℕ) (r b c : ℝ) :=
  (b+c)*n*prob r + c*n*((n:ℝ)-1)*prob r^2

theorem expectation_bounds {n : ℕ} {r δ b c : ℝ}
    (hr : 0 < r) (hr' : n*r^2 ≤ 1) (hd : 0 ≤ δ)
    (ha : ∀ k : ℕ, k ≤ n →
      |2*log (weight n r k)-(b*k+c*(k:ℝ)^2)| ≤ δ * 64^k)
    (hb : ∀ k : ℕ, k ≤ n → (2*log (weight n r k))^2 ≤ δ * 64^k) :
    quad n r b c - δ*cost ≤ lo n r ∧ hi n r ≤ quad n r b c + 3*δ*cost := by
  have h (k : ℕ) (hk : k ∈ range (n+1)) := point_bound hr hr'
    (Nat.le_of_lt_succ (mem_range.mp hk)) _ (ha k (by simp at hk; omega)) (hb k (by simp at hk; omega))
  have h₁ := sum_le_sum (s := range (n+1)) fun k hk => (h k hk).1
  have h₂ := sum_le_sum (s := range (n+1)) fun k hk => (h k hk).2
  have eq := bin_quad (prob r) 0 b c n
  rw [bin_sum] at eq
  simp only [zero_add] at eq
  have hx : (∑ k ∈ range (n+1), mass n r k * (b*k+c*(k:ℝ)^2)) = quad n r b c := eq
  rw [sum_sub_distrib, hx, ← mul_sum] at h₁
  rw [sum_sub_distrib, mass_total, sum_add_distrib, hx, ← mul_sum] at h₂
  constructor
  · unfold lo
    rw [bin_sum, mul_sum]
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (cap_sum n) hd) _) ?_
    refine h₁.trans (le_of_eq ?_)
    apply sum_congr rfl
    intros
    ring
  · have hp : 0 < prob r := by unfold prob; positivity
    have hq : prob r < 1 := by unfold prob; rw [div_lt_one (by positivity)]; linarith
    have hh := log_le_sub_one_of_pos
      (bin_pos hp hq n (fun k => pow_pos (weight_pos n hr k) 2))
    rw [bin_sum] at hh
    unfold hi
    rw [bin_sum]
    exact hh.trans (h₂.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (cap_sum n) (by positivity)) _))

end Gasket
#print axioms Gasket.expectation_bounds
