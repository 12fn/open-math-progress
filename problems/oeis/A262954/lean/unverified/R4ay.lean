import R4ax
open OMA.S_oeis_a262954
namespace A262954
namespace Explicit
open Finset Sift Bilinear LowFreq
open SplitSieve (live live_spec point padded pad_spec primes mem_primes modulus)
open RedLog (scale pool mem_pool pool_sub score model)
open A262954.Uniform (short short_mem roots)
open scoped Classical
noncomputable section
variable {p b n i j H X M q W A r m t : ℕ} {d S : Finset ℕ}

def transform (U : ℕ → Finset ℕ) (n r W q : ℕ) :=
  ∑ d ∈ indices n, (heightGap n d:ℂ)*blockSum U n 3 r W 1 q (modulus d)

theorem smear_value (n r W q : ℕ) :
    smear W 1 q (sequence n r) 0 = transform nonzero n r W q := by
  unfold sequence transform
  rw [smear_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [smear_mul,apply_packet]

theorem smear_const {f : ℕ → ℂ} {c : ℂ} (hw : 0 < W)
    (hf : ∀ t < H, f t = c) (h : b+q*(W-1) < H) :
    smear W 1 q f b = c := by
  induction q generalizing b with
  | zero => simp [smear,hf b (by omega)]
  | succ q ih =>
    rw [Nat.succ_mul] at h
    have he : ∀ k ∈ range W, smear W 1 q f (b+k) = c :=
      fun k hk => ih (by have := mem_range.mp hk; omega)
    rw [smear,sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast hw.ne' : (W:ℂ) ≠ 0)]

theorem constant_transform (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hs : safe n r)
    (hc : clear n H r) (hw : 0 < W) (hq : q*(W-1) < H) :
    transform nonzero n r W q = -(model n 3:ℂ) := by
  rw [← smear_value]
  exact smear_const hw (fun _ ht => constant_line hn hr hs hc ht) (by omega)

def partialSum (n r W q : ℕ) := transform (fun d => band d W) n r W q

theorem separate (n r W q : ℕ) :
    transform nonzero n r W q - partialSum n r W q = transform (highBand W) n r W q := by
  unfold partialSum transform
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub,blockSum,blockSum,blockSum,← mul_sub,← sum_sub_distrib]
  exact congrArg _ (congrArg _ (sum_congr rfl fun a _ =>
    (sum_sdiff_eq_sub (show band (modulus d) W ⊆ nonzero (modulus d)
      from filter_subset ..)).symm))


theorem gap_mass (hn : 0 < n) :
    ∑ d ∈ indices n, heightGap n d * (blocked n (modulus d)).card ≤
      ((8*n+1:ℕ):ℝ)^2 := by
  let M := ((8*n+1:ℕ):ℝ)
  have he : scale n ≤ M := Real.log_le_self (by positivity)
  apply le_trans (b:=∑ d ∈ indices n, M * (blocked n (modulus d)).card)
  · exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
      ((gap_bound hd).2.trans he) (by positivity)
  rw [← mul_sum,sq]
  exact mul_le_mul_of_nonneg_left ((count_roots hn).trans
    (half_le_self (by positivity))) (by positivity)

theorem discard (hn : 0 < n) (hw : 0 < W) (r q : ℕ) :
    ‖transform (highBand W) n r W q‖ ≤ ((8*n+1:ℕ):ℝ)^2*(1/2)^q := by
  apply le_trans (norm_sum_le ..)
  apply le_trans _ (mul_le_mul_of_nonneg_right (gap_mass hn) (by positivity : (0:ℝ) ≤ (1/2)^q))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  have he := high_block hw (Straight.mod_val ((member hd).trans (pool_sub ..))) n 3 r 1 q
  rw [Nat.cast_one,one_mul] at he
  rw [_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gap_bound hd).1,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (gap_bound hd).1

theorem tiny (hq : 24*(8*n+1)^2 ≤ 2^q) :
    ((8*n+1:ℕ):ℝ)^2*(1/2)^q ≤ 1/24 := by
  have h : 24*((8*n+1:ℕ):ℝ)^2 ≤ 2^q := by exact_mod_cast hq
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith


theorem force_low (hp : 0 < n) (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hs : safe n r)
    (hc : clear n H r) (hw : 0 < W) (hq : q*(W-1) < H) (hd : 24*(8*n+1)^2 ≤ 2^q) :
    (partialSum n r W q).re ≤ -1/6 := by
  have hh := (discard hp hw r q).trans (tiny hd)
  rw [← separate,constant_transform hn hr hs hc hw hq] at hh
  have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans hh)).1
  rw [Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at he
  linarith only [he,Uniform.prediction_three hp]

def depth (n : ℕ) := Nat.log 2 (24*(8*n+1)^2)+1
def width (n : ℕ) := 1 + (length n - 1)/depth n

theorem depth_enough (n : ℕ) : 24*(8*n+1)^2 ≤ 2^(depth n) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

theorem width_fits (hn : 1000000 < n) : depth n * (width n - 1) < length n := by
  rw [width,Nat.add_sub_cancel_left]
  exact lt_of_le_of_lt (Nat.mul_div_le ..) (by have := length_two hn; omega)

theorem forced (hn : 1000000 < n) (hf : ¬GoalAt n) :
    ∃ r < 3+3*length n, safe n r ∧ ∀ W q, 0 < W → q*(W-1) < length n →
      24*(8*n+1)^2 ≤ 2^q → (partialSum n r W q).re ≤ -1/6 := by
  obtain ⟨r,hr,hs,hc⟩ := two_lines hf (length n)
  exact ⟨r,hr,hs,fun _ _ => force_low (by omega) (length_fits n) hr hs hc⟩

theorem sufficient (h₀ : ∀ n > 1000000, n ≤ X → GoalAt n) (h : ∀ n > X, ∀ r < 3+3*length n, safe n r →
    -1/6 < (partialSum n r (width n) (depth n)).re) : ∀ n, 0 < n → GoalAt n := by
  intro n hn
  rcases le_or_gt n 1000000 with he|he
  · exact small hn he
  rcases le_or_gt n X with hx|hx
  · exact h₀ n he hx
  by_contra hf
  obtain ⟨r,hr,hs,hu⟩ := forced he hf
  exact (h n hx r hr hs).not_ge (hu _ _ (by unfold width; positivity) (width_fits he) (depth_enough n))

end
end Explicit


end A262954
