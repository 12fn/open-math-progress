import R4bf
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}

abbrev Input := ℕ → ℝ

def gap (n H r : ℕ) (f : Input → ℂ) :=
  ∑ i ∈ range H, (f (rate n) - f (sample n r i))

theorem gap_sum {α : Type} (T : Finset α) (f : α → Input → ℂ) (n H r : ℕ) :
    gap n H r (fun a => ∑ x ∈ T, f x a) = ∑ x ∈ T, gap n H r (f x) := by
  simp only [gap,← sum_sub_distrib]
  rw [sum_comm]

theorem gap_mul (c : ℂ) (f : Input → ℂ) (n H r : ℕ) :
    gap n H r (fun a => c*f a) = c * gap n H r f := by
  simp only [gap,mul_sum,mul_sub]

theorem gap_same {c : ℂ} {f g : Input → ℂ} (h : ∀ a, c*f a = g a) (n H r : ℕ) :
    c * gap n H r f = gap n H r g := by
  rw [← gap_mul]
  simp_rw [h]

def tile (n J k b : ℕ) (a : Input) : ℂ := term n J k b a
def whole (n J : ℕ) (a : Input) : ℂ := rounded n J a

theorem whole_eq (n J : ℕ) (a : Input) :
    whole n J a = ∑ k ∈ range (J+1), ∑ b ∈ range (period n J),
      (weight n J k b:ℂ) * tile n J k b a := by
  simp only [whole,decompose,tile,Complex.ofReal_sum,Complex.ofReal_mul]

theorem gap_eq (n J H r : ℕ) :
    gap n H r (whole n J) =
      ∑ k ∈ range (J+1), ∑ b ∈ range (period n J),
        (weight n J k b:ℂ) * gap n H r (tile n J k b) := by
  rw [show whole n J = _ from funext (whole_eq n J)]
  simp_rw [gap_sum,gap_mul]

theorem gap_big (hp : 0 < n) (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H)
    (hs : Explicit.safe n r) (hc : Explicit.clear n H r) (hj : Odd J)
    (hj' : 216*bits n^3 ≤ 2^J) :
    (H:ℝ)/8 ≤ ‖gap n H r (whole n J)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [gap,Complex.re_sum,show (H:ℝ)/8 = ∑ _i ∈ range H, (1/8:ℝ) by simp; ring]
  refine sum_le_sum fun i hi => ?_
  rw [Complex.sub_re,whole,whole,Complex.ofReal_re,Complex.ofReal_re]
  linarith only [rounded_floor hp hj',missed hn hr hs hc (mem_range.mp hi) hj]


theorem pick {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    ∃ x < N, ‖∑ y ∈ range N, f y‖ ≤ N*‖f x‖ := by
  obtain ⟨x,hx,he⟩ := exists_max_image (range N) (fun i => ‖f i‖) (show (range N).Nonempty from ⟨0,mem_range.mpr hN⟩)
  exact ⟨x,mem_range.mp hx,LowFreq.range_norm f fun i hi => he i (mem_range.mpr hi)⟩

theorem weight_bound (n J k b : ℕ) : ‖(weight n J k b:ℂ)‖ ≤ bits n := by
  rw [Complex.norm_real,Real.norm_eq_abs,weight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,abs_of_nonneg (cap_bounds ..).1]
  exact (cap_bounds ..).2

theorem best_tile (n J H r : ℕ) :
    ∃ k ≤ J, ∃ b < period n J, ‖gap n H r (whole n J)‖ ≤
      (↑(J+1:ℕ):ℝ)*period n J*bits n*‖gap n H r (tile n J k b)‖ := by
  let f (k b : ℕ) := (weight n J k b:ℂ)*gap n H r (tile n J k b)
  obtain ⟨k,hk,he⟩ := pick (Nat.succ_pos J) (fun k => ∑ b ∈ range (period n J), f k b)
  obtain ⟨b,hb,hu⟩ := pick (period_pos n J) (f k)
  refine ⟨k,by omega,b,hb,?_⟩
  rw [gap_eq]
  apply le_trans he
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans hu
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold f
  rw [_root_.norm_mul]
  exact mul_le_mul_of_nonneg_right (weight_bound ..) (norm_nonneg _)

theorem tile_zero (n J H r b : ℕ) : gap n H r (tile n J 0 b) = 0 := by
  apply sum_eq_zero
  intro i _
  rw [sub_eq_zero,tile,tile,term,term]
  apply congrArg Complex.ofReal
  refine sum_congr rfl fun d hd => ?_
  have he := card_eq_zero.mp (mem_filter.mp (mem_filter.mp hd).1).2
  simp [he,w]

end
end Moments


end A262954
