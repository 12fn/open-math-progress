import R4bh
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

open Wave
variable {h v m : ℕ}

theorem char_prod (d : Finset ℕ) (f : ℕ → ℕ) (N h : ℕ) :
    character N h (∑ p ∈ d, f p) = ∏ p ∈ d, character N h (f p) := by
  induction d using Finset.induction_on with
  | empty => simp [character]
  | @insert p d hp ih =>
    rw [sum_insert hp,prod_insert hp,← ih,character,character,character,Nat.cast_add,
      mul_add,add_div,e_add]

theorem char_pow (N h k : ℕ) : character N h k = (character N h 1)^k := by
  rw [character,character,Nat.cast_one,mul_one,← e_pow]
  congr 1
  ring

def monomial (n J k h : ℕ) (z : ℂ) (d : Finset ℕ) (a : Input) :=
  z^d.card * (coeff d a * character (period n J) h (bin n J k d))

theorem degree_part (n J k h : ℕ) (z : ℂ) (a : Input) :
    z^k*slice n J k h a =
      binPart (ground n).powerset card k (monomial n J k h z) a := by
  rw [slice,fourier,fixed,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [monomial,(mem_filter.mp hd).2]

def product (n J k h : ℕ) (z : ℂ) (a : Input) :=
  ∏ p ∈ ground n, (1 + z * (a p:ℂ) * character (period n J) h (slot n J k p))

theorem product_eq (n J k h N v : ℕ) (z : ℂ) :
    fourier (ground n).powerset card N v (monomial n J k h z) =
      product n J k h (z * character N v 1) := by
  funext a
  rw [product,prod_one_add]
  refine sum_congr rfl fun d hd => ?_
  rw [monomial,coeff,w,Complex.ofReal_prod,bin,char_prod,char_pow N v,
    prod_mul_distrib,prod_mul_distrib,prod_const,mul_pow]
  ring


theorem product_gap (hN : (ground n).card < N) (hk : k < N)
    (J H r h : ℕ) (z : ℂ) :
    ∃ v < N, ‖z‖^k * ‖gap n H r (slice n J k h)‖ ≤
      ‖gap n H r (product n J k h (z*character N v 1))‖ := by
  obtain ⟨v,hv,he⟩ := single_mode (ground n).powerset card
    (fun d hd => (card_le_card (mem_powerset.mp hd)).trans_lt hN)
    hk (monomial n J k h z) n H r
  rw [product_eq,← gap_same (degree_part n J k h z),_root_.norm_mul,norm_pow] at he
  exact ⟨v,hv,he⟩

def pressure (n J : ℕ) : ℝ := (↑(J+1:ℕ):ℝ)*period n J*bits n

theorem pressure_pos (n J : ℕ) : 0 < pressure n J := by
  have := period_pos n J
  have := bits_pos n
  unfold pressure
  positivity

theorem slice_gap (hh : 0 < H) (hp : 0 < n) (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H)
    (hs : Explicit.safe n r) (hc : Explicit.clear n H r) (hj : Odd J)
    (hj' : 216*bits n^3 ≤ 2^J) :
    ∃ k ∈ Icc 1 J, ∃ h < period n J,
      (H:ℝ)/8 ≤ pressure n J * ‖gap n H r (slice n J k h)‖ := by
  obtain ⟨k,hk,b,hb,he⟩ := best_tile n J H r
  have ht := (gap_big hp hn hr hs hc hj hj').trans he
  have h₀ : k ≠ 0 := by
    rintro rfl
    rw [tile_zero,norm_zero,mul_zero] at ht
    exact (not_le.mpr (by positivity : (0:ℝ)<H/8)) ht
  obtain ⟨h,hl,hu⟩ := choose_slice hk hb H r
  exact ⟨k,mem_Icc.mpr ⟨by omega,hk⟩,h,hl,ht.trans
    (mul_le_mul_of_nonneg_left hu (pressure_pos ..).le)⟩

theorem universal_gap (hh : 0 < H) (hp : 0 < n) (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H)
    (hs : Explicit.safe n r) (hc : Explicit.clear n H r) (hj : Odd J)
    (hj' : 216*bits n^3 ≤ 2^J) (hN : (ground n).card < N) (hJ : J < N) :
    ∃ k ∈ Icc 1 J, ∃ h < period n J,
      ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ v < N, ‖z‖^J * (H/8:ℝ) ≤ pressure n J *
        ‖gap n H r (product n J k h (z*character N v 1))‖ := by
  obtain ⟨k,hk,h,hl,hu⟩ := slice_gap hh hp hn hr hs hc hj hj'
  have hv := (mem_Icc.mp hk).2
  refine ⟨k,hk,h,hl,fun z hz => ?_⟩
  obtain ⟨v,hv',he⟩ := product_gap hN (hv.trans_lt hJ) J H r h z
  refine ⟨v,hv',?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left he (pressure_pos ..).le)
  rw [mul_left_comm (pressure n J)]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hz hv)
    hu (by positivity) (by positivity)

end
end Moments


end A262954
