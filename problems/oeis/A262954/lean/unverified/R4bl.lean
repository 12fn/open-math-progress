import R4bk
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

def accepts (n J X _k b : ℕ) := 1/64 < cap n J b ∧
  Real.log X + 1/192 < (b:ℝ)/mesh n J

def main (n J X : ℕ) := (first (ground n) J).filter fun d =>
  accepts n J X d.card (bin n J d.card d)

theorem main_sub (n J X : ℕ) : main n J X ⊆ middle n J := by
  intro d hd
  obtain ⟨hd,hp,_⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd,hp⟩

theorem approx_bounds (hd : d ∈ first (ground n) J) (k : ℕ) :
    approx n J k d - 1/192 ≤ height d ∧ height d ≤ approx n J k d + 1/192 := by
  have h := approx_range hd k
  split at h <;> constructor <;> linarith [h.1,h.2,fee_tiny n J]

theorem main_range (hx : 0 < X) (hd : d ∈ main n J X) :
    X < modulus d ∧ 97*modulus d ≤ 96*(8*n+1) := by
  obtain ⟨hd,h₁,h₂⟩ := mem_filter.mp hd
  refine ⟨?_,below_limit hd h₁⟩
  change Real.log X + 1/192 < approx n J d.card d at h₂
  have he : Real.log X < height d := by linarith only [h₂,(approx_bounds hd d.card).1]
  have hv := mod_val (ground_ps (first_mem.mp hd).1)
  rw [height_gap hd,Real.log_lt_log_iff (by positivity) (by positivity)] at he
  exact_mod_cast he

theorem low_level (hx : 0 < X) (n J : ℕ) :
    middle n J \ main n J X ⊆ level n (2*X) := by
  intro d hd
  obtain ⟨hd,hu⟩ := mem_sdiff.mp hd
  obtain ⟨he,ht⟩ := mem_filter.mp hd
  have hs := (first_mem.mp he).1
  have hl : approx n J d.card d ≤ Real.log X + 1/192 :=
    le_of_not_gt (fun h => hu (mem_filter.mpr ⟨he,ht,h⟩))
  have hh : height d ≤ Real.log ((2:ℝ)*X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [hl,(approx_bounds he d.card).2,Real.log_two_gt_d9]
  have hv := mod_val (ground_ps hs)
  rw [height_gap he,Real.log_le_log_iff (by positivity) (by positivity)] at hh
  exact level_mem.mpr ⟨hs,by exact_mod_cast hh⟩

theorem main_bound (hp : 0 < n) (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H)
    (hs : Explicit.safe n r) (hc : Explicit.clear n H r) (hj : Odd J)
    (hj' : 216*bits n^3 ≤ 2^J) (hx : 0 < X) (hl : 128*bits n*X ≤ H) :
    3*(H:ℝ)/32 ≤ ∑ d ∈ main n J X, summand n H r J d := by
  have he := short_cost hn hr (low_level hx n J) J
  rw [sum_sdiff_eq_sub (main_sub n J X),Nat.cast_mul,Nat.cast_ofNat] at he
  have hh : 128*(bits n:ℝ)*X ≤ H := by exact_mod_cast hl
  linarith only [he,hh,gap_lower hp hn hr hs hc hj hj']


def key (n J : ℕ) (d : Finset ℕ) := (d.card,bin n J d.card d)
def keys (n J X : ℕ) := (main n J X).image (key n J)
def total (n H r J : ℕ) (c : ℕ × ℕ) :=
  ∑ d ∈ cell n J c.1 c.2, err n H r d

variable {c : ℕ × ℕ}

theorem key_info (he : c ∈ keys n J X) :
    c.1 ≤ J ∧ c.2 < period n J ∧ accepts n J X c.1 c.2 := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  obtain ⟨hd,h⟩ := mem_filter.mp hd
  exact ⟨(first_mem.mp hd).2,bin_lt hd _,h⟩

theorem key_count (n J X : ℕ) : (keys n J X).card ≤ (J+1)*period n J := by
  have he : keys n J X ⊆ range (J+1) ×ˢ range (period n J) := by
    intro c hc
    obtain ⟨hk,hb,_⟩ := key_info hc
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),mem_range.mpr hb⟩
  simpa using card_le_card he

theorem cell_iff : d ∈ cell n J c.1 c.2 ↔ d ⊆ ground n ∧ key n J d = c := by
  rcases c with ⟨k,b⟩
  simp only [cell,mem_filter,mem_powerset,key,Prod.mk.injEq]
  grind

theorem cell_fiber (he : c ∈ keys n J X) :
    (main n J X).filter (fun d => key n J d = c) = cell n J c.1 c.2 := by
  obtain ⟨hk,_,ht⟩ := key_info he
  ext d
  rw [mem_filter,cell_iff]
  refine ⟨fun h => ⟨(first_mem.mp (mem_filter.mp h.1).1).1,h.2⟩,?_⟩
  rintro ⟨hd,rfl⟩
  exact ⟨mem_filter.mpr ⟨first_mem.mpr ⟨hd,hk⟩,ht⟩,rfl⟩

theorem grouped (n J X H r : ℕ) :
    ∑ d ∈ main n J X, summand n H r J d =
      ∑ c ∈ keys n J X, weight n J c.1 c.2 * total n H r J c := by
  rw [← sum_fiberwise_of_maps_to (show ∀ d ∈ main n J X, key n J d ∈ keys n J X
    from fun _ hd => mem_image_of_mem _ hd)]
  refine sum_congr rfl fun c hc => ?_
  rw [cell_fiber hc,total,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨_,rfl⟩ := cell_iff.mp hd
  rfl


theorem largest {α : Type} {V : Finset α} {A : ℝ} {C : ℕ}
    (hA : 0 < A) (hC : V.card ≤ C) {f : α → ℝ} (h : A ≤ ∑ v ∈ V, f v) :
    ∃ v ∈ V, 0 < f v ∧ A ≤ C * f v := by
  have hv : V.Nonempty := by
    by_contra! he
    rw [he,sum_empty] at h
    exact hA.not_ge h
  obtain ⟨v,hv,he⟩ := exists_max_image V f hv
  have hb := h.trans (sum_le_card_nsmul V f (f v) he)
  rw [nsmul_eq_mul] at hb
  have hp := pos_of_mul_pos_right (hA.trans_le hb) (Nat.cast_nonneg _)
  exact ⟨v,hv,hp,hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hp.le)⟩

def signedErr (n H r J : ℕ) (c : ℕ × ℕ) :=
  (-1:ℝ)^c.1 * total n H r J c

theorem big_key (hh : 0 < H) (hp : 0 < n) (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H)
    (hs : Explicit.safe n r) (hc : Explicit.clear n H r) (hj : Odd J)
    (hj' : 216*bits n^3 ≤ 2^J) (hx : 0 < X) (hl : 128*bits n*X ≤ H) :
    ∃ c ∈ keys n J X, 3*(H:ℝ)/32 ≤ pressure n J * signedErr n H r J c := by
  have he := main_bound hp hn hr hs hc hj hj' hx hl
  rw [grouped] at he
  obtain ⟨c,hc,hp',hu⟩ := largest (by positivity) (key_count n J X) he
  have ha : weight n J c.1 c.2 * total n H r J c =
      cap n J c.2 * signedErr n H r J c := by rw [weight,signedErr,mul_comm _ (cap ..),mul_assoc]
  rw [ha] at hp' hu
  have ht := pos_of_mul_pos_right hp' (cap_bounds ..).1
  refine ⟨c,hc,hu.trans ?_⟩
  rw [pressure,Nat.cast_mul,mul_assoc _ (bits n : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cap_bounds ..).2 ht.le)
    (by positivity)

end
end Moments


end A262954
