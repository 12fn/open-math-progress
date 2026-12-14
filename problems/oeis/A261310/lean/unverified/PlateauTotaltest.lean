import PlateauRank
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Plateau
open ZeroSpacing.Profile (scale price scale_pos scale_next price_drop price_anti
  deposit dues deposit_step deposit_end rank_sum eligible_scaled label_exists substantial)
variable {b n N i : ℕ} {E : Finset ℕ}

theorem low_label (h : Cycle b n) (w : Sparse E b n N) (hi : i ∈ bucket E (b+1) n) :
    (g i:ℚ) ≤ X b * scale 46 := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_bucket.mp hi
  have hv := (h.size hl hr.le).1
  have hh := Nat.gcd_le_left (X i) (Nat.pos_of_ne_zero (h.mid i hl hr))
  change g i ≤ a i at hh
  have h₁ : denom i ≠ 1 := by
    have he := denom_eq i
    intro hu;rw [hu,one_mul] at he;omega
  have h₃ : 3 ≤ denom i := by have := denom_mod_two i;omega
  have hq := Nat.mul_le_mul_right (g i) h₃
  rw [←denom_eq] at hq
  have ht : X i ≤ X b + expense E b n := by unfold X expense;omega
  have hd := Fine.ratio_small w.cost (by have := w.long;omega)
  have hx : 3000 * g i ≤ 1001 * X b := by omega
  have hz : (3000:ℚ) * g i ≤ 1001 * X b := by exact_mod_cast hx
  have hy : (1001:ℚ)/3000 ≤ scale 46 := by norm_num [scale]
  linarith only [hz,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℚ) (X b))]


theorem large_sum (h : Cycle b n) (w : Sparse E b n N) :
    100 * (∑ i ∈ bucket E (b+1) n with substantial b N i, g i) < 98 * X b := by
  let S := (bucket E (b+1) n).filter (substantial b N)
  have hp : ∀ i ∈ S, ∃ x, 46 ≤ x ∧ x ≤ N/5 ∧ Fine.eligible E b x i ∧
      (g i:ℚ) ≤ X b * scale x := by
    intro i hi
    obtain ⟨he,hg⟩ := mem_filter.mp hi
    exact label_exists (mem_bucket.mp he).2 (low_label h w he) (by have := w.long;omega) hg
  choose! x hx using hp
  exact core_bound h w (S:=S) (x:=x) (filter_subset _ _)
    (fun i hi => (hx i hi).1)
    (fun i hi => (hx i hi).2.1)
    (fun i hi => (hx i hi).2.2.1)
    (fun i hi => (hx i hi).2.2.2)

theorem tail_step {H : ℕ} (h : 240 ≤ H) :
    2500 * ((H:ℚ)+2)^2 * scale (H+2) ≤ 2500 * ((H:ℚ)+1)^2 * scale (H+1) := by
  have hp : (240:ℚ) ≤ H := by exact_mod_cast h
  have hh : 20*((H:ℚ)+2)^2 ≤ 21*((H:ℚ)+1)^2 := by nlinarith
  rw [scale_next (by omega : 24 ≤ H+1)]
  linarith only [mul_le_mul_of_nonneg_right hh (scale_pos (H+1)).le]

theorem tail_scale {H : ℕ} (hh : 240 ≤ H) :
    2500 * ((H:ℚ)+1)^2 * scale (H+1) < 3875 := by
  induction H,hh using Nat.le_induction with
  | base => norm_num [scale]
  | succ H ht ih =>
    rw [Nat.cast_succ,add_assoc,show (1:ℚ)+1=2 by norm_num]
    exact (tail_step ht).trans_lt ih

variable (w : Sparse E b n N)
include w

theorem tail_card :
    100 * (E.card:ℚ) * scale (N/5+1) < 1 := by
  have hs : 3875 * E.card ≤ 25 * (N/5+1)^2 := by
    apply w.few.trans
    have := Nat.pow_le_pow_left (by omega : N ≤ 5*(N/5+1)) 2
    rw [mul_pow] at this
    exact this
  have he : 3875 * (E.card:ℚ) ≤ 25 * ((↑(N/5):ℚ)+1)^2 := by exact_mod_cast hs
  have hh := tail_scale (by have := w.long;omega : 240 ≤ N/5)
  linarith only [hh,mul_le_mul_of_nonneg_right he (scale_pos (N/5+1)).le]


theorem small_sum :
    100 * (∑ i ∈ bucket E (b+1) n with ¬substantial b N i, g i) < X b := by
  let F := (bucket E (b+1) n).filter fun i => ¬substantial b N i
  have hf : F ⊆ E := fun i hi => (mem_bucket.mp (mem_filter.mp hi).1).2
  have hg : ∑ i ∈ F, (g i:ℚ) ≤ (E.card:ℚ) * (X b * scale (N/5+1)) := by
    calc
      _ ≤ ∑ _i ∈ F, (X b:ℚ) * scale (N/5+1) :=
        sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      _ = (F.card:ℚ) * (X b * scale (N/5+1)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hf)
        (mul_nonneg (by positivity) (scale_pos _).le)
  have hp : 0 < (X b:ℚ) := by unfold X;positivity
  have hx := mul_lt_mul_of_pos_left (tail_card w) hp
  have hh : 100 * (∑ i ∈ F, (g i:ℚ)) < X b := by linarith only [hg,hx]
  exact_mod_cast hh

theorem impossible (h : Cycle b n) : False := by
  have hh := large_sum h w
  have hu := small_sum w
  have hx := h.bucket_total E
  have hd := Fine.ratio_small w.cost (by have := w.long;omega)
  rw [←sum_filter_add_sum_filter_not _ (substantial b N) g] at hx
  omega


end ZeroSpacing.Plateau


