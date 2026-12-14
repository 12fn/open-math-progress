import SoftBase
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {A W b n d k j v : ℕ}

def massLayers (b n W v : ℕ) := ∑ j ∈ range v, (aboveSize b n (W*2^(j+1))).card

theorem layer_cost (d W v : ℕ) :
    2^((range v).filter (fun j => W*2^(j+1) < d)).card * W ≤ W+d := by
  induction v with
  | zero => simp
  | succ v ih =>
    by_cases hv : W*2^(v+1) < d
    · have hc : ((range (v+1)).filter (fun j => W*2^(j+1) < d)).card ≤ v+1 :=
        (card_filter_le _ _).trans (card_range _).le
      apply (Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by decide : 0 < 2) hc)).trans
      rw [mul_comm];omega
    rw [range_add_one,filter_insert,if_neg hv]
    exact ih

theorem softLimit.layers (hs : softLimit b n W A) (hw : 0 < W) (v : ℕ) :
    massLayers b n W v ≤ A := by
  have hv := hs.weight hw _ (fun i _ => layer_cost (g i) W v)
  unfold massLayers aboveSize
  simp only [card_filter] at hv ⊢
  rwa [sum_comm]

theorem Cycle.soft_time (h : Cycle b n) (hc : ¬(X n).Prime) (hb : B b ≤ W) :
    T b n ≤ cappedMass b n W + W := by
  have hh := sum_le_sum (s:=events b n) (fun i hi =>
    le_min (h.gap_control hi).1 ((h.wait_root hi).trans hb))
  have hf := h.final_post hc
  have hv := h.previous_value h.lt le_rfl
  rw [h.stop] at hv
  have := waits_full h.lt
  unfold T cappedMass
  omega

theorem Cycle.soft_expense (h : Cycle b n) (hc : ¬(X n).Prime) (hb : B b ≤ W)
    (hs : softLimit b n W A) (ha : 1 ≤ A) (j : ℕ) :
    expense (aboveSize b n (W*2^j)) b n ≤ 64*(A*W)*2^j := by
  have hw : 0 < W := (by have := h.root112 hc;omega)
  have h1 := h.soft_time hc hb
  unfold T at h1
  have h2 := hs.mass hw
  have h3 := capped_below b n W j
  have h4 := Nat.mul_le_mul_left (2^j) h2
  have h5 := Nat.le_mul_of_pos_left W ha
  have h6 := Nat.le_mul_of_pos_right (A*W) (by positivity : 0 < 2^j)
  unfold expense
  linarith only [hw,h1,h2,h3,h4,h5,h6]

end ZeroSpacing

