import Compare
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def scarce (t H : ℕ) := (range (t^(400000*H+1))).filter fun n =>
  Regular t H (100000*H+2) n ∧
    (live n (t^(100000*H)) (t^(100000*H+1))).card ≤ t^(100000*H-2)

lemma scarce_bound {H : ℕ} (hH : 10000000 ≤ H) :
    ∀ᶠ t : ℕ in atTop, (scarce t H).card ≤ t^(249800*H+2) := by
  filter_upwards [eventually_ge_atTop 144,tau_available ((106000*H+1)*2),
    log_room (106000*H+1),scaled_log (4*(↑(100000*H+1:ℕ):ℝ)) 40] with t ht hτ hlog hscale
  let D := t^(106000*H)
  let R := t^(105100*H)
  let B := t^(100000*H+1)
  have ht0 : 0 < t := by omega
  have ht1 : 1 < t := by omega
  have hD : R*(t^(3*H))^240 ≤ D := by
    dsimp [D,R]
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right ht0 (by omega)
  have hQ : D*5 ≤ t^(106000*H+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hq : 0 < D*5 := by unfold D; positivity
  have hB : 7 ≤ B := le_trans (by omega : 7 ≤ t) (Nat.le_self_pow (by omega) _)
  have hJ : B < t^(100000*H+2) := Nat.pow_lt_pow_right ht1 (by omega)
  have hb : B^42 ≤ R^40 := by
    dsimp [B,R]
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right ht0 (by omega)
  have hg : (4*log B)^40 ≤ t := by
    rw [show B = t^(100000*H+1) by rfl,Nat.cast_pow,Real.log_pow,←mul_assoc]
    exact hscale
  have hx : t^(100000*H) = t^(100000*H-2)*t^2 := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have hh := supply (E := scarce t H) (by omega : 100 ≤ t) hH hD
    (fun _ h => (mem_filter.mp h).2.1) hB hJ (pow_pos ht0 _) hb hg hx (fun _ h => (mem_filter.mp h).2.2)
  apply compare_power ht hH hq hQ hτ _ (hlog _ hq hQ) hh
  have hle : t^(400000*H+1) ≤ D^4 := by
    unfold D
    rw [←pow_mul]
    exact Nat.pow_le_pow_right ht0 (by omega)
  exact (filter_subset _ _).trans (range_mono (hle.trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right D (by decide : 0 < 5)) _)))

def excluded (t H : ℕ) := atypical t H ∪ scarce t H

lemma excluded_bound {H : ℕ} (hH : 10000000 ≤ H) :
    ∀ᶠ t : ℕ in atTop, (excluded t H).card ≤ 2*t^(249800*H+2) := by
  filter_upwards [atypical_bound hH,scarce_bound hH] with t h1 h2
  exact (card_union_le ..).trans ((Nat.add_le_add h1 h2).trans_eq (two_mul _).symm)

end
end A270706.Level
