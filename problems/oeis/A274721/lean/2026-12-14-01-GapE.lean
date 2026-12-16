import GapD
namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

theorem sum_div (hq : 0 < Q) (m : ℕ) :
    ∑ v ∈ Finset.range Q, (m+v)/Q = m := by
  induction m with
  | zero =>
    exact Finset.sum_eq_zero fun v hv => by
      rw [zero_add,Nat.div_eq_of_lt (Finset.mem_range.mp hv)]
  | succ m ih =>
    have h := Finset.sum_range_succ' (fun v => (m+v)/Q) Q
    rw [Finset.sum_range_succ,ih,Nat.add_div_right _ hq] at h
    rw [add_zero] at h
    refine Eq.trans (b:=∑ v ∈ Finset.range Q, (m+(v+1))/Q) ?_ (by omega)
    exact Finset.sum_congr rfl fun v _ => by rw [show m+1+v = m+(v+1) by omega]

def choices (Q p v : ℕ) := bases (p/Q) ((p+v)/Q-p/Q) ((2*p+v)/Q-2*(p/Q))

theorem choice_eq {v b : ℕ} (_hv : v < Q) : b ∈ choices Q p v ↔ b < 30 ∧
    live b ∧ live (b+(p+v)/Q) ∧ live (b+(2*p+v)/Q) := by
  have hu : p/Q ≤ (p+v)/Q := Nat.div_le_div_right (by omega)
  have hw : 2*(p/Q) ≤ (2*p+v)/Q :=
    (show 2*(p/Q) ≤ (p+p)/Q by rw [two_mul];exact Nat.div_add_div_le_add_div).trans
      (Nat.div_le_div_right (by omega))
  simp only [choices,bases,Finset.mem_filter,Finset.mem_range,three,Bool.and_eq_true,
    and_assoc,add_assoc b,Nat.add_sub_of_le hu,Nat.add_sub_of_le hw]

theorem count_choices (hq : 0 < Q) (hp : 31*Q ≤ p) (hp' : 2*p ≤ 83*Q)
    {v : ℕ} (hv : v < Q) :
    4 ≤ (choices Q p v).card ∧ 76 ≤ (choices Q p v).card + (2*p+v)/Q := by
  have ha : 31 ≤ p/Q := (Nat.le_div_iff_mul_le hq).mpr hp
  have ha' : p/Q < 42 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have he : (2*p+v)/Q < 84 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have h0 := Nat.add_div (a:=p) (b:=v) hq
  rw [Nat.div_eq_of_lt hv] at h0
  have h1 := Nat.add_div (a:=p) (b:=p+v) hq
  rw [show p+(p+v)=2*p+v by omega] at h1
  rw [choices,bases_card]
  split at h0 <;> split at h1 <;>
    have := min_count (u:=(p+v)/Q-p/Q) (w:=(2*p+v)/Q-2*(p/Q)) ha (by omega)
      (by omega) (by omega) (by omega) (by omega) <;> omega

end
end OMA.A274721.Gap
