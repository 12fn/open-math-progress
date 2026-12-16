import Bglobal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma avoidK_empty {R Y : ℕ} (hr : Ready R) (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R) :
    Real.log (sizeR R) * ((avoidK ∅ R Y).card:ℝ) ≤ (countCost+1) * Y := by
  have h1 := avoidK_count hr hY hy (empty_subset _) (by simp)
  simp [mass] at h1
  have hR : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by have := hr.hr; omega)
  have h2 := inv_le_one_of_one_le₀ (one_le_pow₀ hR (n:=2))
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg Y)
  simpa [inv_pow] using add_le_add_right h2 countCost

lemma witness_count :
    ∀ᶠ x : ℕ in atTop, Real.log (2*x:ℕ) * ((witnesses x).card:ℝ) ≤
      (33 * (countCost + 1) + 1) * ((2*x:ℕ):ℝ) := by
  have ht : Tendsto (fun x => scale x - 1) atTop atTop := by
    apply tendsto_atTop.2
    exact fun n => (scale_top.eventually (eventually_ge_atTop (n+1))).mono fun _ h => by omega
  filter_upwards [scale_top.eventually ready_top,ht.eventually ready_top,eventually_ge_atTop 1]
    with x hr hr' hx
  let R := scale x
  have hR : 1 ≤ R := by have : 4 ≤ R := hr.hr; omega
  let Y := 2*x
  have hY : sizeR (R-1) ≤ Y := (scale_lt (rfl : scale x = R) hR).le
  have hy : Y ≤ sizeR R := scale_le x
  have h1 := avoidK_empty hr hY hy
  have h2 := avoidK_empty hr' (size_mono (Nat.sub_le _ 1)) le_rfl
  have h3 := early_bound hr.toHigh
  let A := avoidK ∅ R Y
  let B := avoidK ∅ (R-1) (sizeR (R-1))
  have hc : ((witnesses x).card:ℝ) ≤ (A.card:ℝ) + B.card + sizeR (R-2) := by
    have hu := (card_le_card (cover_witnesses rfl hr hr')).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hu
    exact_mod_cast hu
  have h4 : Real.log (sizeR R) * B.card ≤ 32 * ((countCost+1)*Y) := by
    refine (mul_le_mul_of_nonneg_right (adjacent_log hR) (Nat.cast_nonneg B.card)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact h2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hY)
      (by have := countCost_pos; positivity))
  have hlog := Real.log_le_log (by unfold Y; positivity : (0:ℝ) < Y)
    (Nat.cast_le.mpr hy)
  have h5 := h3.trans (Nat.cast_le.mpr hY)
  refine (mul_le_mul hlog hc (Nat.cast_nonneg _) (log_nat_nonneg _)).trans ?_
  rw [mul_add,mul_add]
  refine (add_le_add (add_le_add h1 h4) h5).trans ?_
  unfold Y
  exact le_of_eq (by ring)

noncomputable def meanBound := 8 * (33 * (countCost + 1) + 1)

theorem bounded_witness_mean :
    ∀ᶠ x : ℕ in atTop, ((witnesses x).card:ℝ) ≤ meanBound * (Nat.primesLE x).card := by
  have ht : Tendsto (fun x : ℕ => 2*x) atTop atTop := by
    apply tendsto_atTop.2
    exact fun n => (eventually_ge_atTop n).mono fun x hx => by omega
  filter_upwards [witness_count,ht.eventually prime_lower,eventually_ge_atTop 1]
    with x hw hp hx
  have he : ⌊((2*x:ℕ):ℝ)/2⌋₊ = x := by
    push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Nat.floor_natCast]
  rw [he] at hp
  have hl := Real.log_pos (by exact_mod_cast (show 1 < 2*x by omega) : (1:ℝ) < (2*x:ℕ))
  rw [div_le_iff₀ (by positivity)] at hp
  apply le_of_mul_le_mul_left _ hl
  apply hw.trans
  unfold meanBound
  have := countCost_pos
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (le_of_eq (by ring))

#print axioms bounded_witness_mean
