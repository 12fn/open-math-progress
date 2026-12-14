import Bprecise
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def fiberW (R : ℕ) := feeCost^2 * (sharpW R * Real.exp 8)

lemma fiberW_pos (R : ℕ) : 0 < fiberW R := by
  have := feeCost_pos
  have := sharpW_pos R
  unfold fiberW; positivity

lemma fiberW_bound {R : ℕ} (hr : High R) :
    fiberW R ≤ feeCost^3 * Real.exp 10 * Real.exp (mass (smallMods R)) := by
  have h := hr.fee.trans (mul_le_mul_of_nonneg_left (fee_upper (small_prime R)) feeCost_pos.le)
  rw [Real.exp_add] at h
  unfold fiberW
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (Real.exp_pos 8).le) (sq_nonneg feeCost)).trans ?_
  rw [show (10:ℝ) = 2+8 by norm_num,Real.exp_add]
  exact le_of_eq (by ring)

lemma precise_fibers_count {R k X V m : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m) (h : m ≤ X)
    (hτ : (divs X m).card ≤ V^350) (ho : Ordinary R X k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR R) (hr : High R) (hs : FullMod R m) :
    (((evenCap X R m).biUnion (rowK X V m)).card : ℝ) ≤
    (4 * X * fiberW R / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ hd => precise_row_count hX hV hm hd ho hdm hsize hr hs)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · refine (mul_le_mul_of_nonneg_left (evenCap_avg hm h ho hdm hsize hr) (by positivity :
      0 ≤ (4 * (X:ℝ) * feeCost ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹)).trans ?_
    exact le_of_eq (by unfold fiberW; ring)
  · have hc : ((evenCap X R m).card:ℝ) ≤ (V:ℝ)^350 := by
      exact_mod_cast ((card_filter_le _ _).trans ((card_filter_le _ _).trans hτ) : (evenCap X R m).card ≤ V^350)
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (V:ℝ)^640)).trans
      (le_of_eq (by rw [← pow_add]))

lemma preciseCover_count {R X V : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V)
    (hτ : ∀ m ≤ X, (divs X m).card ≤ V^350) {A : Finset ℕ} (ha : A ⊆ Icc 3 (X / V^1000))
    (ho : ∀ m ∈ A, ∃ k, Ordinary R X k ∧ m ∣ k)
    (hsize : X ≤ sizeR R) (hr : High R) (hs : ∀ m ∈ A, FullMod R m) :
    ((preciseCover R X V A).card : ℝ) ≤
    4 * X * fiberW R * (∑ m ∈ A, (m:ℝ)⁻¹) / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  have hV0 : 0 < V := by omega
  unfold preciseCover
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  have hstep (m : ℕ) (hm : m ∈ A) :
      (((evenCap X R m).biUnion (rowK X V m)).card : ℝ) ≤
        (4 * X * fiberW R / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ha hm)
    have h := hu.trans (Nat.div_le_self ..)
    obtain ⟨k,hk,hd⟩ := ho m hm
    exact precise_fibers_count hX hV hl h (hτ m h) hk hd hsize hr (hs m hm)
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · exact le_of_eq (by ring)
  · have hc : (A).card ≤ X / V^1000 :=
      (card_le_card ha).trans (by rw [Nat.card_Icc]; generalize X / V^1000 = u; omega)
    have hh : ((A).card:ℝ) * (V:ℝ)^1000 ≤ X := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hc
    rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
    exact hh



#print axioms preciseCover_count
