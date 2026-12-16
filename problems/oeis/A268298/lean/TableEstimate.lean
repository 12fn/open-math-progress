import TableCauchy
open Finset OMA.S_oeis_a268298
namespace A268298

noncomputable def tableLoss (p : ℕ) : ℝ :=
  ((1-3/2)*(1-1/(p:ℝ))+3/2)*((1-(3/2:ℝ)⁻¹)*(1-1/(p:ℝ))^2+(3/2:ℝ)⁻¹)

lemma tableEntries_prod {S : Finset ℕ} {B : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hd : tableMod S ∣ B) :
    ((tableEntries B).card:ℝ)^2 ≤ (B:ℝ)^4 * ∏ p ∈ S, tableLoss p := by
  have sub {T : Finset ℕ} (ht : T ⊆ S) : tableMod T ∣ B :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) ht).trans hd
  have h1 := tableWeight_mean (S:=S) (U:=range (B^2)) (fun n => n) (3/2)
    (↑(B^2:ℕ):ℝ) (fun p => 1-1/(p:ℝ))
    (fun T ht => tableMod_mean (fun p hp => hs p (ht hp)) (dvd_pow (sub ht) (by decide)))
  have h2 := tableWeight_mean (S:=S) (U:=range B ×ˢ range B)
    (fun z => z.1*z.2) (3/2:ℝ)⁻¹ ((B:ℝ)^2) (fun p => (1-1/(p:ℝ))^2)
    (fun T ht => tableMod_pair (fun p hp => hs p (ht hp)) (sub ht))
  have h := tableEntries_weighted B _ (tableWeight_pos S (by norm_num : (0:ℝ)<3/2))
  simp_rw [tableWeight_inv] at h
  rw [h1,h2,Nat.cast_pow] at h
  unfold tableLoss
  rw [prod_mul_distrib]
  convert! h using 1
  ring

lemma tableLoss_est {p : ℕ} (hp : Nat.Prime p) :
    0 ≤ tableLoss p ∧ tableLoss p ≤ 1-1/(p:ℝ)/8 := by
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h1
  have h3 : (0:ℝ) ≤ 1/p := by positivity
  have h : tableLoss p = 1-(1/(p:ℝ))/6+(1/(p:ℝ))^3/6 := by unfold tableLoss;ring
  rw [h]
  constructor
  · nlinarith [pow_nonneg h3 3]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 2) h3]

noncomputable def recipMass (S : Finset ℕ) := ∑ p ∈ S, 1/(p:ℝ)

lemma tableLoss_prod {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (1+recipMass S/8) * (∏ p ∈ S, tableLoss p) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [recipMass]
  | @insert p S hp ih =>
    have h := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hu := prod_nonneg (s:=S) (f:=tableLoss) (fun q hq => (tableLoss_est (hs' q hq)).1)
    have ha : 0 ≤ recipMass S := sum_nonneg fun _ _ => by positivity
    rw [show recipMass (insert p S)=1/(p:ℝ)+recipMass S from sum_insert hp,
      prod_insert hp,← mul_assoc]
    apply le_trans _ (ih hs')
    apply mul_le_mul_of_nonneg_right _ hu
    apply (mul_le_mul_of_nonneg_left (tableLoss_est h).2 (by positivity :
      0 ≤ 1+(1/(p:ℝ)+recipMass S)/8)).trans
    have hh : (0:ℝ) ≤ 1/p := by positivity
    generalize (1:ℝ)/p=x at hh ⊢
    nlinarith [mul_nonneg ha hh]
#print axioms tableLoss_prod
#print axioms tableEntries_prod
