import EntBoxes
open Finset OMA.S_oeis_a268298
namespace A268298


lemma ent_cover_both {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, ∃ g h x y, 3*n=g*y*(h*x) ∧ EntPair (R^6) L g h x y) :
    (S.card:ℝ) ≤ 18*R^3*((12*L+2)*R^2)*(1+Real.log (18*R^3))*(1+Real.log (R^2))
      + R^4*(72*L+1)*(1+Real.log (R^4))*(1+Real.log (R^4)) := by
  classical
  let p (n : ℕ) := ∃ g h x y, 3*n=g*y*(h*x) ∧ EntPair (R^6) L g h x y ∧ g ≤ R^2
  rw [← card_filter_add_card_filter_not (s:=S) p,Nat.cast_add]
  apply add_le_add
  · exact ent_small_g hr hl (fun n hn => (mem_filter.mp hn).2)
  apply ent_large_g hr hl
  intro n hn
  obtain ⟨hn,hn'⟩ := mem_filter.mp hn
  obtain ⟨g,h,x,y,he,e⟩ := hc n hn
  exact ⟨g,h,x,y,he,e,lt_of_not_ge fun hh => hn' ⟨g,h,x,y,he,e,hh⟩⟩

lemma ent_estimate {R : ℕ} {S : Finset ℕ} (hr : 0 < R)
    (hc : ∀ n ∈ S, ∃ g h x y, 3*n=g*y*(h*x) ∧
      EntPair (R^6) (4*Real.log (18*R^6)) g h x y) :
    (S.card:ℝ) ≤ 1189*R^5*(1+Real.log (18*R^6))^3 := by
  let r := (R:ℝ)
  have hr1 : 1 ≤ r := by unfold r;exact_mod_cast (show 1 ≤ R from hr)
  have hr0 : 0 < r := by linarith
  have h (i : ℕ) : 1 ≤ r^i := one_le_pow₀ hr1
  have hu : 1 ≤ 18*r^6 := by linarith [h 6]
  let A := 1+Real.log (18*r^6)
  have ha : 1 ≤ A := le_add_of_nonneg_right (Real.log_nonneg hu)
  have hA : 0 ≤ A := by linarith
  have hL : 0 ≤ 4*Real.log (18*r^6) := mul_nonneg (by norm_num) (Real.log_nonneg hu)
  have h2 : 1+Real.log (r^2) ≤ A := by
    unfold A;gcongr;exact (pow_le_pow_right₀ hr1 (by decide : 2 ≤ 6)).trans (by linarith [h 6])
  have h3 : 1+Real.log (18*r^3) ≤ A := by
    unfold A;gcongr;norm_num
  have h4 : 1+Real.log (r^4) ≤ A := by
    unfold A;gcongr;exact (pow_le_pow_right₀ hr1 (by decide : 4 ≤ 6)).trans (by linarith [h 6])
  have ha2 := Real.log_nonneg (h 2)
  have ha3 := Real.log_nonneg (show 1 ≤ 18*r^3 by linarith [h 3])
  have ha4 := Real.log_nonneg (h 4)
  have hb : 12*(4*Real.log (18*r^6))+2 ≤ 50*A := by unfold A;linarith
  have hd : 72*(4*Real.log (18*r^6))+1 ≤ 289*A := by unfold A;linarith
  apply (ent_cover_both hr hL hc).trans
  calc
    _ ≤ 18*r^3*(50*A*r^2)*A*A + r^5*(289*A)*A*A := by
      change 18*r^3*((12*(4*Real.log (18*r^6))+2)*r^2)*(1+Real.log (18*r^3))*(1+Real.log (r^2))
        +r^4*(72*(4*Real.log (18*r^6))+1)*(1+Real.log (r^4))*(1+Real.log (r^4)) ≤ _
      gcongr;first | exact hr1 | norm_num
    _ = 1189*r^5*A^3 := by ring

