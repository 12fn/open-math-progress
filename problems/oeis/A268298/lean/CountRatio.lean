import CountLong
open Finset OMA.S_oeis_a268298
namespace A268298


lemma count_ratio_row {R g x : ℕ} {L : ℝ} {S : Finset ℕ}
    (hr : 0 < R) (hl : 0 ≤ L) (hg : R^2 ≤ g)
    (hc : ∀ n ∈ S, ∃ h y, 3*n=g*y*(h*x) ∧ Tight R L ((h:ℝ)/g) ∧
      x<y ∧ g*(y-x) ≤ R^11) :
    (S.card:ℝ) ≤ (72*(L+16)+1)*(R:ℝ)^9 := by
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg
  have hb : (R:ℝ)^11/g ≤ (R:ℝ)^9 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_left (R^9) hg).trans' (le_of_eq (by rw [← pow_add]))
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hh : (72*(L+16)*g/(R:ℝ)^4+1)*(R^11/g) ≤ (72*(L+16)+1)*(R:ℝ)^9 := by
    rw [add_mul,one_mul,add_mul (72*(L+16)),one_mul]
    apply add_le_add _ hb
    rw [show 72*(L+16)*g/(R:ℝ)^4*(R^11/g)=72*(L+16)*R^7 by field_simp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr' (by decide : 7 ≤ 9)) (by positivity)
  apply le_trans _ hh
  apply count_layer (fun (h n : ℕ) => ∃ y, 3*n=g*y*(h*x) ∧ Tight R L ((h:ℝ)/g) ∧
      x<y ∧ g*(y-x) ≤ R^11) (by positivity) hc
  · intro I hi
    apply tight_card hr hg0 hl
    intro h hh'
    obtain ⟨_,_,_,ht,_⟩ := hi h hh'
    exact ht
  intro h T ht
  apply ent_card_image (fun y => x<y ∧ g*(y-x) ≤ R^11) (fun y => g*y*(h*x))
  · intro n hn
    obtain ⟨y,he,_,hy⟩ := ht n hn
    exact ⟨y,hy,he⟩
  intro I hi
  have hs : I ⊆ Ioc x (x+R^11/g) := by
    intro y hy
    obtain ⟨h1,h2⟩ := hi y hy
    rw [mul_comm] at h2
    have := (Nat.le_div_iff_mul_le hg0).mpr h2
    exact mem_Ioc.mpr ⟨h1,by omega⟩
  have h1 := card_le_card hs
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at h1
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le hg0).mp h1

lemma count_ratio {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, narrowRatio R L n) :
    (S.card:ℝ) ≤ ↑(R^15)*((72*(L+16)+1)*(R:ℝ)^9)*(1+Real.log ↑(R^15)) := by
  apply ent_hyper_two (R^15) (R^15)
    (fun g x n => R^2 ≤ g ∧ ∃ h y, 3*n=g*y*(h*x) ∧ Tight R L ((h:ℝ)/g) ∧
      x<y ∧ g*(y-x) ≤ R^11) _ (by positivity) le_rfl
  · intro n hn
    obtain ⟨g,x,hg,hx,hg',he,h⟩ := hc n hn
    exact ⟨g,x,hg,hx,he,hg',h⟩
  intro g x T ht
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨n,hn⟩ := hne
  exact count_ratio_row hr hl (ht n hn).1 fun n hn => (ht n hn).2

