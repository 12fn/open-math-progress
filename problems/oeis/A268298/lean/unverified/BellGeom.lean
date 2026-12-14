import BellRate
open Finset OMA.S_oeis_a268298
namespace A268298


lemma bell_spread {P T a b c L W : ℝ} (ha : 0 < a) (hd : 1 ≤ b-a)
    (hc : 0 < c) (hbP : b^2<P) (hcP : c^2<P) (hP : P ≤ T^2) (hT : 0<T)
    (ht : T ≤ (b-a)^2) (hl : 0 ≤ L) (hh : |bell P a-bell P b| ≤ 4*L)
    (hn : bell P a-bell P c ≤ (37*(b-a)+4)*L)
    (hw : b-a ≤ W) (hw' : T*(49*(b-a)*L) ≤ W^2) :
    |c-a| ≤ 2*W ∧ |c-b| ≤ 2*W := by
  have ha' : a<b := by linarith
  have hb : b ≤ T := by nlinarith
  have hc' : c ≤ T := by nlinarith
  rw [abs_le] at hh
  have h1 : b < c → c-b ≤ W := by
    intro h
    have hs := bell_chord ha ha' h hcP hc'
    have h2 : bell P b-bell P c ≤ 45*(b-a)*L := by nlinarith [mul_le_mul_of_nonneg_right hd hl]
    have h3 := bell_distance hT hd (by linarith : 0 ≤ c-b) hl (by linarith)
      (by linarith : bell P b-bell P a ≤ 4*L) h2 hs
    nlinarith
  have h2 : c < a → a-c ≤ W := by
    intro h
    have hs := bell_chord hc h ha' hbP hb
    have h3 : bell P a-bell P c ≤ 45*(b-a)*L := by nlinarith [mul_le_mul_of_nonneg_right hd hl]
    have h4 := bell_distance hT hd (by linarith : 0 ≤ a-c) hl (by linarith) hh.2 h3
      (by convert! hs using 1 <;>ring)
    nlinarith
  rw [abs_le,abs_le]
  rcases lt_or_ge b c with h|h
  · specialize h1 h
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  rcases lt_or_ge c a with h'|h'
  · specialize h2 h'
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

