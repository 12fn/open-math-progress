import ClumpSpread
open Finset OMA.S_oeis_a268298
namespace A268298


def shortProduct (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g h x y, 3*n=g*y*(h*x) ∧ EntPair (R^30) L g h x y ∧ g*(x*(y-x)) ≤ R^24

def longGap (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g h x y, 3*n=g*y*(h*x) ∧ EntPair (R^30) L g h x y ∧ g ≤ R^6 ∧ R^11 ≤ g*(y-x)

def narrowRatio (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g x, 0<g ∧ 0<x ∧ R^2 ≤ g ∧ g*x ≤ R^15 ∧
    ∃ h y, 3*n=g*y*(h*x) ∧ Tight R L ((h:ℝ)/g) ∧ x<y ∧ g*(y-x) ≤ R^11

lemma count_short_product {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0<R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, shortProduct R L n) :
    (S.card:ℝ) ≤ ↑(R^24)*(72*L+1)*(1+Real.log ↑(R^24))*(1+Real.log ↑(R^24)) := by
  apply ent_hyper_three (R^24)
    (fun g x d n => ∃ h, 3*n=g*(x+d)*(h*x) ∧ EntPair (R^30) L g h x (x+d))
    _ (by positivity) (Nat.succ_le_of_lt (by positivity))
  · intro n hn
    obtain ⟨g,h,x,y,he,e,hp⟩ := hc n hn
    refine ⟨g,x,y-x,e.gpos,e.xpos,Nat.sub_pos_of_lt e.xy,hp,h,?_⟩
    rw [Nat.add_sub_of_le e.xy.le]
    exact ⟨he,e⟩
  intro g x d V hv
  apply ent_card_image (fun h => EntPair (R^30) L g h x (x+d)) (fun h => g*(x+d)*(h*x)) _
  · intro n hn;obtain ⟨h,he,e⟩ := hv n hn;exact ⟨h,e,he⟩
  exact ent_h_card hl

