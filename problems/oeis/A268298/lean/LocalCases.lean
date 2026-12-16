import LocalClose
open Finset OMA.S_oeis_a268298
namespace A268298

def localShort (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g h x y, 3*n=g*y*(h*x) ∧ EntPair (R^48) L g h x y ∧ g*(x*(y-x)) ≤ R^36

def localLong (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g h x y, 3*n=g*y*(h*x) ∧ EntPair (R^48) L g h x y ∧ g ≤ R^12 ∧ x ≤ R^6*(y-x)

def localNarrow (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g x, 0<g ∧ 0<x ∧ g ≤ R^12 ∧ g*x ≤ R^24 ∧
    ∃ h y, 3*n=g*y*(h*x) ∧ Tight (R^3) L ((h:ℝ)/g) ∧ localBox g h L ((g:ℝ)*R^12) y x

lemma local_count_short {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0<R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, localShort R L n) :
    (S.card:ℝ) ≤ ↑(R^36)*(72*L+1)*(1+Real.log ↑(R^36))*(1+Real.log ↑(R^36)) := by
  apply ent_hyper_three (R^36)
    (fun g x d n => ∃ h, 3*n=g*(x+d)*(h*x) ∧ EntPair (R^48) L g h x (x+d))
    _ (by positivity) (Nat.succ_le_of_lt (by positivity))
  · intro n hn
    obtain ⟨g,h,x,y,he,e,hp⟩ := hc n hn
    refine ⟨g,x,y-x,e.gpos,e.xpos,Nat.sub_pos_of_lt e.xy,hp,h,?_⟩
    rw [Nat.add_sub_of_le e.xy.le]
    exact ⟨he,e⟩
  intro g x d V hv
  apply ent_card_image (fun h => EntPair (R^48) L g h x (x+d)) (fun h => g*(x+d)*(h*x)) _
  · intro n hn;obtain ⟨h,he,e⟩ := hv n hn;exact ⟨h,e,he⟩
  exact ent_h_card hl

lemma local_short_choice {R g h x y : ℕ} {L : ℝ} (hr : 0<R)
    (e : EntPair (R^48) L g h x y)
    (hu : R^12 ≤ g ∨ g*(y-x) ≤ R^12) :
    g*(x*(y-x)) ≤ R^36 := by
  have hh := e.height
  have hg := e.gpos
  have hb : g*y ≤ R^24 := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (by rw [← pow_mul];exact hh.2.2.2.1)
  rcases hu with hu|h
  · apply (Nat.mul_le_mul_left_iff (by positivity : 0 < R^12)).mp
    rw [← pow_add]
    apply le_trans _ e.bound
    calc
      _ ≤ h * (g*(x*y)) := by exact Nat.mul_le_mul (hu.trans hh.2.1.le) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      _ = _ := by ring
  · rw [mul_left_comm]
    have h1 := (Nat.le_mul_of_pos_left y hg).trans hb
    exact (Nat.mul_le_mul (e.xy.le.trans h1) h).trans (by rw [← pow_add])

def localCases (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  localShort R L n ∨ localLong R L n ∨ localNarrow R L n ∨ localCluster R L n
