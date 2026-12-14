import R6aq
open OMA.S_oeis_a262954
namespace A262954
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}

def patch (a f : ℕ → ℝ) (S : Finset ℕ) (p : ℕ) := if p ∈ S then f p else a p

theorem patched (ha : Bdd Y X a) (hf : Bdd Y X f) (S : Finset ℕ) :
    Bdd Y X (patch a f S) := by
  intro p hp
  unfold patch;split
  · exact hf p hp
  exact ha p hp

theorem patch_empty (a f : ℕ → ℝ) : patch a f ∅ = a := by ext;simp [patch]

theorem patch_full (P : Finset ℕ) (a f : ℕ → ℝ) (t : ℝ) :
    part P (patch a f P) t = part P f t := by
  refine sum_congr rfl fun d hd => ?_
  rw [show w (patch a f P) d = w f d from prod_congr rfl
    fun p hp => if_pos (mem_powerset.mp hd hp)]

theorem patch_step (hp : p ∈ P) (hs : p ∉ S) (a f : ℕ → ℝ) (t : ℝ) :
    part P (patch a f S) t - part P (patch a f (insert p S)) t =
    (a p-f p)*part (P.erase p) (patch a f S) (t-Real.log p) := by
  rw [part_change hp,show patch a f S p - patch a f (insert p S) p = a p - f p by simp [patch,hs]]
  intro q hq
  simp [patch,(mem_erase.mp hq).1]

theorem erase_pos (h : Control Y X) (ha : Bdd Y X a)
    (hp : p ∈ ps Y X) (hl : ∀ t, 0 ≤ t → 0.005 ≤ part (ps Y X) a t) (t : ℝ) :
    0 ≤ part ((ps Y X).erase p) a t := by
  by_cases ht : 0 ≤ t
  · linarith only [(abs_le.mp (h.error a ha p hp t)).2,hl t ht]
  rw [part_neg (fun q hq => ps_pos q (mem_of_mem_erase hq)) _ (lt_of_not_ge ht)]

theorem down (h : Control Y X) (ha : Bdd Y X a) (hs : S ⊆ ps Y X)
    (hd : ∀ p ∈ ps Y X, a p ≤ Eight.model p)
    (hm : ∑ p ∈ ps Y X, (Eight.model p-a p) ≤ 0.99) :
    ∀ t, 0 ≤ t →
      0.999 - 1.002*(∑ p ∈ S, (Eight.model p-a p)) ≤ part (ps Y X) (patch Eight.model a S) t ∧
      part (ps Y X) (patch Eight.model a S) t ≤ 1.001 := by
  induction S using Finset.induction_on with
  | empty =>
    intro t ht
    rw [patch_empty,sum_empty,mul_zero,sub_zero]
    constructor <;> linarith only [abs_le.mp (h.initial t ht)]
  | @insert p S hp ih =>
    obtain ⟨hp',hs'⟩ := insert_subset_iff.mp hs
    have hi := ih hs'
    have hh := (sum_le_sum_of_subset_of_nonneg hs'
      (fun q hq _ => sub_nonneg.mpr (hd q hq))).trans hm
    intro t ht
    have hu := patched h.base ha S
    have h₁ := erase_pos h hu hp' (fun v hv => by linarith only [(hi v hv).1,hh]) (t-Real.log p)
    have h₂ : part ((ps Y X).erase p) (patch Eight.model a S) (t-Real.log p) ≤ 1.002 := by
      by_cases hv : 0 ≤ t-Real.log p
      · linarith only [(hi _ hv).2,(abs_le.mp (h.error _ hu p hp' (t-Real.log p))).1]
      rw [part_neg (fun q hq => ps_pos q (mem_of_mem_erase hq)) _ (lt_of_not_ge hv)]
      norm_num
    have he := patch_step hp' hp Eight.model a t
    have hw := sub_nonneg.mpr (hd p hp')
    rw [sum_insert hp]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h₂ hw,he,(hi t ht).1]
    linarith only [mul_nonneg hw h₁,he,(hi t ht).2]

end
end Tight
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}

theorem up (h : Control Y X) (ha : Bdd Y X a) (hf : Bdd Y X f)
    (hs : S ⊆ ps Y X) (hu : ∀ p ∈ ps Y X, a p ≤ f p)
    (hl : ∀ t, 0 ≤ t → 0.005 ≤ part (ps Y X) a t) :
    ∀ t, 0 ≤ t → 0.005 ≤ part (ps Y X) (patch a f S) t := by
  induction S using Finset.induction_on with
  | empty => rw [patch_empty]; exact hl
  | @insert p S hp ih =>
    obtain ⟨hp',hs'⟩ := insert_subset_iff.mp hs
    intro t ht
    have h₁ := erase_pos h (patched ha hf S) hp' (ih hs') (t-Real.log p)
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu p hp')) h₁
    rw [← patch_step hp' hp] at hh
    exact (ih hs' t ht).trans (sub_nonpos.mp hh)

def decrease (f : ℕ → ℝ) (p : ℕ) := Eight.model p - min (Eight.model p) (f p)
theorem dec_nn (f : ℕ → ℝ) (p : ℕ) : 0 ≤ decrease f p := sub_nonneg.mpr (min_le_left _ _)

theorem down_up (h : Control Y X) (hf : Bdd Y X f) (hm : ∑ p ∈ ps Y X, decrease f p ≤ 0.99)
    (ht : 0 ≤ t) : 0.005 ≤ part (ps Y X) f t := by
  let a (p : ℕ) := min (Eight.model p) (f p)
  have ha : Bdd Y X a := by
    intro p hp
    unfold a
    rcases le_total (Eight.model p) (f p) with h'|h'
    · rw [min_eq_left h']; exact h.base p hp
    rw [min_eq_right h']; exact hf p hp
  have he (v) (hv : 0 ≤ v) : 0.005 ≤ part (ps Y X) a v := by
    have hl := (down h ha (Subset.refl _) (fun _ _ => min_le_left ..) hm v hv).1
    rw [patch_full] at hl
    unfold decrease at hm
    unfold a at hl
    linarith only [hm,hl]
  have hh := up h ha hf (Subset.refl _) (fun _ _ => min_le_right ..) he t ht
  rwa [patch_full] at hh

theorem bdd_two (hy : 1 < Y) (n X : ℕ) : Bdd Y X (cf 2 n) := by
  intro p hp
  rw [abs_cf _ _ ((mem_ps.mp hp).2.2.eq_two_or_odd.resolve_left
    (by have := (mem_ps.mp hp).1;omega))]
  exact (gauss_valid hy X n p hp).1

theorem dec_bound (hy : 1 < Y) (hp : p ∈ ps Y X) (n : ℕ) :
    decrease (cf 2 n) p ≤ rate p := by
  have hd := (mem_ps.mp hp).1
  have ho := (mem_ps.mp hp).2.2.eq_two_or_odd.resolve_left (by omega)
  have hn := e_nn (gauss_valid hy X n) hp
  have hb := (bdd_two hy n X p hp)
  unfold decrease
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_min_iff]
  refine ⟨sub_le_self _ (rate_nn p),?_⟩
  rw [cf_eq _ _ ho] at hb ⊢
  rw [Joint.excess,gauss_eq n ho] at hn
  have hc : (0:ℝ) ≤ (blocked n p).card/p := by positivity
  have hv : (0:ℝ) ≤ (p:ℝ)⁻¹ := by positivity
  unfold floorAt g DivSum.chi DivSum.valid Eight.model Eight.symb rate at *
  rw [show p%4=p%8%4 by omega] at hn
  rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h <;>
    norm_num [h,div_eq_mul_inv] at hn hb hc ⊢ <;>
    linarith

end
end Tight

end A262954
