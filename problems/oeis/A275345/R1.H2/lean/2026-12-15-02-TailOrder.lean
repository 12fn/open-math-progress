import TailHigh
import OnesG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {s t : Multiset ℕ} {a b j : ℕ} {u : ℝ}

lemma loss_card (hs : ∀ e ∈ s, 1 ≤ e) : loss s + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [loss]
  | cons x xs ih =>
    have hx := hs x (Multiset.mem_cons_self _ _)
    have hh := ih (fun e he => hs e (Multiset.mem_cons_of_mem he))
    rw [show loss (x ::ₘ xs) = x-1 + loss xs by simp [loss],
      Multiset.card_cons,Multiset.sum_cons]
    omega

lemma MatchAt.equal_three (h : MatchAt (a ::ₘ s) (a ::ₘ t) u)
    (hs : s.sum = 3) (ht : t.sum = 3) : False := by
  have hl := loss_card (s := s) (fun i hi => h.hs i (Multiset.mem_cons_of_mem hi))
  have hr := loss_card (s := t) (fun i hi => h.ht i (Multiset.mem_cons_of_mem hi))
  have hh : MatchAt (s+{a}) (t+{a}) u := by rw [add_comm s,add_comm t]; exact h
  have h1 := shifted_loss hh
  have h2 := shifted_loss hh.flip
  have h3 := cost_square s
  have h4 := cost_square t
  have hn := h.no_pairs
  have hs1 := h.multi
  have ht1 := h.flip.multi
  rw [Multiset.card_cons,Multiset.card_cons] at hn
  rw [Multiset.card_cons] at hs1 ht1
  by_cases hst : s.card = 1 ∧ t.card = 1
  · exact hn (by omega) (by omega)
  have hx : loss s = 0 ∨ loss s = 1 ∨ loss t = 0 ∨ loss t = 1 := by omega
  rcases hx with hx | hx | hx | hx
  · rw [hx] at h3; norm_num at h3; omega
  · rw [hx] at h3; norm_num at h3; have : loss t = 0 := by omega
    rw [this] at h4; norm_num at h4; omega
  · rw [hx] at h4; norm_num at h4; omega
  · rw [hx] at h4; norm_num at h4; have : loss s = 0 := by omega
    rw [this] at h3; norm_num at h3; omega

lemma tail_two_lower (hs : ∀ e ∈ s, 1 ≤ e) (hc : 2 ≤ s.card) (hj : 1 ≤ j) :
    (1+((s.sum-1 : ℕ) : ℝ)/j)*(1+1/(j : ℝ)) ≤ growth s j := by
  obtain ⟨x,t,rfl,hx,ht⟩ := uncons_positive hs (by omega)
  rw [Multiset.card_cons] at hc
  have hy := sum_pos ht (by omega)
  rw [Multiset.sum_cons,growth_cons]
  exact (compact_two hx hy hj).trans
    (mul_le_mul_of_nonneg_left (growth_min _ _) (by positivity))

lemma MatchAt.three_range (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum = 3)
    (hb : ∀ i ∈ t, i ≤ b) : 4 ≤ t.sum ∧ t.sum ≤ 13 := by
  have he := h.hd
  rw [Multiset.sum_cons,Multiset.sum_cons] at he
  have hd := h.flip.deep (Multiset.mem_cons_self b t)
  rw [Multiset.sum_cons] at hd
  have hl := h.tail_weight hb
  have hh := growth_max s 1
  rw [hs] at hh
  norm_num at hh
  have hlt : t.sum < 14 := by exact_mod_cast (show (t.sum:ℝ) < 14 by linarith)
  by_contra! hn
  have het : t.sum = 3 := by omega
  obtain rfl : b=a := by omega
  exact h.equal_three hs het

end
end Granvik
