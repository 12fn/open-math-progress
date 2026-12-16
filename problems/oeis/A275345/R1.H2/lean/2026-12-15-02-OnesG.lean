import QuantG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma split_ones {s : Multiset ℕ} {n : ℕ} (h : 5*n ≤ s.count 1) :
    ∃ r, s = enlarged r n ∧ s.sum = r.sum + 5*n := by
  have hle : Multiset.replicate (5*n) 1 ≤ s := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_replicate]
    split_ifs with ha
    · subst a; exact h
    · omega
  obtain ⟨r,he⟩ := exists_add_of_le hle
  refine ⟨r,by rw [he,enlarged,add_comm],?_⟩
  rw [he, Multiset.sum_add, Multiset.sum_replicate]
  simp [add_comm]

lemma ones_weight (s : Multiset ℕ) : s.sum ≤ 2*loss s+s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons e s ih =>
    rw [show loss (e ::ₘ s) = e-1 + loss s by simp [loss],Multiset.sum_cons,
      Multiset.count_cons]
    split <;> omega

lemma cost_square (s : Multiset ℕ) : cost s ≤ (loss s)^2 := by
  induction s using Multiset.induction_on with
  | empty => simp [cost]
  | cons e s ih =>
    rw [show loss (e ::ₘ s) = e-1 + loss s by simp [loss],
      show cost (e ::ₘ s) = e.choose 2 + cost s by simp [cost]]
    have hl : e.choose 2 ≤ (e-1)^2 := by
      rcases e with _|e
      · decide
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have he : e ≤ e^2 := by nlinarith
      rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2)]
      nlinarith
    apply (Nat.add_le_add hl ih).trans
    generalize e-1 = x
    nlinarith [Nat.zero_le (x*loss s)]

lemma threshold_mono : Monotone threshold := by
  intro a b h
  unfold threshold
  gcongr

def oneCap (d : ℕ) : ℕ := 2*d^2+4+5*threshold (2*d^2+4)

lemma MatchAt.one_cap {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    s.sum < oneCap (loss s) := by
  let n := min (s.count 1) (t.count 1) / 5
  obtain ⟨r,hr,hr'⟩ := split_ones (s := s) (n := n) (by unfold n; omega)
  obtain ⟨v,hv,hv'⟩ := split_ones (s := t) (n := n) (by unfold n; omega)
  have hmn : MatchAt (enlarged r n) (enlarged v n) u := by rwa [← hr,← hv]
  have hle : r.sum ≤ 2*(loss s)^2 + 4 := by
    have hs := ones_weight s
    have ht := ones_weight t
    have hw := h.flip.loss_bound.trans_le (cost_square s)
    have ha : loss s ≤ (loss s)^2 := by nlinarith
    have hd := h.hd
    unfold n at *
    omega
  have hgt := hmn.repetitions.trans_le (threshold_mono hle)
  unfold oneCap
  omega

end
end Granvik
