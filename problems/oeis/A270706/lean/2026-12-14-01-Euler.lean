import Removing
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Topology
open scoped Classical

lemma T_bound {L : ℝ} (hL : 0 < L) :
    ∃ c : ℝ, c ≤ 1+L/2 ∧ ∀ s : Finset ℕ, (∀ p ∈ s, Inert p) →
      Tendsto (T L (P s)) atTop (𝓝 (c * V L s)) := by
  have h : BddAbove (Set.range (T L 1)) :=
    ⟨1+L/2,by rintro _ ⟨D,rfl⟩; exact T_upper hL D⟩
  refine ⟨_,ciSup_le (f := T L 1) (T_upper hL),?_⟩
  intro s hs
  induction s using Finset.induction_on with
  | empty => simpa [P,V] using tendsto_atTop_ciSup (T_mono L 1) h
  | @insert p s hn ih =>
    have ha : ∀ q ∈ s, Inert q := fun q h => hs q (mem_insert_of_mem h)
    have hp := hs p (mem_insert_self ..)
    have hi := ih ha
    have he := hi.sub ((hi.comp (div_grows hp.1.pos)).const_mul (w L p))
    have h1 : T L (P (insert p s)) = fun D => T L (P s) D - w L p * T L (P s) (D/p) := by
      funext D
      rw [show P (insert p s) = p*P s by unfold P;rw [prod_insert hn],delete_T hp (skip ha hp hn)]
    rw [h1,show V L (insert p s) = (1-w L p)*V L s by unfold V;rw [prod_insert hn]]
    simp only [Function.comp_def] at he
    convert he using 2
    ring

lemma T_low {L : ℝ} (hL : 0 < L) {s : Finset ℕ} (h : ∀ p ∈ s, Inert p) (D : ℕ) :
    V L s * T L 1 D ≤ T L (P s) D := by
  induction s using Finset.induction_on with
  | empty => simp [V,P]
  | @insert p s hn ih =>
    have ha : ∀ q ∈ s, Inert q := fun q hq => h q (mem_insert_of_mem hq)
    have hp := h p (mem_insert_self ..)
    have h1 : 0 < 1-w L p := by simpa [V] using V_pos hL (s := {p}) (by simpa using hp)
    rw [show P (insert p s) = p*P s by unfold P;rw [prod_insert hn],delete_T hp (skip ha hp hn),
      show V L (insert p s) = (1-w L p)*V L s by unfold V;rw [prod_insert hn],mul_assoc]
    apply (mul_le_mul_of_nonneg_left (ih ha) h1.le).trans
    linarith [mul_le_mul_of_nonneg_left (T_mono L (P s) (Nat.div_le_self D p)) (w_nn L p)]

lemma S_both {L : ℝ} (hL : 0 < L) {s : Finset ℕ} (h : ∀ p ∈ s, Inert p) (D : ℕ) :
    S L (P s) D ≤ 4/3*U L s ∧ (P s ≤ D → 99/100*U L s ≤ S L (P s) D) := by
  induction s using Finset.induction_on generalizing D with
  | empty =>
    simp only [P,U,prod_empty,mul_one]
    by_cases hd : 0 < D
    · exact ⟨(S_bounds hL hd).2,fun _ => (S_bounds hL hd).1⟩
    norm_num [S,denoms,show D = 0 by omega]
  | @insert p s hn ih =>
    have ha : ∀ q ∈ s, Inert q := fun q hq => h q (mem_insert_of_mem hq)
    have hp := h p (mem_insert_self ..)
    rw [show P (insert p s) = p*P s by unfold P;rw [prod_insert hn],delete_S hp (skip ha hp hn),
      show U L (insert p s) = (1+w L p)*U L s by unfold U;rw [prod_insert hn]]
    constructor
    · linarith [(ih ha D).1,mul_le_mul_of_nonneg_left (ih ha (D/p)).1 (w_nn L p)]
    intro he
    have h1 : P s ≤ D/p := (Nat.le_div_iff_mul_le hp.1.pos).mpr (by rwa [mul_comm])
    linarith [(ih ha D).2 (h1.trans (Nat.div_le_self ..)),
      mul_le_mul_of_nonneg_left ((ih ha (D/p)).2 h1) (w_nn L p)]

lemma whole {L : ℝ} (hL : 0 < L) {s : Finset ℕ} (h : ∀ p ∈ s, Inert p) :
    99/100*U L s ≤ (1+L/2)*V L s := by
  obtain ⟨c,hc,ht⟩ := T_bound hL
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (V_pos hL h).le)
  apply ge_of_tendsto (ht s h)
  filter_upwards [eventually_ge_atTop (P s)] with D hD
  exact ((S_both hL h D).2 hD).trans
    (sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (le_abs_self _) (w_nn L d))

end
end A270706.Interval
