import Blogsum
namespace OMA.A277312
open Finset Filter ArithmeticFunction

lemma pair_lb {k l : ℕ} [NeZero k] [NeZero l] (hc : l.Coprime k)
    {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1) (ψ : DirichletCharacter ℂ k)
    {t : ℝ} (ht : 1 < t) {Q : ℝ} (hl : (l:ℝ) ≤ Q) (hk : (k:ℝ) ≤ Q) :
    1 ≤ (1 + 1/(t-1)) * ‖value χ t‖ * ‖value ψ t‖ * Q^2 := by
  have hq : 0 < Q := lt_of_lt_of_le (by exact_mod_cast NeZero.pos l : (0:ℝ) < l) hl
  have h1 : 0 < 1+1/(t-1) := by
    have : 0 < t-1 := by linarith
    positivity
  have hχ' := value_pos χ ht
  have hψ' := value_pos ψ ht
  have htr := Real.log_le_log (value_pos _ ht) (value_trivial (1 : DirichletCharacter ℂ 1) ht)
  have hu (φ : DirichletCharacter ℂ k) :
      Real.log ‖value (cross χ φ) t‖ ≤ Real.log (Q^2) := by
    apply Real.log_le_log (value_pos _ ht)
    refine (value_bound (cross_ne hc hχ φ) ht).trans ?_
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hl hk (by positivity) hq.le
  conv_lhs => rw [← Real.exp_zero]
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul h1.ne' hχ'.ne']
  linarith only [htr,hu ψ,hu (ψ⁻¹),log_positive_pair χ ψ ht]

noncomputable def testPoint (Q : ℝ) := 1 + 1/Q^16

def Sound (Q : ℝ) (l : ℕ) :=
  ∀ χ : DirichletCharacter ℂ l, χ ≠ 1 → ∀ s : ℝ, 1 < s → s ≤ testPoint Q →
    1/Q^12 ≤ ‖value χ s‖

lemma test_gt {Q : ℝ} (hq : 2 ≤ Q) : 1 < testPoint Q := by
  have : 0 < Q := by linarith
  unfold testPoint
  exact lt_add_of_pos_right _ (by positivity)

lemma small_value {Q : ℝ} (hq : 2 ≤ Q) {l : ℕ} [NeZero l]
    (hl : (l:ℝ) ≤ Q) (h : ¬ Sound Q l) :
    ∃ χ : DirichletCharacter ℂ l, χ ≠ 1 ∧ ‖value χ (testPoint Q)‖ ≤ 2/Q^12 := by
  unfold Sound at h
  push Not at h
  obtain ⟨χ,hχ,s,hs,ht,hm⟩ := h
  refine ⟨χ,hχ,?_⟩
  have hq0 : 0 < Q := by linarith
  have h1 : testPoint Q - s ≤ 1/Q^16 := by unfold testPoint; linarith
  have h2 : 2*l*(testPoint Q - s) ≤ 1/Q^12 := by
    calc
      _ ≤ 2*Q*(1/Q^16) := by gcongr
      _ ≤ _ := by
        field_simp
        nlinarith [pow_le_pow_right₀ (show 1 ≤ Q by linarith) (show 1 ≤ 3 by decide)]
  rw [show 2/Q^12 = 1/Q^12 + 1/Q^12 by ring]
  linarith only [h2,hm,value_diff hχ hs ht,norm_sub_norm_le (value χ (testPoint Q)) (value χ s),
    norm_sub_rev (value χ (testPoint Q)) (value χ s)]

lemma one_sound {Q : ℝ} (hq : 2 ≤ Q) {l k : ℕ} [NeZero l] [NeZero k]
    (hl : (l:ℝ) ≤ Q) (hk : (k:ℝ) ≤ Q) (hc : l.Coprime k) :
    Sound Q l ∨ Sound Q k := by
  by_contra! h
  obtain ⟨χ,hχ,hx⟩ := small_value hq hl h.1
  obtain ⟨ψ,_,hy⟩ := small_value hq hk h.2
  have hq0 : 0 < Q := by linarith
  have h16 : 1 ≤ Q^16 := one_le_pow₀ (by linarith)
  have h1 : 1+1/(testPoint Q-1) ≤ 2*Q^16 := by
    rw [testPoint,add_sub_cancel_left,one_div,one_div,inv_inv]
    linarith
  have h2 := pair_lb hc hχ ψ (test_gt hq) hl hk
  have ht : 0 < testPoint Q - 1 := by linarith [test_gt hq]
  refine h2.not_gt (lt_of_le_of_lt ?_ (show (2*Q^16)*(2/Q^12)*(2/Q^12)*Q^2 < 1 from ?_))
  · gcongr
  field_simp
  nlinarith [pow_le_pow_left₀ (by norm_num) hq 6]

#print axioms one_sound
