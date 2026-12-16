import Euler
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def first (z : ℕ) := (range z).filter Inert

lemma first_spec {p z : ℕ} : p ∈ first z ↔ p < z ∧ Inert p := by
  simp [first]

lemma no_minus {d z : ℕ} (hd : 0 < d) (hz : d < z) (hc : d.Coprime (P (first z))) :
    0 ≤ chi d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d = 1
    · rw [he]; decide
    have hp := Nat.minFac_prime he
    have hdv := Nat.minFac_dvd d
    have h1 := (Nat.le_of_dvd hd hdv).trans_lt hz
    have hn : ¬Inert d.minFac := fun h =>
      hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hdv hc)
        (dvd_prod_of_mem _ (first_spec.mpr ⟨h1,h⟩))
    have hg : 0 ≤ chi d.minFac := by
      unfold chi
      have hh : ¬(d.minFac%8=5 ∨ d.minFac%8=7) := fun h => hn ⟨hp,h⟩
      split_ifs <;> omega
    generalize d.minFac = p at *
    obtain ⟨e,rfl⟩ := hdv
    have h2 := hp.two_le
    have he0 := Nat.pos_of_mul_pos_left hd
    have h3 : e < p*e := by nlinarith
    rw [chi_mul]
    exact mul_nonneg hg (ih e h3 he0 (h3.trans hz) (Nat.coprime_mul_iff_left.mp hc).2)

lemma initial {L : ℝ} (hL : 0 < L) {z : ℕ} (hz : 0 < z) :
    V L (first z) * (taper L z * log z) ≤ 2*(4/3*U L (first z)) := by
  have h : ∀ p ∈ first z, Inert p := fun _ hp => (first_spec.mp hp).2
  have hh := T_lower hL (z-1)
  rw [Nat.sub_add_cancel hz] at hh
  have he : T L (P (first z)) (z-1) = S L (P (first z)) (z-1) := by
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_den.mp hd
    rw [abs_of_nonneg (by exact_mod_cast no_minus h1 (by omega : d < z) h3 :
      (0:ℝ) ≤ chi d)]
  have hb := T_low hL h (z-1)
  rw [he] at hb
  linarith [mul_le_mul_of_nonneg_left hh (V_pos hL h).le,
    (S_both hL h (z-1)).1]

lemma ratio {L : ℝ} (hL : 0 < L) {z : ℕ} (hz : 1 < z)
    {s : Finset ℕ} (hs : ∀ p ∈ s, Inert p ∧ z ≤ p) :
    U L s / V L s ≤ (400/297) * (L+2) * exp (log z/L) / log z := by
  have ha : ∀ p ∈ first z, Inert p := fun _ hp => (first_spec.mp hp).2
  have hb : ∀ p ∈ s, Inert p := fun _ hp => (hs _ hp).1
  have hd : Disjoint (first z) s :=
    disjoint_left.mpr fun p hp h => (first_spec.mp hp).1.not_ge (hs p h).2
  have ht := whole hL (s := first z ∪ s) (by
    intro p hp
    exact (mem_union.mp hp).elim (ha _) (hb _))
  rw [show U L (first z ∪ s) = U L (first z)*U L s by unfold U;rw [prod_union hd],
    show V L (first z ∪ s) = V L (first z)*V L s by unfold V;rw [prod_union hd]] at ht
  have hh := initial hL (by omega : 0 < z)
  have hv := V_pos hL ha
  have hv' := V_pos hL hb
  have hl := Real.log_pos (show (1:ℝ)<z by exact_mod_cast hz)
  have hu := U_pos L s
  have h1 := mul_le_mul_of_nonneg_right hh hu.le
  have h2 : U L s / V L s ≤ 400/297*(L+2)/(taper L z * log z) := by
    rw [div_le_div_iff₀ hv' (by unfold taper;positivity)]
    apply le_of_mul_le_mul_left _ hv
    linarith
  apply h2.trans_eq
  rw [taper,neg_div,Real.exp_neg]
  field_simp

end
end A270706.Interval
