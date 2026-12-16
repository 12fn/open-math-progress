import Bmean
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma rank_estimate {R : ℕ} (hr : Ready R) {s : Finset ℕ} {D : ℝ} (hd : 0 < D)
    (hs : ∀ p ∈ s, 0 < p ∧ scale p = R)
    (h : ∀ Y, sizeR (R-1) ≤ Y → Y ≤ sizeR R →
      Real.log (sizeR R) * ((s.filter (fun p => 2*p ≤ Y)).card:ℝ) ≤ D * Y) :
    mass s ≤ 4 * D := by
  have hl := hr.large
  have hl' : 0 < Real.log (sizeR R) := by linarith
  have h1 (p : ℕ) (hp : p ∈ s) : 0 < p ∧ p ≤ sizeR R ∧
      Real.log (sizeR R)/D * ((s.filter (· ≤ p)).card:ℝ) ≤ 2*p := by
    obtain ⟨hpos,he⟩ := hs p hp
    have h2 := scale_le p
    rw [he] at h2
    refine ⟨hpos,by omega,?_⟩
    have hh := h (2*p) (scale_lt he (by have := hr.hr; omega)).le h2
    have heq : s.filter (fun q => 2*q ≤ 2*p) = s.filter (· ≤ p) := by
      ext q; simp
    rw [heq,Nat.cast_mul,Nat.cast_ofNat,mul_comm D] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    exact hh
  have h2 := rank_mass (by positivity) h1
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at h2
  apply le_of_mul_le_mul_left _ hl'
  nlinarith only [h2,mul_le_mul_of_nonneg_right hl hd.le]

lemma avoiding_mass {R : ℕ} (hr : Ready R) {S : Finset ℕ}
    (hS : S ⊆ Nat.primesLE (sizeR R)) (hd : Disjoint S (smallMods R)) {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p ∧ scale p = R ∧ Avoids S p) :
    mass s ≤ 4 * (countCost * Real.exp (-mass S) + 1/(R:ℝ)^2) := by
  apply rank_estimate hr (by have := countCost_pos; positivity)
    (fun p hp => ⟨(hs p hp).1.pos,(hs p hp).2.1⟩)
  intro Y hY hy
  have hsub : s.filter (fun p => 2*p ≤ Y) ⊆ (avoidK S R Y).image gapPrime := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    obtain ⟨hpr,heq,k,hk,he,hdis⟩ := hs p hm
    exact mem_image.mpr ⟨k,avoidK_mem hr.toHigh heq hpr hp hy hk he hdis,he⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le))
    (log_nat_nonneg _)).trans (avoidK_count hr hY hy hS hd)

noncomputable def offsetCost := Real.log (8 * countCost + 1)

lemma offset_nonneg : 0 ≤ offsetCost :=
  Real.log_nonneg (by linarith [countCost_pos])

lemma avoiding_step {T : ℕ} (ht : Ready T) (ht8 : 8 ≤ T) {S : Finset ℕ}
    (hi : Independent S) (h : ∀ p ∈ S, scale p ≤ T ∧ T.sqrt < p ∧
      ∃ k < p^2, k - carmichael k = p) (hbig : Real.log T + offsetCost < mass S) :
    mass (S.filter (fun p => scale p = T)) ≤ 1/(T:ℝ) := by
  have hdis : Disjoint S (smallMods T) :=
    disjoint_left.mpr fun p hp hq => (h p hp).2.1.not_ge (small_mem.mp hq).2.1
  have hsub := hi.bounded (R:=T) (fun p hp => (h p hp).1)
  refine (avoiding_mass ht hsub hdis (fun p hp => ?_)).trans ?_
  · obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨(hi p hm).1,he,(hi p hm).2 (h p hm).2.2⟩
  have hc := countCost_pos
  have hT : (8:ℝ) ≤ T := by exact_mod_cast ht8
  have he := Real.exp_lt_exp.mpr hbig
  rw [offsetCost,Real.exp_add,Real.exp_log (by positivity),Real.exp_log (by positivity)] at he
  have h1 : countCost * Real.exp (-mass S) ≤ 1/(8*(T:ℝ)) := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h2 : 1/(T:ℝ)^2 ≤ 1/(8*(T:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 4)).trans
    (le_of_eq (by ring))

#print axioms avoiding_step
