import Atransfer
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma children_regular {P : ℕ → ℕ → Prop} (hP : Summable (badWeight P)) {l : ℕ}
    (hl : l.Prime) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      R ≤ l * occ (child l R P) k := by
  apply (occ_lower (fun R => child l R P)).imp
  filter_upwards [child_mass hP hl] with R hm p _ _ h k hk he
  have hc : (R:ℝ)/l ≤ occ (child l R P) k := by linarith only [hm,h k hk he]
  rw [div_le_iff₀ (by exact_mod_cast hl.pos : (0:ℝ) < l), mul_comm] at hc
  exact_mod_cast hc

def Seed (a B j N p : ℕ) : Prop :=
  p > N ∧ p.Prime ∧ ∀ k < p^2, k - carmichael k = p → Band a B j p k

def Branch (a B j N l : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, p => Seed a B j N p
  | d+1, R, p => Seed a B j N p ∧
    (∃ k < p^2, k - carmichael k = p) ∧
    ∀ k < p^2, k - carmichael k = p →
      R ≤ l * occ (child l R (Branch a B j N l d)) k

lemma branch_of_finite {M : ℕ} (hb : ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p)
    {l : ℕ} (hl : l.Prime) (a B j N d : ℕ) :
    Regular (Branch a B j N l d) := by
  induction d with
  | zero => exact band_regular a B j N
  | succ d ih =>
    apply ((band_regular a B j (M+N)).and (children_regular ih.summable hl)).imp_all
    intro R p hp _ h
    obtain ⟨⟨hp',_,hw⟩,hc⟩ := h
    exact ⟨⟨by omega,hp,hw⟩,hb p (by omega) hp,hc⟩

lemma witness_if_finite
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ M, ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p := by
  obtain ⟨N,hN⟩ := (hf.image prime).bddAbove
  refine ⟨N+2,fun p hp hpr => ?_⟩
  by_contra! h
  have hu : p ≤ N := hN (index_of_clean hpr (by omega) h)
  omega

theorem main_of_branch {l : ℕ} (hl : l.Prime) (a B j N d : ℕ)
    (h : ¬ Summable (badWeight (Branch a B j N l d))) :
    {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a277312.a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨M,hM⟩ := witness_if_finite hf
  exact h (branch_of_finite hM hl a B j N d).summable

lemma witness_factor_lt {p k q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) (hq : q ∈ k.primeFactors) : q < p := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp (by omega) hk he
  have hw := two_lam_lt (by omega) ho hs hn
  have hq' := Nat.prime_of_mem_primeFactors hq
  obtain ⟨m,h⟩ := Nat.dvd_of_mem_primeFactors hq
  have hm : 2 ≤ m := by
    by_contra! hm
    rcases (show m = 0 ∨ m = 1 by omega) with hm|hm
    · simp [hm] at h; omega
    · rw [h,hm,mul_one] at hn
      contradiction
  have h2 := Nat.mul_le_mul_left q hm
  omega

lemma branch_step {l a B j N d R p k : ℕ} (hN : 2 ≤ N) (hr : 0 < R)
    (h : Branch a B j N l (d+1) R p) (hk : k < p^2) (he : k - carmichael k = p) :
    ∃ q ∈ k.primeFactors, q < p ∧ R / (40*l) < scale q ∧ q%l = 1 ∧
      Branch a B j N l d (scale q) q := by
  classical
  obtain ⟨⟨hp,hpr,_⟩,_,hw⟩ := h
  have ho : 0 < occ (child l R (Branch a B j N l d)) k :=
    Nat.pos_of_mul_pos_left (hr.trans_le (hw k hk he))
  obtain ⟨q,hq⟩ := card_pos.mp ho
  obtain ⟨hm,hc⟩ := mem_filter.mp hq
  exact ⟨q,hm,witness_factor_lt hpr (by omega) hk he hm,hc⟩

#print axioms main_of_branch
#print axioms branch_step
