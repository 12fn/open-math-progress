import Centered
namespace A270706
namespace Moment
open Finset Real
noncomputable section

lemma prob_raw {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (n k : ℕ) :
    prob n p k ≤ 16/((p:ℝ)^k)^(1/10:ℝ) := by
  let q := p^k
  have hp0 := hp.pos
  have hq : 0 < q := by unfold q; positivity
  have hc : (4*1).Coprime q := by
    have hh : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr ho
    simpa [q] using ((hh.symm.pow_left 2).pow_right k)
  obtain ⟨L,hL,hl,he⟩ := tenth hq
  have hh := fibre_bound (X := q) (A := 1) hc hL hl (8*n+1)
  have hs : rootsAt n q ⊆ (range q).filter
      (fun x => G (1+1*x) ≡ 8*n+1 [MOD q]) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨h1,?_⟩
    rw [Nat.modEq_iff_dvd]
    simpa [shift,G,add_comm 1] using h2
  have hle : L ≤ q := (Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) L).trans hl
  have hbound : ((rootsAt n q).card:ℝ)*L ≤ 8*q := by
    have hi := Nat.mul_le_mul_right L ((card_le_card hs).trans hh)
    exact_mod_cast (show (rootsAt n q).card*L ≤ 8*q by nlinarith [Nat.div_mul_le_self q L])
  rw [fall,show (11/10:ℝ) = 1 + 1/10 by norm_num,Real.rpow_add (by positivity),
    Real.rpow_one] at he
  have hr : (q:ℝ)^(1/10:ℝ) ≤ 2*L := by field_simp at he; linarith
  unfold prob
  rw [←Nat.cast_pow]
  change ((rootsAt n q).card:ℝ)/q ≤ 16/(q:ℝ)^(1/10:ℝ)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (rootsAt n q).card)]

lemma prob_simple {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    prob n p (k+1) ≤ 16/(p:ℝ) := by
  apply (prob_mono hp.pos n (show 1 ≤ k+1 by omega)).trans
  simp only [prob,pow_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb : (rootsAt n p).card ≤ 16 := by
    by_cases hl : 5 ≤ p
    · exact (roots_bound hp hl).trans (by decide)
    exact (card_filter_le ..).trans (by rw [card_range];omega)
  exact_mod_cast hb

lemma interpolate {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (h1 : a ≤ 16/p) (h2 : a ≤ 16/q^(1/10:ℝ)) :
    a * p^(3/5:ℝ) * q^(1/25:ℝ) ≤ 16 := by
  have h := mul_le_mul
    (Real.rpow_le_rpow (mul_nonneg ha hp.le) ((le_div_iff₀ hp).mp h1) (by norm_num : (0:ℝ) ≤ 3/5))
    (Real.rpow_le_rpow (mul_nonneg ha (by positivity))
      ((le_div_iff₀ (by positivity)).mp h2) (by norm_num : (0:ℝ) ≤ 2/5))
    (by positivity) (by positivity)
  have h3 (b : ℝ) (hb : 0 ≤ b) : b^(3/5:ℝ)*b^(2/5:ℝ) = b := by
    rw [←Real.rpow_add' hb (by norm_num),show (3/5:ℝ)+2/5=1 by norm_num,Real.rpow_one]
  rw [Real.mul_rpow ha hp.le,Real.mul_rpow ha (by positivity),
      ←Real.rpow_mul hq.le,show (1/10:ℝ)*(2/5)=1/25 by norm_num,h3 _ (by norm_num)] at h
  apply le_trans _ h
  apply le_of_eq
  conv_lhs => lhs; lhs; rw [←h3 a ha]
  ring

lemma prob_inter {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (n k : ℕ) :
    prob n p (k+1) * (p:ℝ)^(3/5:ℝ) * ((p:ℝ)^(k+1))^(1/25:ℝ) ≤ 16 := by
  have h0 := hp.pos
  exact interpolate (by positivity) (by positivity) (prob_nonneg ..) (prob_simple hp n k)
    (prob_raw hp ho n (k+1))

end
end Moment
end A270706
