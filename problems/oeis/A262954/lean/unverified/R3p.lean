import R3o
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

def reds (b : ℕ) := {p ∈ b.primeFactors | p%4 = 3}

theorem reds_even (hb : Squarefree b) (hr : b%8 = 1) : (reds b).card%2=0 := by
  have h : (b : ZMod 4) = (-1)^(reds b).card := by
    calc
      _ = ∏ p ∈ b.primeFactors, (p : ZMod 4) := by
        rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hb]
      _ = ∏ _ ∈ reds b, (-1:ZMod 4) := by
        rw [reds,prod_filter]
        refine prod_congr rfl fun p hp => ?_
        have ho : p%2 = 1 := odd_dvd (by omega : b%2=1) (Nat.mem_primeFactors.mp hp).2.1
        rw [← ZMod.natCast_mod p 4]
        split
        next h => rw [h]; decide
        next h => rw [show p%4=1 by omega]; decide
      _ = _ := prod_const ..
  rw [← ZMod.natCast_mod b 4,show b%4=1 by omega] at h
  rcases Nat.even_or_odd (reds b).card with he|he
  · exact Nat.even_iff.mp he
  · rw [he.neg_one_pow] at h
    exact False.elim ((by decide : ((1:ℕ) : ZMod 4) ≠ -1) h)

theorem reds_log (hb : 0 < b) : height (reds b) ≤ Real.log b := by
  have hp (p : ℕ) (hp : p ∈ reds b) : 0 < p :=
    (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos
  have he : (∏ p ∈ reds b, p) ≤ b :=
    Nat.le_of_dvd hb (dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p)
      (show reds b ⊆ b.primeFactors from filter_subset ..)) (Nat.prod_primeFactors_dvd b))
  have ht := Real.log_le_log
    (by exact_mod_cast prod_pos hp : (0:ℝ) < ↑(∏ p ∈ reds b, p)) (by exact_mod_cast he : _ ≤ (b:ℝ))
  rwa [Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne')] at ht


theorem red_hit (hn : (2*H)^4 ≤ n) (hi : i ∈ live n N H) (hb : b ∣ residual n i)
    (hp : p ∈ reds b) :
    N < p ∧ I n p (point n i) = 1 := by
  obtain ⟨ha,hr⟩ := mem_filter.mp hp
  obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp ha
  have he : point n i % p ∈ blocked n p :=
    (residue_divides ht (phase_spec hn (live_spec.mp hi).1).1).mpr (hd.trans hb)
  have hh := (pad_spec n (mem_primes.mpr ⟨ht,hr,le_rfl⟩)).1 he
  refine ⟨lt_of_not_ge fun h => (live_spec.mp hi).2 p (mem_primes.mpr ⟨ht,hr,h⟩) hh,?_⟩
  exact if_pos hh

theorem reds_debt (hN : 0 < N) (hn : (2*H)^4 ≤ n) (hi : i ∈ live n N H)
    (hb : b ∣ residual n i) :
    (reds b).card * (8*Real.log N) - height (reds b) ≤ debt n N i := by
  let v := fun p => if p ∈ band N then fee N p * I n p (point n i) else 0
  have h (p : ℕ) (hp : p ∈ reds b) : fee N p ≤ v p := by
    obtain ⟨ha,hm⟩ := mem_filter.mp hp
    have ht := (Nat.mem_primeFactors.mp ha).1
    obtain ⟨hl,he⟩ := red_hit hn hi hb hp
    unfold v
    split
    next => rw [he,mul_one]
    next hu =>
      have h₁ : N^8 < p := by
        apply lt_of_not_ge
        exact fun hx => hu (mem_sdiff.mpr ⟨mem_primes.mpr ⟨ht,hm,hx⟩,fun hg =>
          hl.not_ge (mem_primes.mp hg).2.2⟩)
      have h₂ := Real.log_le_log (by exact_mod_cast pow_pos hN 8 : (0:ℝ) < ↑(N^8:ℕ))
        (by exact_mod_cast h₁.le : ((N^8:ℕ):ℝ) ≤ ↑p)
      rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h₂
      exact sub_nonpos.mpr h₂
  have hh := sum_le_sum h
  unfold fee at hh
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  apply hh.trans
  unfold v
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
    fun _ hp _ => mul_nonneg (fee_bounds hN hp).1 (I_nn ..)


theorem reds_small (hN : 0 < N) (hz : 0 < Real.log N)
    (hn : (2*H)^4 ≤ n) (ht : Real.log (8*(n:ℝ)+1) ≤ 32.5 * Real.log N)
    (hi : i ∈ good n N H) (hb : b ∣ residual n i) :
    (reds b).card < 6 := by
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  have hr : 0 < residual n i := by unfold Sift.residual; omega
  have hh := Nat.pos_of_dvd_of_pos hb hr
  have hl : (b:ℝ) ≤ 8*(n:ℝ)+1 := by
    have hm := Nat.le_of_dvd hr hb
    unfold Sift.residual at hm
    exact_mod_cast (by omega : b ≤ 8*n+1)
  have he := (reds_log hh).trans (Real.log_le_log (by exact_mod_cast hh) hl)
  by_contra! ha
  have hv := mul_le_mul_of_nonneg_right
    (by exact_mod_cast ha : (6:ℝ) ≤ (reds b).card) hz.le
  linarith only [hv,he,ht,hg,reds_debt hN hn hi hb]

theorem reds_nonempty (hn : (2*H)^4 ≤ n) (hi : i < H)
    (he : k^2*b = residual n i) (hb : Squarefree b)
    (hf : ¬ ∃ y, P n (point n i) y) : (reds b).Nonempty := by
  obtain ⟨hx,h₀⟩ := phase_spec hn hi
  have ht := (squarefree_residue he).2
  have hh : ¬ Allowed b 5 := by
    intro h
    exact hf (classify.mpr ⟨hx,⟨k,b,he,hb,(no_seven_factor ht).mpr (.inr h)⟩,
      fun t hu => (h₀ t hu).elim⟩)
  obtain ⟨p,⟨hp,h₁,h₂⟩,hd,_⟩ := (small_reject ht (.inr rfl)).mp hh
  have ho := odd_dvd (by omega : b%2=1) hd
  exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hb.ne_zero⟩,by omega⟩⟩

theorem reds_cases (hN : 0 < N) (hz : 0 < Real.log N)
    (hn : (2*H)^4 ≤ n) (ht : Real.log (8*(n:ℝ)+1) ≤ 32.5 * Real.log N)
    (hi : i ∈ good n N H) (he : k^2*b = residual n i) (hb : Squarefree b)
    (hf : ¬ ∃ y, P n (point n i) y) :
    ((reds b).card = 2 ∨ (reds b).card = 4) ∧ ∀ p ∈ reds b, N < p := by
  have hd : b ∣ residual n i := by rw [← he]; exact dvd_mul_left ..
  have hl := (mem_filter.mp hi).1
  have hp := card_pos.mpr (reds_nonempty hn (live_spec.mp hl).1 he hb hf)
  have hu := reds_small hN hz hn ht hi hd
  have ha := reds_even hb (squarefree_residue he).2
  exact ⟨by omega,fun _ h => (red_hit hn hl hd h).1⟩

end
end SplitSieve

end A262954
