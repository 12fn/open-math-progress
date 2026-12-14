import exponential

open OMA.S_oeis_a234429 Finset Real
namespace A234429

lemma prime_outside_blocks (t : ℕ) (S : Finset ℕ)
    (hc : 1040*S.card < (primeWindow t).card) :
    ∃ p ∈ primeWindow t, p^2/10^(t+5) ∉ S ∧ p^2%10^(t+5) ∉ S := by
  let W := primeWindow t
  let N := 10^(t+5)
  by_contra h
  push Not at h
  have hsub : W ⊆ W.filter (fun p => p^2/N∈S) ∪ W.filter (fun p => p^2%N∈S) := by
    intro p hp
    by_cases hh : p^2/N∈S
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h p hp hh⟩)
  have hcount : W.card ≤ 1040*S.card := calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ 1000*S.card+40*S.card := Nat.add_le_add (high_filter_size t S) (low_filter_size t S)
    _ = _ := by ring
  exact hc.not_ge hcount

lemma gaussian_good_blocks (t T : ℕ)
    (hT : 162*(t+5:ℝ)*log (208000*(t+5:ℝ)) < (T:ℝ)^2) :
    ∃ p∈primeWindow t, p^2/10^(t+5) ∉ badBlocks (t+5) T ∧
      p^2%10^(t+5) ∉ badBlocks (t+5) T := by
  let k := t+5
  have hk : 0<k := by dsimp [k]; omega
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  change 162*((t:ℝ)+5)*_ < _ at hT
  have ht : 162*(k:ℝ)*log (208000*(k:ℝ)) < (T:ℝ)^2 := by simpa [k] using hT
  have hsmall : exp (-(T:ℝ)^2/(162*k)) < 1/(208000*(k:ℝ)) := by
    rw [neg_div,exp_neg,one_div,inv_lt_inv₀ (by positivity) (by positivity),← Real.log_lt_iff_lt_exp (by positivity)]
    apply (lt_div_iff₀ (by positivity)).2
    linarith
  have htail := block_exp_tail k T hk
  have hpop : (10:ℝ)^k ≤ 100*k*((primeWindow t).card:ℝ) := by exact_mod_cast prime_window_size t
  apply prime_outside_blocks
  have haux : (1040:ℝ)*(badBlocks k T).card <
      ((primeWindow t).card:ℝ) := calc
    _ ≤ 1040*(2*10^k*exp (-(T:ℝ)^2/(162*k))) := by gcongr
    _ < 1040*(2*10^k*(1/(208000*(k:ℝ)))) := by gcongr
    _ = 10^k/(100*(k:ℝ)) := by field_simp; ring
    _ ≤ _ := by apply (div_le_iff₀ (by positivity)).2; linarith
  exact_mod_cast haux

theorem gaussian_nearby_prime_square (t T : ℕ)
    (hT : 162*(t+5:ℝ)*log (208000*(t+5:ℝ)) < (T:ℝ)^2) :
    ∃ p : ℕ, p.Prime ∧ |(digitSum (p^2):ℤ)-9*(t+5)| < T := by
  obtain ⟨p,hw,hh,hl⟩ := gaussian_good_blocks t T hT
  let k := t+5
  let N := 10^k
  have hN : 0<N := by dsimp [N]; positivity
  obtain ⟨hp,hpN,_,_⟩ := window_facts hw
  have hlow : p^2%N<N := Nat.mod_lt _ hN
  have hhigh : p^2/N<N := (Nat.div_lt_iff_lt_mul hN).2 (by
    change p^2 < 10^(t+5)*10^(t+5)
    simpa only [sq] using Nat.pow_lt_pow_left hpN (by decide : 2≠0))
  have small {v : ℕ} (hv : v ∉ badBlocks k T) (hvN : v<N) : |centered k v| < (T:ℤ) := by
    have he : (centered k v).natAbs<T := by
      by_contra! h
      exact hv (mem_filter.mpr ⟨mem_range.mpr hvN,h⟩)
    rw [← Int.natCast_natAbs]; exact_mod_cast he
  have hi := abs_lt.mp (small hh hhigh)
  have lo := abs_lt.mp (small hl hlow)
  have hj := decimal_join (p^2/N) (p^2%N) k hlow
  have hrep : p^2/N*10^k+p^2%N=p^2 := (Nat.div_add_mod' _ _)
  rw [hrep] at hj
  have hj' : (digitSum (p^2):ℤ)=digitSum (p^2/N)+digitSum (p^2%N) := by exact_mod_cast hj
  refine ⟨p,hp,abs_lt.mpr ?_⟩
  change -(T:ℤ) < (digitSum (p^2):ℤ)-9*k ∧ (digitSum (p^2):ℤ)-9*k<T
  unfold centered at hi lo
  dsimp only [N,k] at hj' ⊢
  omega

end A234429
