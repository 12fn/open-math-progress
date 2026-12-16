import Cabel
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sector_big {n p : ℕ} (hp : p ∈ sector n (n^2)) :
    Nat.Prime p ∧ (n^2)^10 < p ∧ 1 ≤ scale p := by
  obtain ⟨hpr,hs⟩ := toBlock_mem.mp (Finset.mem_sdiff.mp hp).1
  have hn : n < scale p := lt_of_not_ge fun h =>
    (Finset.mem_sdiff.mp hp).2 (toBlock_mem.mpr ⟨hpr,h⟩)
  have hl : n ≤ levelR n := by
    have h0 := Nat.lt_two_pow_self (n := 4*(n+1))
    have h1 := Nat.lt_two_pow_self (n := 2^(4*(n+1)))
    unfold levelR; omega
  have hx : 2*(n^2)^10 ≤ sizeR n := by
    rw [← pow_mul]
    refine (Nat.mul_le_mul (level_ge n) (Nat.pow_le_pow_left hl _)).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by have := level_ge n; omega) (by unfold exponentR; omega)
  have hy : sizeR n < 2*p := lt_of_not_ge (Nat.find_min (find_scale p) hn)
  exact ⟨hpr,by omega,by omega⟩

lemma setup_eventually (h : ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, TailSet R S →
    mass S ≤ Real.log R - Real.log 10000) :
    ∀ᶠ n : ℕ in atTop, Setup n (n^2) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ready_top.and h)
  have hp := tolerance_pos debit_pos
  have hlog := overlapCap_pos
  filter_upwards [eventually_ge_atTop 1000,eventually_ge_atTop A,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (stepCost / overlapCap)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (1 / tolerance debit))] with n hn ha hm hd
  have h2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  refine ⟨hn,h2,fun R hr => (hA R (ha.trans hr)).1,?_,?_,?_⟩
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hlog,mul_comm] at hm
    exact hm
  · rw [div_le_iff₀ hp,mul_comm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h2) hp.le)
  · intro R hr _ S hs
    refine (mul_le_mul_of_nonneg_left (subsetSum_bound ((hA R (ha.trans hr)).2 S hs))
      (by norm_num : (0:ℝ) ≤ 10000)).trans ?_
    have hp' : 0 < R := by omega
    rw [Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (by norm_num)]
    exact le_of_eq (by ring)

lemma contradict_setup {n : ℕ} (hu : Setup n (n^2)) (hl : 20 ≤ Real.log n)
    (hm : ∀ r ≥ n, (r:ℝ) ≤ mass (toBlock r) ∧ mass (toBlock r) ≤ 6*r)
    (hv : ∀ p ∈ sector n (n^2), ∃ k < p^2, k - carmichael k = p)
    (hb : ∀ S, TailSet (n^2) S → mass S ≤ Real.log (n^2:ℕ)) : False := by
  have hw : ∀ p, ∃ k, p ∈ sector n (n^2) → k < p^2 ∧ k - carmichael k = p := by
    intro p
    by_cases h : p ∈ sector n (n^2)
    · obtain ⟨k,hk,he⟩ := hv p h
      exact ⟨k,fun _ => ⟨hk,he⟩⟩
    · exact ⟨0,fun hp => (h hp).elim⟩
  choose w hw using hw
  have hs := supply_all (V:=sector n (n^2)) hu (w:=w) (by
    intro p hp
    obtain ⟨hpr,hg,hsc⟩ := sector_big hp
    exact ⟨hpr,hg,hsc,hw p hp⟩) hb
  have hh := sector_lower (by have := hu.large; omega) hu.bound hm
  have hn := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mass_nonneg (toBlock (n^2))))
    (Nat.cast_nonneg (α:=ℝ) (n^2))
  rw [Nat.cast_pow,Real.log_pow] at hs hh
  push_cast at hs hh hn
  linarith only [hs,hh,hn,hl]

theorem tail_lower (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ᶠ T : ℕ in atTop, ∃ S : Finset ℕ, TailSet T S ∧
      Real.log T - Real.log 10000 < mass S := by
  by_contra h
  rw [not_frequently] at h
  push Not at h
  obtain ⟨M,hM⟩ := witness_if_finite hf
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  obtain ⟨C,hC⟩ := eventually_atTop.mp toBlock_mass
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hu,hl,hn⟩ := ((setup_eventually h).and
    ((ht.eventually (eventually_ge_atTop 20)).and (eventually_ge_atTop (M+B+C)))).exists
  have hnt := hu.bound
  apply contradict_setup hu hl (fun r hr => hC r (by omega))
  · intro p hp
    obtain ⟨hpr,hg,_⟩ := sector_big hp
    have := Nat.le_self_pow (by decide : 10 ≠ 0) (n^2)
    exact hM p (by omega) hpr
  · intro S hs
    exact (hB (n^2) (by omega) S hs).trans (sub_le_self _ (Real.log_nonneg (by norm_num)))

#print axioms tail_lower
