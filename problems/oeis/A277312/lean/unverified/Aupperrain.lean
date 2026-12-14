import Asplitcount
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma half_block :
    ∀ᶠ R : ℕ in atTop, ∀ n, BigIndex n → R ≤ cutoff n → ∀ F, Limited n F →
      ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ scale p = R ∧ Rainbow (palette n) F p) →
        mass s ≤ 1/8 := by
  filter_upwards [half_count,high_top,log_size_top.eventually (eventually_ge_atTop 1)]
    with R hc hr hl n hn hcut F hf s hs
  have hlog : 0 < Real.log (sizeR R) := by linarith
  have hR := hr.hr
  have h1 (p : ℕ) (hp : p ∈ s) : 0 < p ∧ p ≤ sizeR R ∧
      4*8*Real.log (sizeR R)*((s.filter (· ≤ p)).card:ℝ) ≤ 2*p := by
    obtain ⟨hpr,he,_⟩ := hs p hp
    have h2 := scale_le p
    rw [he] at h2
    refine ⟨hpr.pos,by omega,?_⟩
    have hcnt := hc n hn hcut F hf (2*p) (scale_lt he (by omega)).le h2
    rw [Nat.cast_mul,Nat.cast_ofNat] at hcnt
    refine le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)) hcnt
    intro q hq
    obtain ⟨hm,hqp⟩ := mem_filter.mp hq
    obtain ⟨hprq,heq,hav⟩ := hs q hm
    exact splitCover_mem hf hr heq hprq (by omega) hav
  have hbound := rank_mass (by positivity) h1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*8*Real.log (sizeR R))
  linarith only [hbound,hl]

lemma small_rain :
    ∃ D : ℝ, ∀ n, BigIndex n → ∀ F, Limited n F → ∀ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ scale p ≤ cutoff n ∧ Rainbow (palette n) F p) →
      mass s ≤ D + (cutoff n:ℝ)/8 := by
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp half_block
  refine ⟨mass (Nat.primesLE (sizeR R₀)) + 1,?_⟩
  intro n hn F hf s hs
  let A := s.filter fun p => scale p < R₀
  let B := s.filter fun p => ¬ scale p < R₀
  have h1 : mass A ≤ mass (Nat.primesLE (sizeR R₀)) := by
    apply mass_mono
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    have := (scale_le p).trans (size_mono hp.le)
    exact Nat.mem_primesLE.mpr ⟨by omega,(hs p hm).1⟩
  have h2 : mass B ≤ (((cutoff n:ℝ)+1)/8) := by
    unfold mass
    rw [← sum_fiberwise_of_maps_to (g := scale) (s := B)
      (t := range (cutoff n+1)) (fun p h => mem_range.mpr
        (Nat.lt_succ_of_le (hs p (mem_filter.mp h).1).2.1))]
    have ht (R : ℕ) (h : R ∈ range (cutoff n+1)) :
        mass (B.filter (fun p => scale p = R)) ≤ 1/8 := by
      by_cases h0 : R₀ ≤ R
      · apply hR R h0 n hn (Nat.le_of_lt_succ (mem_range.mp h)) F hf
        intro p hp
        obtain ⟨hm,he⟩ := mem_filter.mp hp
        obtain ⟨hpr,_,hw⟩ := hs p (mem_filter.mp hm).1
        exact ⟨hpr,he,hw⟩
      · have he : B.filter (fun p => scale p = R) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hm,he⟩ := mem_filter.mp hp
          have := (mem_filter.mp hm).2
          omega
        rw [he,mass,sum_empty]
        norm_num
    refine (sum_le_sum ht).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    push_cast
    exact le_of_eq (by ring)
  have he : mass A + mass B = mass s := sum_filter_add_sum_filter_not ..
  linarith only [he,h1,h2]

#print axioms small_rain
