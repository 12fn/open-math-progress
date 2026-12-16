import Atotal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma multi_count {e : ℕ → ℕ → Finset ℕ} (hexc : Light e) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Costly S R → ∀ Y,
      sizeR (R-1) ≤ Y → Y ≤ sizeR R →
      4*(R:ℝ)*Real.log (sizeR R)*(((rejects R Y ∪ e R Y) ∪ multiCover S R Y).card:ℝ) ≤ Y := by
  filter_upwards [high_top,(rejects_light.union hexc) 16 (by norm_num),
    level_error (C := 16) (by norm_num),log_size_top.eventually (eventually_ge_atTop 1)]
    with R hr hrej he hl S hs Y hY hy
  have hR := hr.hr
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hlog : 0 ≤ Real.log (sizeR R) := by linarith
  have hv : (1:ℝ) < levelR R := by exact_mod_cast level_ge R
  have hm := multi_piece hr hl hs hY hy
  have herr : (R:ℝ)*(4*(R:ℝ)*Real.log (sizeR R)*((Y:ℝ)/(levelR R:ℝ)^10)) ≤ Y/4 := by
    have hrv : (R:ℝ) ≤ levelR R := by
      have h0 := Nat.lt_two_pow_self (n := 4*(R+1))
      have h1 := Nat.lt_two_pow_self (n := 2^(4*(R+1)))
      exact_mod_cast (show R ≤ levelR R by unfold levelR; omega)
    have hh : (R:ℝ)^2*(16*Real.log (sizeR R)) ≤ (levelR R:ℝ)^10 := by
      refine le_trans ?_ (pow_le_pow_right₀ hv.le (by decide : 4 ≤ 10))
      rw [show 4 = 2+2 from rfl, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hrv _) he (by positivity) (by positivity)
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) Y)]
  have hs' : 16*(R:ℝ)*Real.log (sizeR R)*(((rejects R Y ∪ e R Y)).card:ℝ) ≤ Y := by
    refine le_trans ?_ (hrej Y hY hy)
    have hh : (R:ℝ) ≤ (R:ℝ)^2 := by nlinarith
    gcongr
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le ((rejects R Y ∪ e R Y)) (multiCover S R Y))
  rw [Nat.cast_add] at hu
  have h0 : 0 ≤ 4*(R:ℝ)*Real.log (sizeR R) := by positivity
  linarith only [hm,herr,hs',mul_le_mul_of_nonneg_left hu h0]

lemma multi_block_prefix {M : ℕ} (A : Finset ℕ)
    (hb : ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Independent S → Costly (S ∪ A) R →
      mass (S.filter (fun p => scale p = R)) ≤ 1/(R:ℝ) := by
  obtain ⟨e,he,he'⟩ := band_regular 0 (A.sup id) 0 2
  filter_upwards [multi_count he,he',high_top,level_tendsto.eventually (eventually_ge_atTop M),
    log_size_top.eventually (eventually_ge_atTop 1)] with R hc hg hr hM hl S hi hh
  have hlog : 0 < Real.log (sizeR R) := by linarith
  have hR := hr.hr
  let s := S.filter fun p => scale p = R
  have h1 (p : ℕ) (hp : p ∈ s) : 0 < p ∧ p ≤ sizeR R ∧
      4*(R:ℝ)*Real.log (sizeR R)*((s.filter (· ≤ p)).card:ℝ) ≤ 2*p := by
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    have hpr := (hi p hm).1
    have h2 := scale_le p
    rw [he] at h2
    refine ⟨hpr.pos,by omega,?_⟩
    have hcnt := hc (S ∪ A) hh (2*p) (scale_lt he (by omega)).le h2
    rw [Nat.cast_mul,Nat.cast_ofNat] at hcnt
    refine le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)) hcnt
    intro q hq
    obtain ⟨hmem,hqp⟩ := mem_filter.mp hq
    obtain ⟨hmq,heq⟩ := mem_filter.mp hmem
    obtain ⟨hprq,hav⟩ := hi q hmq
    have hvq := scale_prime heq (by omega)
    by_cases hexc : q ∈ e R (2*p)
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr hexc)))
    obtain ⟨k,hk,he,hdis⟩ := hav (hb q (by omega) hprq)
    have hgood := (hg q hprq heq _ (by omega) h2 hexc).2.2 k hk he
    have hw : Avoids (S ∪ A) q := by
      refine ⟨k,hk,he,disjoint_left.mpr ?_⟩
      intro r hrk hrA
      rcases mem_union.mp hrA with h | h
      · exact disjoint_left.mp hdis hrk h
      · exact (hgood.2.2.2.2.2 r (le_sup (f := id) h)
          (Nat.prime_of_mem_primeFactors hrk)).2 (Nat.dvd_of_mem_primeFactors hrk)
    rcases mem_union.mp (multi_mem hr heq hprq (by omega) h2 hw) with h | h
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl h)))
    · exact mem_union.mpr (.inr h)
  have hbound := rank_mass (by positivity) h1
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*Real.log (sizeR R))
  unfold s at hbound
  linarith only [hbound,hl]

lemma multi_block {M : ℕ}
    (hb : ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Independent S → Costly S R →
      mass (S.filter (fun p => scale p = R)) ≤ 1/(R:ℝ) := by
  simpa only [union_empty] using multi_block_prefix ∅ hb

lemma front_step {T : ℕ} (h : 2 ≤ T) : front T + 1/((T+1:ℕ):ℝ) ≤ front (T+1) := by
  have hpos : (1:ℝ) < T := by exact_mod_cast h
  have hl := Real.log_pos hpos
  have h1 := Real.log_le_log hl (log_nat_step T)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (T:ℝ)/((T+1:ℕ):ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h2
  have h3 : (T:ℝ)/((T+1:ℕ):ℝ) - 1 = -(1/((T+1:ℕ):ℝ)) := by
    push_cast; field_simp; ring
  rw [h3] at h2
  unfold front
  linarith

theorem multi_independent_bound
    (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ C : ℝ, ∀ T : ℕ, 3 ≤ T → ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ T) →
      mass S ≤ front T + C := by
  obtain ⟨_,hb⟩ := witness_if_finite hf
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp (multi_block hb)
  let C := max (mass (Nat.primesLE (sizeR (R₀+3)))) (Real.log cost + expCost)
  refine ⟨C,?_⟩
  have hsmall (T : ℕ) (ht : 3 ≤ T) (S : Finset ℕ) (hi : Independent S)
      (h : ∀ p ∈ S, scale p ≤ T) (hle : T ≤ R₀+3) : mass S ≤ front T + C := by
    have hl : 1 ≤ Real.log T := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      linarith [Real.exp_one_lt_d9,show (3:ℝ) ≤ T by exact_mod_cast ht]
    have h0 : 0 ≤ front T := by unfold front; linarith [Real.log_nonneg hl]
    exact (mass_mono (hi.bounded (fun _ hp => (h _ hp).trans hle))).trans
      ((le_max_left ..).trans (le_add_of_nonneg_left h0))
  intro T ht
  induction T, ht using Nat.le_induction with
  | base => exact fun S hi h => hsmall _ (by decide) S hi h (by omega)
  | succ t ht ih =>
    intro S hi h
    by_cases hle : t+1 ≤ R₀+3
    · exact hsmall _ (by omega) S hi h hle
    by_cases hr : Costly S (t+1)
    · have h1 := hR (t+1) (by omega) S hi hr
      have h2 := ih _ (hi.subset (filter_subset (fun p => ¬ scale p = t+1) S)) (by
        intro p hp
        obtain ⟨hm,hn⟩ := mem_filter.mp hp
        have := h p hm
        omega)
      have h3 := sum_filter_add_sum_filter_not S (fun p => scale p = t+1) (fun p => 1 / (p:ℝ))
      have h4 := front_step (show 2 ≤ t by omega)
      unfold mass at *
      linarith only [h1,h2,h3,h4]
    · have hm := (mass_le_primeMass (P := (· ∈ S)) (hi.bounded h) (fun _ h => h)).trans
        (le_of_not_gt hr)
      have hC : Real.log cost + expCost ≤ C := le_max_right ..
      linarith

theorem main_of_front
    (h : ∀ C : ℝ, ∃ T : ℕ, 3 ≤ T ∧ ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ T) ∧ front T + C < mass S) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨C,hC⟩ := multi_independent_bound hf
  obtain ⟨T,ht,S,hi,hp,hm⟩ := h C
  exact hm.not_ge (hC T ht S hi hp)

#print axioms main_of_front
