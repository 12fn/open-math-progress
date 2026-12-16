import InertCount
namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

set_option exponentiation.threshold 5000
open OMA.S_oeis_a270706

lemma expect_uniform {t : ℕ} (ht : 100000 ≤ t) (hl : (16*log t)^40 ≤ t) (n : ℕ) :
    (t:ℝ)^223 ≤ expected n t := by
  have hb : 7 ≤ t^4 := (show 7 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)
  have hw := window_small hb
  have hd := density_pos (small_admissible (t^4)) n
  have hw0 : 0 ≤ weight (t^4) (small (t^4)) := by
    linarith [(weight_bounds hw).1,log_large hb]
  have h := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  rw [Nat.cast_pow,Real.log_pow] at h
  push_cast at h
  rw [show (4:ℝ)*(4*log t) = 16*log t by ring] at h
  have h1 := h.trans (mul_le_mul_of_nonneg_left hl hd.le)
  apply (le_mul_of_one_le_right (by positivity : 0 ≤ (t:ℝ)^223) h1).trans_eq
  rw [expected,extent,Nat.cast_mul,Nat.cast_pow]; push_cast;ring

lemma plentiful {t : ℕ} (ht : 100000 ≤ t) (hl : 16600 ≤ log t)
    (hs : accurate (t^4)) (hg : (16*log t)^40 ≤ t)
    {n : ℕ} (hn : n < t^2020) (a : ℕ) :
    t^222 + 1 ≤ (light n t a \ repeats n t).card := by
  have hu := (mul_le_mul_of_nonneg_left (expect_uniform ht hg n)
    (by norm_num : (0:ℝ) ≤ 3/100)).trans (many_light (by omega) hl hs n a)
  have hh : 3*t^222 ≤ (light n t a).card := by
    have h : (100000:ℝ) ≤ t := by exact_mod_cast ht
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t:ℝ)^222)
    have : (3:ℝ)*(t:ℝ)^222 ≤ (light n t a).card := by linarith
    exact_mod_cast this
  have h1 := repeat_bound ht hn
  have h2 := card_le_card (inter_subset_right (s₁ := light n t a) (s₂ := repeats n t))
  have h3 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := light n t a) (s₂ := repeats n t))
  rw [show light n t a \ (light n t a ∩ repeats n t) = light n t a \ repeats n t by ext; simp] at h3
  have := pow_pos (by omega : 0 < t) 222
  omega

def range_for (n t : ℕ) := extent t ^ 4 < n ∧ 8*n+1 ≤ t^900

lemma covering : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ t ≥ k, range_for n t := by
  intro k
  let b := k + 6000*2^896
  filter_upwards [eventually_gt_atTop (extent b ^ 4)] with n hn
  have hex : ∃ u, n ≤ extent u ^ 4 := by
    refine ⟨n,?_⟩
    have h : n ≤ extent n := (Nat.le_self_pow (by decide : 224 ≠ 0) n).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))
    exact h.trans (Nat.le_self_pow (by decide) _)
  let t := Nat.find hex - 1
  have hh := Nat.find_spec hex
  have hb : b < Nat.find hex := by
    by_contra! he
    have : extent (Nat.find hex)^4 ≤ extent b^4 := by unfold extent;gcongr;exact he
    omega
  have ht : b ≤ t := by unfold t;omega
  have h1 : 6000*2^896 ≤ t := by unfold b at ht;omega
  have ht0 : 0 < t := by omega
  have hl : extent t^4 < n := lt_of_not_ge (Nat.find_min hex (by unfold t;omega : t < Nat.find hex))
  have hu : n ≤ extent (2*t)^4 := by
    apply hh.trans
    have : Nat.find hex ≤ 2*t := by unfold t;omega
    unfold extent;gcongr;exact this
  refine ⟨t,by unfold b at ht;omega,hl,?_⟩
  rw [extent,mul_pow,←pow_mul,mul_pow] at hu
  have h2 : 1 ≤ t^896 := pow_pos ht0 _
  have h3 : 8*n+1 ≤ 6000*2^896*t^896 := by
    have h4 := Nat.le_mul_of_pos_left (t^896) (by positivity : 0 < 2^896)
    norm_num at hu h4 ⊢
    omega
  apply h3.trans
  rw [show t^900 = t^4*t^896 by ring]
  exact Nat.mul_le_mul_right _ (h1.trans (Nat.le_self_pow (by decide) _))


def short_list (n t i : ℕ) :=
  i < extent t ∧ Avoids n (small (t^4)) i ∧ ¬ (5:ℤ) ∣ shift n (i+1) ∧
  (¬ ∃ u : ℤ, shift n (i+1) = u^2) ∧
  badCount (shift n (i+1)).toNat ≤ 10 ∧
  (∀ p ∈ excess t 168, ¬ (p:ℤ)^2 ∣ shift n (i+1)) ∧
  (PairAt n (t^4) i ∨ ∃ v, Represents n v ∧ v.1 = i+1)

theorem ten_inert : ∀ᶠ n : ℕ in atTop, ∃ t ≥ 100000, range_for n t ∧
    ∃ S : Finset ℕ, t^222+1 ≤ S.card ∧ ∀ i ∈ S, short_list n t i := by
  have hl : Tendsto (fun t : ℕ => log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun t : ℕ => t^4) atTop atTop := tendsto_pow_atTop (by decide)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (((eventually_ge_atTop 100000).and
    (hl.eventually (eventually_ge_atTop 16600))).and
    ((hp.eventually sieve_large).and (scaled_log 16 40)))
  filter_upwards [covering k] with n hn
  obtain ⟨t,ht,hx,hu⟩ := hn
  obtain ⟨⟨ht0,hl⟩,hs,hg⟩ := hk t ht
  have hn' : n < t^2020 := lt_of_lt_of_le (by omega : n < t^900)
    (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨a,ha⟩ := choose_progression n
  refine ⟨t,ht0,⟨hx,hu⟩,_,plentiful ht0 hl hs hg hn' a,fun i hi => ?_⟩
  obtain ⟨h1,h2,h3⟩ := mem_survivors.mp (mem_filter.mp (mem_sdiff.mp hi).1).1
  obtain ⟨hz,hu'⟩ := ha i h2
  refine ⟨h1,h3,fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h),?_,
    good_index (by omega) hx hu hi hz,?_,pair_or_rep (positive_window hx h1) h3 hz hu'⟩
  · rintro ⟨u,he⟩
    exact hu' u (by rw [he];push_cast;rfl)
  · intro p hp hd
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr h1,by
      push_cast;exact hd⟩⟩)

theorem ten_obstruction : ∀ᶠ n : ℕ in atTop, ¬ DoubleRep n →
    ∃ t ≥ 100000, range_for n t ∧ ∃ S : Finset ℕ, t^222 ≤ S.card ∧
      ∀ i ∈ S, short_list n t i ∧ PairAt n (t^4) i := by
  classical
  filter_upwards [ten_inert] with n hn
  intro hf
  obtain ⟨t,ht,hr,S,hS,hs⟩ := hn
  let U := S.filter fun i => ¬ PairAt n (t^4) i
  have good (i : ℕ) (hi : i ∈ U) : ∃ v, Represents n v ∧ v.1 = i+1 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact (hs i h1).2.2.2.2.2.2.resolve_left h2
  have hU : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu,eu⟩ := good i hi
    obtain ⟨v,hv,ev⟩ := good j hj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  refine ⟨t,ht,hr,S.filter (PairAt n (t^4)),?_,fun i hi =>
    ⟨hs i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩⟩
  have h : (S.filter (PairAt n (t^4))).card + U.card = S.card := card_filter_add_card_filter_not ..
  omega

end
end A270706.Sift
