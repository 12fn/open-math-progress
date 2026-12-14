import Aprog
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def drift (R : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE (sizeR R), (Real.exp (f p) / p - (p:ℝ)⁻¹)

noncomputable def heavy (f : ℕ → ℝ) (R Y : ℕ) : Finset ℕ :=
  (Icc 3 (Y / levelR R ^ 1000)).filter fun m =>
    Squarefree m ∧ drift R f + 10 * Real.log R < ∑ p ∈ m.primeFactors, f p

lemma heavy_mass {R Y : ℕ} (hr : 1 ≤ R) (hY : Y ≤ sizeR R)
    (hl : 1 ≤ Real.log (sizeR R)) (f : ℕ → ℝ) :
    (∑ m ∈ heavy f R Y, (m:ℝ)⁻¹) ≤ Real.exp 5 / (R:ℝ)^10 * Real.log (sizeR R) := by
  let X := sizeR R
  let g := fun p : ℕ => Real.exp (f p) / p
  have hx : 2 ≤ X := by
    apply le_trans (level_ge R)
    exact Nat.le_self_pow (by unfold exponentR; omega) _
  have hm : ∀ m ∈ heavy f R Y, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE X := by
    intro m hm
    have hu := ((mem_Icc.mp (mem_filter.mp hm).1).2.trans (Nat.div_le_self ..)).trans hY
    exact ⟨(mem_filter.mp hm).2.1,fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hu,Nat.prime_of_mem_primeFactors hp⟩⟩
  have hg (p : ℕ) : 0 ≤ g p := by unfold g; positivity
  have hb := (subset_weight hm g hg).trans (weight_prod hx g hg)
  have h : Real.exp (drift R f + 10 * Real.log R) *
      (∑ m ∈ heavy f R Y, (m:ℝ)⁻¹) ≤ Real.exp (drift R f) * (Real.exp 4 * (1+Real.log X)) := by
    refine le_trans ?_ hb
    rw [mul_sum]
    apply sum_le_sum
    intro m h
    unfold g
    rw [shifted_prod (hm m h).1 f,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mem_filter.mp h).2.2.le) (by positivity)
  have hlog : Real.exp (10 * Real.log R) = (R:ℝ)^10 := by
    simpa using (Real.exp_nat_mul (Real.log R) 10).trans
      (congrArg (fun x : ℝ => x^10) (Real.exp_log (by positivity : 0 < (R:ℝ))))
  rw [Real.exp_add,hlog,mul_assoc] at h
  have h' := le_of_mul_le_mul_left h (Real.exp_pos _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  refine h'.trans ?_
  rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change 1 ≤ Real.log X at hl
  change 1 + Real.log X ≤ Real.exp 1 * Real.log X
  nlinarith [Real.exp_one_gt_d9]

lemma saving_ten : Saving fun R => Real.exp 5 / (R:ℝ)^10 := by
  refine ⟨fun R => by positivity,fun C hc => ?_⟩
  let D := 14 * Real.exp 14
  filter_upwards [W_linear,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (C*D^7*Real.exp 5)),
    size_tendsto.eventually (eventually_ge_atTop 1)] with R hw hr hl hx
  have := W_pos hx
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  rw [← mul_div_assoc,div_le_one (by positivity)]
  calc
    _ ≤ C * (D*R)^7 * Real.exp 5 := by unfold D; gcongr
    _ = C*D^7*Real.exp 5*(R:ℝ)^7 := by ring
    _ ≤ (R:ℝ)*(R:ℝ)^7 := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hr' (by decide)

lemma heavy_light (f : ℕ → ℕ → ℝ) :
    Light fun R Y => anyCover Y (levelR R) (heavy (f R) R Y) := by
  apply cover_light (A := fun R Y => heavy (f R) R Y) (fun _ _ => filter_subset _ _) saving_ten
  filter_upwards [log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with
    R hl hr Y hy
  exact heavy_mass hr hy hl (f R)

#print axioms heavy_light

theorem additive_regular (f : ℕ → ℕ → ℝ) (hf : ∀ R q, f R q ≤ 1) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      ∑ q ∈ k.primeFactors, f R q ≤ drift R (f R) + 10 * Real.log R + 1 := by
  have hs := (smooth_light.image (fun k => k - carmichael k)).union (heavy_light f)
  refine ⟨_,hs,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hpr he Y h2p hy hout k hk hkp
  rw [mem_union,not_or] at hout
  let V := levelR R
  have hV := level_ge R
  have hvp := scale_prime he hr
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk hkp
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  have hq : ∃ q ∈ k.primeFactors, V^1000 < q := by
    by_contra! h
    apply hout.1
    apply mem_image.mpr
    exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq => Nat.mem_primesLE.mpr ⟨h q hq,Nat.prime_of_mem_primeFactors hq⟩⟩,hkp⟩
  by_contra! hc
  apply hout.2
  refine anyCover_mem_prime hV hpr hvp hpk hx hsq hkp hn hq ?_
  intro m hm hs' hd hmul q hprq heq
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
    (pow_pos (show 0 < V by unfold V; omega) 1000)).mpr hmul⟩,hs',?_⟩
  rw [heq] at hsq
  rw [heq,Nat.primeFactors_mul hs'.ne_zero hprq.ne_zero,
    sum_union (Nat.coprime_of_squarefree_mul hsq).disjoint_primeFactors,
    hprq.primeFactors,sum_singleton] at hc
  linarith only [hc,hf R q]

theorem additive_summable (f : ℕ → ℕ → ℝ) (hf : ∀ R q, f R q ≤ 1) :
    Summable (badWeight fun R p => ∀ k < p^2, k - carmichael k = p →
      ∑ q ∈ k.primeFactors, f R q ≤ drift R (f R) + 10 * Real.log R + 1) :=
  (additive_regular f hf).summable

#print axioms additive_summable
