import Broot
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma uniform_few :
    ∀ᶠ R : ℕ in atTop, ∀ Y ≤ sizeR R, ∀ l ∈ smallMods R, ∀ V : ℕ,
      fewMass Y V R l ≤ Real.exp 5 / (R:ℝ)^12 * Real.log (sizeR R) := by
  filter_upwards [small_drift,size_tendsto.eventually (eventually_ge_atTop 2),
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with R hh hx hl hr Y hy l hl' V
  let X := sizeR R
  have ht := le_trans (few_bound (X:=X) (V:=V) (R:=R) (small_mem.mp hl').1)
    (mul_le_mul_of_nonneg_left (weight_prod hx (wt l)
      (fun p => by unfold wt; positivity)) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add] at ht
  have h1 : Real.exp 4 * (1 + Real.log X) ≤ Real.exp 5 * Real.log X := by
    rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le
  refine (fewMass_mono hy).trans (ht.trans ((mul_le_mul (Real.exp_le_exp.mpr (hh l hl'))
    h1 (by have := log_nat_nonneg X; positivity) (Real.exp_pos _).le).trans ?_))
  have he : Real.exp (12 * Real.log R) = (R:ℝ)^12 := by
    simpa using (Real.exp_nat_mul (Real.log R) 12).trans
      (congrArg (fun x : ℝ => x^12) (Real.exp_log (by positivity : 0 < (R:ℝ))))
  rw [Real.exp_neg,he,← mul_assoc,mul_comm ((R:ℝ)^12)⁻¹,← div_eq_mul_inv]

noncomputable def missingMod (R Y : ℕ) :=
  (smallMods R).biUnion fun l => few Y (levelR R) R l

noncomputable def missingCover (R Y : ℕ) := anyCover Y (levelR R) (missingMod R Y)

lemma smallMods_card (R : ℕ) : (smallMods R).card ≤ R := by
  have h : smallMods R ⊆ Icc 1 R := by
    intro l hl
    obtain ⟨hp,hle,_⟩ := small_mem.mp hl
    exact mem_Icc.mpr ⟨hp.pos,hle.trans (Nat.sqrt_le_self R)⟩
  exact (card_le_card h).trans (by rw [Nat.card_Icc]; omega)

lemma missing_light_for {F : ℕ → ℕ → ℕ → ℕ → Finset ℕ}
    (hF : ∀ {X V m g : ℕ}, 2 < m → g ∈ divs X m → (F X V m g).card ≤ (row X V m g).card)
     :
    Light fun R Y => rowUnion F Y (levelR R) (missingMod R Y) := by
  apply rowUnion_light hF (A:=missingMod) _ saving_ten
  · filter_upwards [uniform_few,eventually_ge_atTop 1] with R hu hr Y hy
    have h1 := (mass_biUnion_le (smallMods R) (fun l => few Y (levelR R) R l))
    have h2 := sum_le_sum fun l hl => hu Y hy l hl (levelR R)
    unfold mass at h1
    simp only [one_div] at h1
    refine h1.trans (h2.trans ?_)
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg _)
    have h3 : ((smallMods R).card:ℝ) ≤ (R:ℝ)^2 := by
      exact_mod_cast (smallMods_card R).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    rw [← mul_div_assoc]
    field_simp
    linarith
  · intro R Y m hm
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp hl).1

lemma missing_light : Light missingCover :=
  missing_light_for (F:=row) (fun _ _ => le_rfl)

#print axioms missing_light

lemma missing_mem {R Y p k l : ℕ} (hR : 1 ≤ R) (he : scale p = R) (hpr : Nat.Prime p)
    (h2p : 2*p ≤ Y) (hk : k < p^2) (hkp : k - carmichael k = p)
    (hl : l ∈ smallMods R) (hc : l * cnt l k < R) :
    p ∈ (smoothSet Y (levelR R ^ 1000)).image (fun k => k - carmichael k) ∪ missingCover R Y := by
  let V := levelR R
  have hV := level_ge R
  have hvp := scale_prime he hR
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk hkp
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  by_cases hq : ∃ q ∈ k.primeFactors, V^1000 < q
  · refine mem_union_right _ (anyCover_mem hV hpr hvp hpk hx hsq hkp hn hq ?_)
    intro m hm hs hd hmul
    have hcnt : cnt l m ≤ cnt l k :=
      card_le_card (filter_subset_filter _ (Nat.primeFactors_mono hd hsq.ne_zero))
    exact mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,
      (Nat.le_div_iff_mul_le (by positivity : 0 < V^1000)).mpr hmul⟩,hs,
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hcnt) hc⟩⟩
  · push Not at hq
    exact mem_union_left _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq' => Nat.mem_primesLE.mpr ⟨hq q hq',Nat.prime_of_mem_primeFactors hq'⟩⟩,hkp⟩)

theorem uniform_many : Regular fun R p => ∀ k < p^2, k - carmichael k = p →
    ∀ l ∈ smallMods R, R ≤ l * cnt l k := by
  refine ⟨_,(smooth_light.image (fun k => k - carmichael k)).union missing_light,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hpr he Y h2p hy hout k hk hkp l hl
  exact le_of_not_gt fun hc => hout (missing_mem hr he hpr h2p hk hkp hl hc)

#print axioms uniform_many
