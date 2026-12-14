import Ascale
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Saving (e : ℕ → ℝ) : Prop :=
  (∀ R, 0 ≤ e R) ∧ ∀ C : ℝ, 0 < C → ∀ᶠ R : ℕ in atTop, C * W (sizeR R)^7 * e R ≤ 1

lemma rowUnion_light {F : ℕ → ℕ → ℕ → ℕ → Finset ℕ}
    (hF : ∀ {X V m g : ℕ}, 2 < m → g ∈ divs X m → (F X V m g).card ≤ (row X V m g).card)
    {A : ℕ → ℕ → Finset ℕ} {e : ℕ → ℝ}
    (ha : ∀ R Y, A R Y ⊆ Icc 3 (Y / levelR R ^ 1000)) (he : Saving e)
    (hmass : ∀ᶠ R : ℕ in atTop, ∀ Y ≤ sizeR R,
      ∑ m ∈ A R Y, (m:ℝ)⁻¹ ≤ e R * Real.log (sizeR R)) :
    Light fun R Y => rowUnion F Y (levelR R) (A R Y) := by
  intro C hc
  filter_upwards [hmass,he.2 (8*C) (by positivity),eventually_ge_atTop 4,
    log_size_upper,scale_poly (C := 2*C) (by positivity)] with R hd hw hR htop he' Y hY hy
  let V := levelR R
  let X := sizeR R
  let B := exponentR R
  have hV := level_ge R
  have hv : (1:ℝ) < V := by exact_mod_cast hV
  have hv' := Real.log_pos hv
  have hY2 : 2 ≤ Y := by have := block_lower (show 1 ≤ R by omega); omega
  have hX : 2 ≤ X := hY2.trans hy
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hwp := W_pos (show 1 ≤ X by omega)
  have hlog : Real.log X = B * Real.log V := (log_sizes R).2
  have hτ : ∀ m ≤ Y, (divs Y m).card ≤ V^350 := fun _ h =>
    (card_le_card (divs_mono hy)).trans (divs_uniform hR (h.trans hy))
  have hbound := rowUnion_count hF hY2 hV hτ (ha R Y)
  have he0 := he.1 R
  have ht : 8*C*(R:ℝ)^2 * (B:ℝ)^2 * W X ^ 3 * e R ≤ 1 := by
    calc
      _ ≤ 8*C*W X ^ 2 * W X ^ 2 * W X ^ 3 * e R := by
        have ha : (B:ℝ) ≤ W X := exponent_le_W R
        have hr : (R:ℝ) ≤ W X := le_trans (by exact_mod_cast
          (show R ≤ B by unfold B exponentR; omega)) ha
        gcongr
      _ = 8*C*W X ^ 7*e R := by ring
      _ ≤ _ := hw
  have hm : C * (R:ℝ)^2 * Real.log X *
      (4 * Y * W Y ^ 3 * (∑ m ∈ A R Y, (m:ℝ)⁻¹) / (Real.log V)^2)
      ≤ (Y:ℝ)/2 := by
    calc
      _ ≤ C * (R:ℝ)^2 * Real.log X *
          (4 * Y * W X ^ 3 * (e R * Real.log X) / (Real.log V)^2) := by
        have hwp' := W_pos (show 1 ≤ Y by omega)
        have hw' : W Y ≤ W X := W_mono (by omega) hy
        have hm : (∑ m ∈ A R Y, (m:ℝ)⁻¹) ≤ e R * Real.log X := hd Y hy
        have hh : 0 ≤ ∑ m ∈ A R Y, (m:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
        gcongr
      _ = (Y:ℝ)/2 * (8*C*(R:ℝ)^2 * (B:ℝ)^2 * W X ^ 3 * e R) := by
        rw [hlog]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  have herr : C * (R:ℝ)^2 * Real.log X * ((Y:ℝ)/(V:ℝ)^10) ≤ (Y:ℝ)/2 := by
    have h1 : Real.log X ≤ V := by
      linarith [log_size_level R,show (0:ℝ) ≤ 2^(5*R) by positivity]
    have hl' : 2*C*(R:ℝ)^2 * Real.log X ≤ (V:ℝ)^10 := by
      refine le_trans ?_ (pow_le_pow_right₀ hv.le (by decide : 2 ≤ 10))
      rw [sq (V:ℝ)]
      exact mul_le_mul (he'.trans h1) h1 hx.le (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α:=ℝ) Y)]
  refine (mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ C * (R:ℝ)^2 * Real.log X)).trans ?_
  rw [mul_add]
  linarith only [hm,herr]

lemma cover_light {A : ℕ → ℕ → Finset ℕ} {e : ℕ → ℝ}
    (ha : ∀ R Y, A R Y ⊆ Icc 3 (Y / levelR R ^ 1000)) (he : Saving e)
    (hmass : ∀ᶠ R : ℕ in atTop, ∀ Y ≤ sizeR R,
      ∑ m ∈ A R Y, (m:ℝ)⁻¹ ≤ e R * Real.log (sizeR R)) :
    Light fun R Y => anyCover Y (levelR R) (A R Y) := by
  exact rowUnion_light (F:=row) (fun _ _ => le_rfl) ha he hmass

def localExc (l R Y : ℕ) := anyCover Y (levelR R) (few Y (levelR R) R l)

lemma localExc_light {l : ℕ} (hl : l.Prime) : Light (localExc l) := by
  obtain ⟨D,hD⟩ := few_exp hl
  apply cover_light (A := fun R Y => few Y (levelR R) R l)
    (e := fun R => Real.exp (D-(R:ℝ)/(4*l))) (fun _ _ => filter_subset _ _)
  · exact ⟨fun _ => (Real.exp_pos _).le,W_exp_pow 7 hl D⟩
  · filter_upwards [hD] with R h Y hy
    exact (fewMass_mono hy).trans (h (levelR R))

#print axioms localExc_light
lemma scale_prime {p R : ℕ} (he : scale p = R) (hr : 1 ≤ R) : levelR R < p := by
  have := scale_lt he hr
  have := block_lower hr
  omega

lemma many_regular (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → ∀ l ∈ S, R ≤ l * cnt l k := by
  have hs := (smooth_light.image (fun k => k - carmichael k)).union
    (Light.biUnion (S := S) (s := localExc) fun l hl => localExc_light (hS l hl))
  refine ⟨_,hs,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hpr he Y h2p hy hout k hk hkp l hl
  simp only [mem_union,not_or,mem_biUnion,not_exists,not_and] at hout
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
  apply hout.2 l hl
  refine anyCover_mem hV hpr hvp hpk hx hsq hkp hn hq ?_
  intro m hm hs' hd hmul
  have hcnt : cnt l m ≤ cnt l k :=
    card_le_card (filter_subset_filter _ (Nat.primeFactors_mono hd hsq.ne_zero))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
    (pow_pos (show 0 < V by unfold V; omega) 1000)).mpr hmul⟩,hs',
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hcnt) hc⟩

#print axioms many_regular
