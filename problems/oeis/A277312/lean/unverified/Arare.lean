import Aline
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def capG (R : ℕ) := 2^(800*R^2)
def J (R : ℕ) := R^5
def Z (R : ℕ) := 2^(6*R)

def rareCase (R Y : ℕ) (A B C : ℕ → ℕ → ℕ → ℕ) :=
  (Icc 1 (capG R)).biUnion fun g => (Icc 1 (capG R)).biUnion fun h =>
    (Icc 1 Y).biUnion fun u => (rareLine Y (J R) (A u g h) (B u g h) (C u g h)).biUnion
      fun r => mults Y (u*r)

lemma rareCase_count (R Y : ℕ) (A B C : ℕ → ℕ → ℕ → ℕ) :
    ((rareCase R Y A B C).card:ℝ) ≤
      (capG R:ℝ)^2 * (Y:ℝ) * (1+Real.log Y)^3 / (2:ℝ)^J R := by
  let M := 1 + Real.log Y
  have h0 : 0 ≤ M := by unfold M; linarith [log_nat_nonneg Y]
  let c := fun u g h => rareLine Y (J R) (A u g h) (B u g h) (C u g h)
  have h1 (u g h : ℕ) (hu : u ∈ Icc 1 Y) :
      (((c u g h).biUnion (fun r => mults Y (u*r))).card:ℝ) ≤
        ((Y:ℝ)*M^2 / 2^J R)*(u:ℝ)⁻¹ := by
    have hu' : 0 < u := (mem_Icc.mp hu).1
    refine (card_biUnion_real ..).trans ?_
    have hmul (r : ℕ) (hr : r ∈ c u g h) : ((mults Y (u*r)).card:ℝ) ≤
        ((Y:ℝ)*(u:ℝ)⁻¹)*(r:ℝ)⁻¹ := by
      have hr' : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
      have hcard : (mults Y (u*r)).card ≤ Y / (u*r) :=
        card_image_le.trans (Nat.card_multiples ..).le
      have ht : ((mults Y (u*r)).card:ℝ) * ((u:ℝ)*r) ≤ Y := by
        exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hcard
      field_simp
      linarith only [ht]
    refine (sum_le_sum hmul).trans ?_
    rw [← mul_sum]
    have hw : ∑ r ∈ c u g h, (r:ℝ)⁻¹ ≤ M^2/2^J R := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact rare_weight .. 
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans (le_of_eq (by ring))
  have h2 (g h : ℕ) :
      (((Icc 1 Y).biUnion fun u => (c u g h).biUnion fun r => mults Y (u*r)).card:ℝ)
        ≤ (Y:ℝ)*M^3 / 2^J R := by
    refine (card_biUnion_real ..).trans ((sum_le_sum fun u hu => h1 u g h hu).trans ?_)
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (inv_interval Y) (by positivity :
      0 ≤ (Y:ℝ)*M^2 / 2^J R)).trans ?_
    unfold M; exact le_of_eq (by ring)
  unfold rareCase
  refine (card_biUnion_real ..).trans ?_
  refine le_trans (sum_le_sum (fun g _ => (card_biUnion_real ..).trans
    (sum_le_sum fun h _ => h2 g h))) ?_
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  unfold M; exact le_of_eq (by ring)

lemma small_power : ∀ᶠ R : ℕ in atTop,
    (capG R:ℝ)^2 * (2^(5*R):ℝ)^5 * 8 ≤ (2:ℝ)^J R := by
  filter_upwards [eventually_ge_atTop 20] with R hr
  have he : 800*R^2*2 + 5*R*5 + 3 ≤ J R := by
    have h1 := Nat.pow_le_pow_left hr 3
    unfold J
    nlinarith [Nat.mul_le_mul_right (R^2) h1,show R ≤ R^2 by nlinarith]
  unfold capG
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul,show (8:ℝ) = 2^3 by norm_num,
    ← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) he

lemma rare_light (A B C : ℕ → ℕ → ℕ → ℕ) : Light fun R Y => rareCase R Y A B C := by
  apply light_simple
  filter_upwards [small_power,log_size_upper,log_size_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with R h hu hl hR Y hY hy
  have h0 : 0 < Y := by have := block_lower hR; have := level_ge R; omega
  let L := Real.log (sizeR R)
  have hL : 0 < L := by unfold L; linarith
  have hlg : 0 ≤ 1 + Real.log Y := by linarith [log_nat_nonneg Y]
  have hh : 1 + Real.log Y ≤ 2*L := by
    have hh := Real.log_le_log (by positivity : 0 < (Y:ℝ)) (by exact_mod_cast hy : (Y:ℝ) ≤ sizeR R)
    unfold L; linarith
  refine (rareCase_count R Y A B C).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (capG R:ℝ)^2 * (Y:ℝ) * (2*L)^3 * L^2 := by gcongr
    _ = (Y:ℝ) * ((capG R:ℝ)^2 * L^5 * 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by unfold L; gcongr) h) (by positivity)

def badSimple (R Y : ℕ) := rareCase R Y (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 1)
def badSlope (R Y : ℕ) := rareCase R Y (fun u g h => g*u-carmichael u/h)
  (fun u _ h => carmichael u/h) (fun _ _ _ => 0)

lemma both_light : Light fun R Y => badSimple R Y ∪ badSlope R Y :=
  (rare_light _ _ _).union (rare_light _ _ _)

#print axioms both_light
