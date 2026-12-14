import Algebraic

namespace ArchimedesCount
open OMA.S_oeis_a244644 OMA.R_oeis_a244644_R1

def slopeTest : ℕ → ℚ → Bool
  | 0, x => decide (3*x^2 < 1)
  | k+1, x => decide (x<1) && slopeTest k (2*x/(1-x^2))

private theorem doubled_lt {x y : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (g0 : 0 ≤ y) (g1 : y < 1) :
    2*x/(1-x^2) < 2*y/(1-y^2) ↔ x < y := by
  have hx : 0 < 1-x^2 := by nlinarith only [mul_pos (sub_pos.mpr h1) (show 0<1+x by linarith)]
  have hy : 0 < 1-y^2 := by nlinarith only [mul_pos (sub_pos.mpr g1) (show 0<1+y by linarith)]
  rw [div_lt_div_iff₀ hx hy]
  have he : 2*y*(1-x^2)-2*x*(1-y^2) = 2*(1+x*y)*(y-x) := by ring
  have hm : 0 < 2*(1+x*y) := by positivity
  constructor
  · intro hh
    have h : 0 < 2*(1+x*y)*(y-x) := by linarith only [he,hh]
    exact sub_pos.mp (pos_of_mul_pos_right h hm.le)
  · intro hh
    linarith only [he,mul_pos hm (sub_pos.mpr hh)]

theorem slopeTest_iff (k : ℕ) (x : ℚ) (hx : 0 < x) :
    slopeTest k x = true ↔ (x:ℝ) < Real.tan (Real.pi/(6*2^k)) := by
  induction k generalizing x with
  | zero =>
    simp only [slopeTest,decide_eq_true_eq,pow_zero,mul_one,Real.tan_pi_div_six]
    have hp : 0 < (x:ℝ) := by exact_mod_cast hx
    have hs : 0 < Real.sqrt 3 := by positivity
    rw [lt_div_iff₀ hs]
    have hsq : ((x:ℝ)*Real.sqrt 3)^2 = 3*(x:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num)]; ring
    constructor
    · intro h
      have hh : (3:ℝ)*(x:ℝ)^2<1 := by exact_mod_cast h
      nlinarith only [hsq,hh,sq_nonneg ((x:ℝ)*Real.sqrt 3-1)]
    · intro h
      have hh := pow_lt_pow_left₀ h (mul_pos hp hs).le (by decide : 2≠0)
      rw [hsq,one_pow] at hh
      exact_mod_cast hh
  | succ k ih =>
    let t := Real.pi/(6*2^(k+1))
    have ht : 0 < t := by dsimp [t]; positivity
    have ht4 : t < Real.pi/4 := by
      dsimp [t]
      apply div_lt_div_of_pos_left Real.pi_pos (by norm_num)
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k+1)]
    have ht2 : t < Real.pi/2 := by linarith [Real.pi_pos]
    have hty : 0 < Real.tan t := Real.tan_pos_of_pos_of_lt_pi_div_two ht ht2
    have ht1 : Real.tan t < 1 := by
      rw [←Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos],ht2⟩
        ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ ht4
    simp only [slopeTest,Bool.and_eq_true,decide_eq_true_eq]
    by_cases hsmall : x<1
    · have hxr : (x:ℝ)<1 := by exact_mod_cast hsmall
      have hx' : 0<2*x/(1-x^2) := by
        apply div_pos (by positivity)
        nlinarith only [mul_pos (sub_pos.mpr hsmall) (show 0<1+x by linarith)]
      rw [and_iff_right hsmall,ih _ hx']
      push_cast
      have hid : Real.pi / (6*2^k) = 2*t := by
        dsimp [t]; rw [pow_succ]; field_simp; ring
      rw [hid,Real.tan_two_mul]
      simpa only [two_mul] using doubled_lt (by exact_mod_cast hx.le) hxr hty.le ht1
    · simp only [hsmall,false_and,false_iff,not_lt]
      exact ht1.le.trans (by exact_mod_cast (le_of_not_gt hsmall))

def belowPolygon (k : ℕ) (q : ℚ) := slopeTest k (q/(6*2^k))

theorem belowPolygon_iff (k : ℕ) (q : ℚ) (hq : 0<q) :
    belowPolygon k q = true ↔ (q:ℝ) < upp k := by
  rw [belowPolygon,slopeTest_iff _ _ (by positivity),upp,polygon_formula]
  push_cast
  rw [div_lt_iff₀ (by positivity)]
  simp [mul_comm]

def rationalWitness (n k l : ℕ) (q : ℚ) : Prop :=
  0<q ∧ belowPolygon l q = false ∧ belowPolygon k (q+1/10^n) = true ∧
    q^3*10^n < 108*4^k
instance (n k l : ℕ) (q : ℚ) : Decidable (rationalWitness n k l q) := by
  unfold rationalWitness
  infer_instance

theorem false_iff_rational_witness : (¬ (type_of% @OMA.S_oeis_a244644.main)) ↔
    ∃ (n k l : ℕ) (q : ℚ), rationalWitness n k l q := by
  rw [false_iff_polygon_witness]
  constructor
  · rintro ⟨n,k,l,hh,he⟩
    have ht : upp l < transition n k := by
      apply (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
      change (upp l)^3 < (transition n k)^3
      rw [transition_cube,lt_div_iff₀ (by positivity)]
      exact hh
    have hd := (div_lt_iff₀ (show 0<(10:ℝ)^n by positivity)).mpr he
    obtain ⟨q,hl,hq⟩ := exists_rat_btwn (lt_min ht (show upp l < upp k-1/(10:ℝ)^n by linarith))
    have hqr : (0:ℝ)<q := by linarith [(error_products l).2.2,Real.pi_pos]
    have hq' : (0:ℚ)<q := by exact_mod_cast hqr
    refine ⟨n,k,l,q,hq',?_,(belowPolygon_iff _ _ (by positivity)).mpr ?_,?_⟩
    · cases h : belowPolygon l q with
      | false => rfl
      | true => exact (hl.not_gt ((belowPolygon_iff _ _ hq').mp h)).elim
    · push_cast
      linarith [hq.trans_le (min_le_right _ _)]
    · have hh' := (Odd.strictMono_pow (by decide : Odd 3)) (hq.trans_le (min_le_left _ _))
      change (q:ℝ)^3 < (transition n k)^3 at hh'
      rw [transition_cube,lt_div_iff₀ (by positivity)] at hh'
      exact_mod_cast hh'
  · rintro ⟨n,k,l,q,hq,hno,hyes,hc⟩
    have hl : upp l ≤ (q:ℝ) := by
      by_contra! h
      have := (belowPolygon_iff _ _ hq).mpr h
      simp [hno] at this
    have hk := (belowPolygon_iff k _ (by positivity : 0<q+1/(10:ℚ)^n)).mp hyes
    push_cast at hk
    have hcr : (q:ℝ)^3*10^n < 108*4^k := by exact_mod_cast hc
    refine ⟨n,k,l,(mul_le_mul_of_nonneg_right ((Odd.strictMono_pow (by decide : Odd 3)).monotone hl)
      (show 0≤(10:ℝ)^n by positivity)).trans_lt hcr,?_⟩
    apply (div_lt_iff₀ (by positivity)).mp
    linarith

end ArchimedesCount
