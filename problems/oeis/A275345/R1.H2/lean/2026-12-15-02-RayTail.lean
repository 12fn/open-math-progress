import RayTerm
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


structure OnRay (l : Filter ℕ) (s r : Multiset ℕ) (B v : ℝ) (u : ℕ → ℝ) : Prop where
  hl : l ≤ atTop
  hb : 0 < B
  hu : B < 1
  ht : ∀ i, rayRate r B i ≤ 1
  lim : Tendsto u l (𝓝 v)
  data : ∀ᶠ n in l, (0 ≤ u n ∧ u n ≤ 5) ∧ u n*B^n < 1 ∧
    HasSum (rayTerm s r B n (u n)) (1-u n*B^n)⁻¹

variable {l : Filter ℕ} {s r : Multiset ℕ} {B v z : ℝ} {u : ℕ → ℝ} {j : ℕ}

def rayRest (s r : Multiset ℕ) (B : ℝ) (j n : ℕ) (x : ℝ) :=
  (1-x*B^n)⁻¹ - ∑ i ∈ Finset.range j, rayTerm s r B n x i

lemma OnRay.rest (h : OnRay l s r B v u) (hd : ∀ i ≥ j, rayRate r B (i+1) < rayRate r B i)
    (hz : rayRate r B j < z) :
    ScLim l z (fun n => rayRest s r B j n (u n)) 0 := by
  let x := rayRate r B j
  have hx := rayRate_pos r h.hb j
  have hz' := hx.trans hz
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/5) h.hu
  have hb := h.hb
  let M := rayRate (s+k • r) (5*B^k)
  have hsum := rayRate_sum (s+k • r) (by positivity : 0 ≤ 5*B^k) (by linarith)
  have htail := (hasSum_nat_add_iff' j).mpr hsum.hasSum
  let C := (∑' i, M i) - ∑ i ∈ Finset.range j, M i
  have he : Tendsto (fun n : ℕ => (C/x^k)*(x/z)^n) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C/x^k)).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx.le hz'.le)
        ((div_lt_one hz').mpr hz)).mono_left h.hl)
  apply squeeze_zero' _ _ he
  · filter_upwards [h.data] with n hn
    have hm := (hasSum_nat_add_iff' j).mpr hn.2.2
    have hh := hasSum_le (fun i => rayTerm_nonneg s r hb n hn.1.1 (i+j))
      (show HasSum (fun _ : ℕ => (0:ℝ)) 0 from hasSum_zero) hm
    exact div_nonneg hh (by positivity)
  · filter_upwards [h.data,h.hl (eventually_ge_atTop k)] with n hn hnk
    have hm := (hasSum_nat_add_iff' j).mpr hn.2.2
    have hdec := antitoneOn_nat_Ici_of_succ_le (f := rayRate r B) (k := j)
      (fun i hi => (hd i hi).le)
    have hh : rayRest s r B j n (u n) ≤ C*x^(n-k) :=
      hasSum_le (fun i => rayTerm_dom hnk hn.1.1 hn.1.2 hb
        (hdec (show j ≤ j from le_rfl) (show j ≤ i+j by omega) (by omega))) hm
        (htail.mul_right (x^(n-k)))
    apply (div_le_div_of_nonneg_right hh (show 0 ≤ z^n by positivity)).trans
    have hv : 0 < x := hx
    rw [div_pow,pow_sub₀ _ hv.ne' hnk]
    exact le_of_eq (by field_simp)

def rayPoly (s r : Multiset ℕ) (B : ℝ) (j n : ℕ) (x : ℝ) :=
  (1-x*B^n) * (∑ i ∈ Finset.range j, rayTerm s r B n x i) - 1

def rayLead (s : Multiset ℕ) (v : ℝ) (j : ℕ) := (sigPolyVal s (j+1) : ℝ)*v^(j+2)

lemma OnRay.leading (h : OnRay l s r B v u)
    (hd : ∀ i ≥ j, rayRate r B (i+1) < rayRate r B i) :
    ScLim l (rayRate r B j) (fun n => rayPoly s r B j n (u n)) (-rayLead s v j) := by
  have hh := h.rest (j := j+1) (fun i hi => hd _ (by omega)) (hd j le_rfl)
  have hz := rayRate_pos r h.hb j
  have ht : ScLim l (rayRate r B j) (fun n => rayTerm s r B n (u n) j) (rayLead s v j) := by
    simpa only [ScLim,rayTerm,rayLead,mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')] using
      (tendsto_const_nhds (x := (sigPolyVal s (j+1):ℝ))).mul (h.lim.pow (j+2))
  have hm := h.lim.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one h.hb.le h.hu).mono_left h.hl)
  have hv := (hh.add ht).times (hm.sub_const 1)
  rw [zero_add,mul_zero,zero_sub,mul_neg_one] at hv
  unfold ScLim at *
  refine hv.congr' ?_
  filter_upwards [h.data] with n hn
  have he := mul_inv_cancel₀ (sub_pos.mpr hn.2.1).ne'
  simp only [rayPoly,rayRest,Finset.sum_range_succ]
  congr 1
  linear_combination -he

end
end Granvik
