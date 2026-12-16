import Msum
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open scoped Classical in
noncomputable def balancedRows (R Y : ℕ) (z : ℝ) :=
  (Icc 3 (Y / levelR R ^ 1000)).filter fun m : ℕ =>
    Squarefree m ∧ (2:ℝ)^m.primeFactors.card ≤ Dcap R ∧
    ∃ d : ℕ, d ∣ m ∧ Real.log (sizeR R)/128 ≤ Real.log d ∧
      |Real.log d - z| ≤ 20 * (R:ℝ)^2

def route (x : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨x.1 / x.2, x.2⟩

lemma route_in {R Y m d r : ℕ} {z : ℝ} (hy : Y ≤ sizeR R)
    (hm : m ∈ balancedRows R Y z) (hd : d ∣ m)
    (hz : |Real.log d - z| ≤ 20 * (R:ℝ)^2) (hr : r ∈ d.primeFactors) :
    route ⟨m,r⟩ ∈ (fewDivs R).sigma (stripUnion R z) := by
  classical
  obtain ⟨ha,hs,hc,_⟩ := mem_filter.mp hm
  have hmX := ((mem_Icc.mp ha).2.trans (Nat.div_le_self ..)).trans hy
  have dr := Nat.dvd_of_mem_primeFactors hr
  have hrd := dr.trans hd
  have hn := Nat.div_dvd_of_dvd hrd
  have hn0 := Nat.pos_of_dvd_of_pos hn (Nat.pos_of_ne_zero hs.ne_zero)
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hs.ne_zero)
  have hb0 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dr) hd0
  have hp := Nat.prime_of_mem_primeFactors hr
  have hr0 := hp.pos
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hn0,(Nat.div_le_self _ _).trans hmX⟩,(div_count_le hs hn).trans hc⟩,?_⟩
  refine mem_biUnion.mpr ⟨d/r,Nat.mem_divisors.mpr
    ⟨(Nat.dvd_div_iff_mul_dvd hrd).mpr (by rwa [Nat.mul_div_cancel' dr]),hn0.ne'⟩,
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hrd).trans hmX,hp⟩,?_⟩⟩
  change |Real.log ((d/r:ℕ):ℝ) + Real.log r - z| ≤ _
  rw [← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul,Nat.div_mul_cancel dr]
  exact hz

lemma strip_weight {m r : ℕ} (hr : r.Prime) (hd : r ∣ m) :
    (m:ℝ)⁻¹ * Real.log r ≤ ((m/r:ℕ):ℝ)⁻¹ * logShare r := by
  have he := Nat.div_mul_cancel hd
  have h2 := hr.two_le
  have h0 : 0 < r-1 := by omega
  calc
    _ = (((m/r:ℕ):ℝ) * r)⁻¹ * Real.log r := by rw [← Nat.cast_mul,he]
    _ ≤ _ := by
      rw [mul_inv,mul_assoc,inv_mul_eq_div (r:ℝ) (Real.log r),logShare]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (log_nat_nonneg r) (by positivity)
          (Nat.cast_le.mpr (Nat.sub_le ..))) (inv_nonneg.mpr (Nat.cast_nonneg (m/r)))
#print axioms route_in
#print axioms strip_weight
end OMA.A277312
