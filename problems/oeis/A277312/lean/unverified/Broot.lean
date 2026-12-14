import Bmertens
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma sqrt_top : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (n*n)).mono fun _ h => Nat.le_sqrt.mpr h

lemma sqrt_four {R : ℕ} (h : 2 ≤ R.sqrt) : R ≤ R.sqrt^4 := by
  have hh : R.sqrt.succ ≤ R.sqrt^2 := by nlinarith
  exact (Nat.lt_succ_sqrt' R).le.trans ((Nat.pow_le_pow_left hh 2).trans_eq (by ring))

lemma log_sqrt {R : ℕ} (h : 2 ≤ R.sqrt) :
    Real.log R ≤ 4*Real.log R.sqrt := by
  have hR := h.trans (Nat.sqrt_le_self R)
  have hh := Real.log_le_log (by positivity : (0:ℝ) < R)
    (by exact_mod_cast sqrt_four h : (R:ℝ) ≤ (R.sqrt:ℝ)^4)
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

lemma root_size : ∀ᶠ R : ℕ in atTop, (R.sqrt:ℝ)^16 ≤ Real.log (sizeR R) := by
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop 2),
    sqrt_top.eventually (log_error (c:=1/100) (by norm_num) 10),
    log_size_top.eventually (eventually_gt_atTop 0)] with R hr he hx
  refine (Real.log_le_log_iff (by positivity) hx).mp ?_
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [he,loglog_range R,show (R.sqrt:ℝ) ≤ R by exact_mod_cast Nat.sqrt_le_self R,
    Nat.cast_nonneg (α:=ℝ) R]

open scoped Classical in
noncomputable def smallMods (R : ℕ) :=
  (Nat.primesLE R.sqrt).filter (Sound R.sqrt)

lemma small_mem {l R : ℕ} :
    l ∈ smallMods R ↔ l.Prime ∧ l ≤ R.sqrt ∧ Sound R.sqrt l := by
  classical
  simp only [smallMods,mem_filter,Nat.mem_primesLE]
  tauto

lemma small_drift :
    ∀ᶠ R : ℕ in atTop, ∀ l ∈ smallMods R,
    (R:ℝ)/l + (∑ p ∈ Nat.primesLE (sizeR R), (wt l p - (p:ℝ)⁻¹)) ≤
      -(12*Real.log R) := by
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop 2),
    sqrt_top.eventually (log_error (c:=1/100) (by norm_num) 10),root_size,
    size_tendsto.eventually (eventually_ge_atTop 3)] with R hr he hx hX l hl
  obtain ⟨hp,hq,hs⟩ := small_mem.mp hl
  have h1 := hs.mertens hp (by exact_mod_cast hr) hX hx
  have h2 := wt_diff l (sizeR R)
  have h3 : (5:ℝ)/2 * (R+1) / l ≤ Real.log (Real.log (sizeR R)) / l :=
    div_le_div_of_nonneg_right (loglog_range R) (by positivity)
  have hl' : (0:ℝ) < l := by exact_mod_cast hp.pos
  have h4 : (R:ℝ)/l - 1/2 * ((5:ℝ)/2 * (R+1) / l) ≤ -(R.sqrt:ℝ)/4 := by
    have hh : (R.sqrt:ℝ)*l ≤ R := by
      exact_mod_cast (Nat.mul_le_mul_left R.sqrt hq).trans (Nat.sqrt_le R)
    field_simp
    linarith only [hh]
  linarith only [h1,h2,h3,h4,he,log_sqrt hr,log_nat_nonneg R.sqrt]

#print axioms small_drift
