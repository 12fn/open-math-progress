import Hmean
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def smallProduct (R : ℕ) := ∏ l ∈ Nat.primesLE (R^10), l

lemma smallProduct_pos (R : ℕ) : 0 < smallProduct R :=
  prod_pos fun _ hl => (Nat.mem_primesLE.mp hl).2.pos

noncomputable def radCharge (R q : ℕ) :=
  Real.log ((q-1).gcd (smallProduct R))

lemma rad_dom {R Y k m : ℕ} (h : Ordinary R Y k) (hd : m ∣ k) :
    radLog R (carmichael m) ≤ ∑ q ∈ k.primeFactors, radCharge R q := by
  let S := (carmichael m).primeFactors.filter (· ≤ R^10)
  let g := fun q : ℕ => (q-1).gcd (smallProduct R)
  let B := ∏ q ∈ k.primeFactors, g q
  have hp (q : ℕ) : 0 < g q := Nat.gcd_pos_of_pos_right _ (smallProduct_pos R)
  have hb : 0 < B := prod_pos fun q _ => hp q
  have hsub : S ⊆ B.primeFactors := by
    intro l hl
    obtain ⟨hl,hle⟩ := mem_filter.mp hl
    have hpr := Nat.prime_of_mem_primeFactors hl
    have hdiv := (Nat.dvd_of_mem_primeFactors hl).trans (carmichael_dvd hd)
    rw [sqfree_lcm h.hs] at hdiv
    obtain ⟨q,hq,hql⟩ := (hpr.prime.dvd_finsetProd_iff carmichael).mp
      (hdiv.trans (lcm_dvd_prod _ _))
    rw [lam_prime (Nat.prime_of_mem_primeFactors hq) (h.odd_of_dvd
      (Nat.dvd_of_mem_primeFactors hq))] at hql
    have hd' : l ∣ smallProduct R :=
      dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hle,hpr⟩)
    exact Nat.mem_primeFactors.mpr ⟨hpr,(Nat.dvd_gcd hql hd').trans
      (dvd_prod_of_mem g hq),hb.ne'⟩
  have hx := (prod_dvd_prod_of_subset S B.primeFactors id hsub).trans
    (Nat.prod_primeFactors_dvd B)
  have hS (l : ℕ) (hl : l ∈ S) : 0 < l := (Nat.prime_of_mem_primeFactors (mem_filter.mp hl).1).pos
  have he := Real.log_le_log (Nat.cast_pos.mpr (prod_pos hS))
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_dvd hb hx))
  unfold B at he
  rw [Nat.cast_prod,Nat.cast_prod,Real.log_prod (fun l hl => by exact_mod_cast (hS l hl).ne'),
    Real.log_prod (fun q _ => by exact_mod_cast (hp q).ne')] at he
  exact he

lemma rad_charge_sum :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℕ in atTop,
      ∑ q ∈ Nat.primesLE (sizeR R), Real.exp (radCharge R q / Real.log R) / q ≤ D*R := by
  obtain ⟨D,hD,h⟩ := prime_tilt (show (0:ℝ) ≤ 1 by norm_num)
  refine ⟨D,hD,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with R h hr
  have hs : tiltCost (1 / Real.log R) (smallProduct R) ≤ 20*1*Real.exp (10*1) + 242 := by
    have hf : (smallProduct R).primeFactors.filter (· ≤ R^10) = (smallProduct R).primeFactors := by
      apply filter_true_of_mem
      rw [smallProduct,Nat.primeFactors_prod (fun l hl => (Nat.mem_primesLE.mp hl).2)]
      exact fun _ hl => (Nat.mem_primesLE.mp hl).1
    have hh := tilt_inner hr (show (0:ℝ) ≤ 1 by norm_num) (smallProduct R)
    rw [hf] at hh
    exact hh.trans (le_add_of_nonneg_right (by norm_num))
  simpa only [tilt,radCharge,one_div,inv_mul_eq_div] using h _ (smallProduct_pos R) hs
#print axioms rad_dom

end OMA.A277312
