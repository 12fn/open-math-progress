import Hrad
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma light_small_mass (s : ℕ → ℕ → Finset ℕ)
    (h : ∀ᶠ R : ℕ in atTop, ∀ Y, Y ≤ sizeR R →
      (∀ k ∈ s R Y, 0 < k ∧ k ≤ Y) ∧ Real.exp (10*R) * mass (s R Y) ≤ 1) : Light s := by
  intro C hc
  filter_upwards [h,light_factor hc] with R hh hf Y _ hy
  obtain ⟨h1,h2⟩ := hh Y hy
  have he : ((s R Y).card:ℝ) ≤ Y * mass (s R Y) := by
    have hc' : ((s R Y).card:ℝ) = ∑ _k ∈ s R Y, (1:ℝ) := by simp
    rw [mass,mul_sum,hc']
    apply sum_le_sum
    intro k hk
    obtain ⟨h0,hk'⟩ := h1 k hk
    rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hk'
  refine (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) h2

noncomputable def highRad (D : ℝ) (R Y : ℕ) :=
  (divPool R).filter fun k => k ≤ Y ∧
    D * R * Real.log R < ∑ q ∈ k.primeFactors, radCharge R q

lemma rad_light : ∃ D : ℝ, 0 < D ∧ Light (highRad D) := by
  obtain ⟨D,hD,h⟩ := rad_charge_sum
  refine ⟨D+10,by positivity,light_small_mass _ ?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with R hh hr Y hy
  let S := highRad (D+10) R Y
  have hsub (k : ℕ) (hk : k ∈ S) : Squarefree k ∧ k.primeFactors ⊆ Nat.primesLE (sizeR R) := by
    have hd := (mem_filter.mp hk).1
    obtain ⟨Y,_,n,hn,hk'⟩ := mem_divPool.mp hd
    exact ⟨hn.hs.squarefree_of_dvd hk',factor_sub hd⟩
  refine ⟨fun k hk => ⟨Nat.pos_of_ne_zero (hsub _ hk).1.ne_zero,(mem_filter.mp hk).2.1⟩,?_⟩
  let f := fun q => radCharge R q / Real.log R
  let g := fun q : ℕ => Real.exp (f q) / q
  have hg (q : ℕ) : 0 ≤ g q := by unfold g; positivity
  have hprod : ∏ q ∈ Nat.primesLE (sizeR R), (1 + g q) ≤ Real.exp (D*R) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hh)
    rw [Real.exp_sum]
    exact prod_le_prod (fun q _ => add_nonneg zero_le_one (hg q))
      (fun q _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  have hm := (subset_weight hsub g hg).trans hprod
  have hl := Real.log_pos (show (1:ℝ) < R by exact_mod_cast (show 1 < R by omega))
  apply le_of_mul_le_mul_right _ (Real.exp_pos (D*R))
  rw [one_mul,mul_right_comm,← Real.exp_add,← add_mul,add_comm (10:ℝ) D,mass,mul_sum]
  refine le_trans (sum_le_sum ?_) hm
  intro k hk
  unfold g
  rw [shifted_prod (hsub k hk).1 f,mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold f
  rw [← sum_div]
  exact Real.exp_le_exp.mpr ((le_div_iff₀ hl).mpr (mem_filter.mp hk).2.2.le)
#print axioms rad_light

end OMA.A277312
