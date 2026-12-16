import Hbad
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def largeSingle (ε : ℝ) (R Y m : ℕ) :=
  ((Nat.primesLE (sizeR R)).filter fun q => m*q ≤ Y ∧
    ε*R*Real.log R < Real.log ((q-1).gcd (carmichael m))).image (fun q => m*q)

lemma divPool_pos {R m : ℕ} (h : m ∈ divPool R) : 0 < m := by
  classical
  exact (mem_Icc.mp (mem_filter.mp h).1).1

lemma single_mass {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℕ in atTop, ∀ Y m, m ∈ divPool R →
      Real.exp (20*R) * mass (largeSingle ε R Y m) ≤ D*R*(1/(m:ℝ)) := by
  classical
  obtain ⟨D,hD,h⟩ := supported_tilt (show 0 ≤ 20/ε by positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [h,log_size_upper,eventually_ge_atTop 2] with R hh hu hr Y m hm
  have h0 := divPool_pos hm
  obtain ⟨Z,hz,k,hk,hd⟩ := mem_divPool.mp hm
  have h1 := hh _ (lam_pos h0) (hk.supported hu hz hd)
  have hi : Function.Injective (fun q : ℕ => m*q) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left h0 he
  unfold largeSingle mass
  rw [sum_image hi.injOn,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1/(m:ℝ)))
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun q : ℕ => m*q ≤ Y ∧ ε*R*Real.log R < Real.log ((q-1).gcd (carmichael m))) _) ?_)
  · apply sum_le_sum
    intro q hq
    have hl := Real.log_pos (show (1:ℝ) < R by exact_mod_cast (show 1 < R by omega))
    have ht : Real.exp (20*R) ≤ tilt (20/ε/Real.log R) ((q-1).gcd (carmichael m)) := by
      apply Real.exp_le_exp.mpr
      have hx := (mem_filter.mp hq).2.2
      field_simp
      linarith only [hx]
    rw [Nat.cast_mul,mul_one_div,div_mul_div_comm,mul_one,mul_comm (q:ℝ)]
    exact div_le_div_of_nonneg_right ht (by positivity)
  · intro q _ _
    unfold tilt
    positivity

lemma single_light {ε : ℝ} (hε : 0 < ε) :
    Light fun R Y => (divPool R).biUnion (largeSingle ε R Y) := by
  classical
  obtain ⟨D,hD,h⟩ := single_mass hε
  apply light_small_mass
  filter_upwards [h,light_factor (show 0 < 2*D by positivity),
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with R hh hf hx hr Y _
  constructor
  · intro k hk
    obtain ⟨m,hm,hk⟩ := mem_biUnion.mp hk
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    exact ⟨Nat.mul_pos (divPool_pos hm) (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.pos,
      (mem_filter.mp hq).2.1⟩
  · have hmass : mass (divPool R) ≤ 1 + Real.log (sizeR R) := by
      refine (mass_mono (filter_subset _ _)).trans ?_
      simpa only [mass,one_div] using inv_interval (sizeR R)
    have hl : 1 ≤ Real.log (sizeR R) := hx
    have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
    have hb : D*R*mass (divPool R) ≤ Real.exp (10*R) := by
      refine le_trans ?_ hf
      have h1 : (R:ℝ) ≤ (R:ℝ)^2 := by nlinarith
      have h2 : mass (divPool R) ≤ 2*Real.log (sizeR R) := by linarith
      linarith only [mul_le_mul (mul_le_mul_of_nonneg_left h1 hD.le) h2 (mass_nonneg _)
        (by positivity : 0 ≤ D*(R:ℝ)^2)]
    apply le_of_mul_le_mul_left _ (Real.exp_pos (10*R))
    rw [mul_one,← mul_assoc,← Real.exp_add,show 10*(R:ℝ)+10*R = 20*R by ring]
    refine le_trans (mul_le_mul_of_nonneg_left (mass_biUnion_le _ _) (Real.exp_pos _).le)
      (le_trans ?_ hb)
    conv_rhs => unfold mass; rw [mul_sum]
    rw [mul_sum]
    exact sum_le_sum fun m hm => hh Y m hm
#print axioms single_light

end OMA.A277312
