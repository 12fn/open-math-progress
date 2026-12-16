import ElimG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def rayRate (r : Multiset ℕ) (B : ℝ) (i : ℕ) :=
  (sigPolyVal r (i+1) : ℝ)*B^(i+2)

lemma val_pos (s : Multiset ℕ) (i : ℕ) : 0 < (sigPolyVal s (i+1) : ℝ) := by
  exact_mod_cast sigPolyVal_pos (by omega : 1 ≤ i+1)

lemma rayRate_pos (s : Multiset ℕ) {B : ℝ} (hB : 0 < B) (i : ℕ) :
    0 < rayRate s B i := mul_pos (val_pos _ _) (by positivity)

lemma rayRate_mono (s : Multiset ℕ) {A B : ℝ} (hA : 0 < A) (h : A ≤ B) (i : ℕ) :
    rayRate s A i ≤ rayRate s B i :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le h _) (by positivity)

lemma rayRate_sum (r : Multiset ℕ) {B : ℝ} (hb : 0 ≤ B) (h1 : B < 1) :
    Summable (rayRate r B) := by
  have hh := (summable_nat_add_iff 1).mpr (summable_sigPolyVal_norm r hb h1)
  unfold rayRate
  simpa only [pow_succ B (_+1),mul_assoc] using hh.mul_right B

def level (r : Multiset ℕ) (i : ℕ) :=
  ((sigPolyVal r (i+1) : ℝ)⁻¹) ^ (((i+2:ℕ):ℝ)⁻¹)

lemma level_pos (s : Multiset ℕ) (i : ℕ) : 0 < level s i :=
  Real.rpow_pos_of_pos (inv_pos.mpr (val_pos s i)) _

lemma level_eq (s : Multiset ℕ) (i : ℕ) : rayRate s (level s i) i = 1 := by
  rw [rayRate,level,Real.rpow_inv_natCast_pow (by positivity) (by omega),
    mul_inv_cancel₀ (val_pos s i).ne']

structure Peak (r : Multiset ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  lt : B < 1
  top : ∀ i, rayRate r B i ≤ 1
  attains : ∃ i, rayRate r B i = 1

lemma peak_exists {s : Multiset ℕ} (hs : ∀ i ∈ s, 1 ≤ i) (hn : s ≠ 0) :
    ∃ B, Peak s B := by
  have hl : level s 1 < 1 := by
    by_contra! he
    have hh := rayRate_mono s zero_lt_one he 1
    rw [level_eq,rayRate,one_pow,mul_one] at hh
    have hx : 2 ≤ (sigPolyVal s 2 : ℝ) := by exact_mod_cast sigPolyVal_two_ge hs hn
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((rayRate_sum s (level_pos s 1).le hl).tendsto_atTop_zero
    |>.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨m,hm,hmin⟩ := (Finset.range (N+2)).exists_min_image (level s)
    (by simp)
  have hle := hmin 1 (Finset.mem_range.mpr (by omega))
  refine ⟨_,level_pos s m,hle.trans_lt hl,?_,m,level_eq s m⟩
  intro i
  by_cases hi : i < N+2
  · exact (rayRate_mono s (level_pos _ _) (hmin i (Finset.mem_range.mpr hi)) _).trans
      (level_eq s i).le
  exact (rayRate_mono s (level_pos _ _) hle i).trans (hN i (by omega)).le

lemma growth_limit (s : Multiset ℕ) : Tendsto (growth s) atTop (𝓝 1) := by
  induction s using Multiset.induction_on with
  | empty => rw [show growth 0 = fun _ => 1 by ext; simp [growth]]; exact tendsto_const_nhds
  | cons a s ih =>
    have hh := tendsto_natCast_atTop_atTop (R := ℝ)
    have hv := (tendsto_const_nhds (x := (a:ℝ))).div_atTop hh
    simpa only [add_zero,one_mul,show growth (a ::ₘ s) =
      fun i => (1+(a:ℝ)/i)*growth s i from funext (growth_cons a · s)] using
      ((tendsto_const_nhds (x := (1:ℝ))).add hv).mul ih

lemma rayRate_drop (s : Multiset ℕ) {B : ℝ} (hb : 0 < B) (hu : B < 1) :
    ∀ᶠ i in atTop, rayRate s B (i+1) < rayRate s B i := by
  have he := ((growth_limit s).mul_const B)
  rw [one_mul] at he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hu))
  filter_upwards [eventually_ge_atTop N] with i hi
  rw [rayRate,rayRate,growth_step _ _ (by omega),show i+1+2=i+2+1 by omega,pow_succ B (i+2)]
  have hh := mul_lt_of_lt_one_right (rayRate_pos s hb i) (hN (i+1) (by omega))
  unfold rayRate at hh
  linarith

end
end Granvik
