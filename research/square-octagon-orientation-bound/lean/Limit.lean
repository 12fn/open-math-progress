import Pack
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp

namespace Oct
open Filter Topology
noncomputable section

def rate (m n : ℕ) := (count m n : ℝ) ^ (4 * (m:ℝ) * n)⁻¹

def rates : Set ℝ := {x | ∃ m n, 0 < m ∧ 0 < n ∧ x = rate m n}
def alpha := sSup rates

theorem bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    rate m n ≤ (435:ℝ) ^ (1/8:ℝ) := by
  have h : (count m n : ℝ)^2 ≤ (435:ℝ)^(m*n) := by
    exact_mod_cast (uniform (m := m) (n := n) (r := origin))
  have u := Real.rpow_le_rpow (by positivity) h
    (show 0 ≤ (8 * (m:ℝ) * n)⁻¹ by positivity)
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul (by positivity)] at u
  push_cast at u
  rw [show (2:ℝ) * (8 * (m:ℝ) * n)⁻¹ = (4 * (m:ℝ) * n)⁻¹ by field_simp; norm_num,
      show (m:ℝ) * n * (8 * (m:ℝ) * n)⁻¹ = 1/8 by field_simp] at u
  exact u

theorem nonempty_rates : rates.Nonempty := ⟨_,1,1,by decide,by decide,rfl⟩
theorem upper : (435:ℝ) ^ (1/8:ℝ) ∈ upperBounds rates := by
  rintro _ ⟨m,n,hm,hn,rfl⟩
  exact bound hm hn

theorem strict : alpha ≤ (435:ℝ) ^ (1/8:ℝ) ∧
    (435:ℝ) ^ (1/8:ℝ) < (21:ℝ) ^ (1/4:ℝ) := by
  refine ⟨csSup_le nonempty_rates upper, ?_⟩
  have h := Real.rpow_lt_rpow (by norm_num) (by norm_num : (435:ℝ) < 21^2)
    (by norm_num : (0:ℝ) < 1/8)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 21)] at h
  norm_num at h
  exact h

theorem blocks {a : ℕ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => (↑(m/a):ℝ) / m) atTop (𝓝 (1/(a:ℝ))) := by
  have h : Tendsto (fun m : ℕ => 1/(a:ℝ) - 1/(m:ℝ)) atTop (𝓝 (1/(a:ℝ))) := by
    simpa using (tendsto_const_nhds (x := 1/(a:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have l : (m:ℝ) ≤ (a:ℝ) * (m/a : ℕ) + a := by
      exact_mod_cast (show m ≤ a*(m/a)+a by
        have := Nat.div_add_mod m a
        have := Nat.mod_lt m ha
        omega)
    have h' : 0 < (m:ℝ) := by exact_mod_cast hm
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have l : (a:ℝ) * (m/a : ℕ) ≤ m := by exact_mod_cast Nat.mul_div_le m a
    have h' : 0 < (m:ℝ) := by exact_mod_cast hm
    field_simp
    linarith

abbrev area : Filter (ℕ × ℕ) := atTop ×ˢ atTop

theorem convergence : Tendsto (fun p : ℕ × ℕ => rate p.1 p.2) area (𝓝 alpha) := by
  have pos : ∀ᶠ p in area, 0 < p.1 ∧ 0 < p.2 :=
    (tendsto_fst.eventually (eventually_ge_atTop 1)).and
      (tendsto_snd.eventually (eventually_ge_atTop 1))
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨_,⟨a,b,ha,hb,rfl⟩,lt⟩ := exists_lt_of_lt_csSup nonempty_rates hy
    have exp : Tendsto (fun p : ℕ × ℕ =>
        (↑((p.1/a)*(p.2/b)):ℝ) * (4*(p.1:ℝ)*p.2)⁻¹) area
        (𝓝 (4*(a:ℝ)*b)⁻¹) := by
      have h : Tendsto (fun p : ℕ × ℕ =>
          ((↑(p.1/a):ℝ)/p.1) * ((↑(p.2/b):ℝ)/p.2) / 4) area
          (𝓝 (1/(a:ℝ) * (1/(b:ℝ)) / 4)) :=
        (((blocks ha).comp tendsto_fst).mul ((blocks hb).comp tendsto_snd)).div_const _
      simp only [div_eq_mul_inv, Nat.cast_mul, mul_inv_rev, one_mul] at h ⊢
      convert h using 1
      · funext p; ring
      · congr 1; ring
    have h := (tendsto_const_nhds (x := (count a b:ℝ))).rpow exp
      (.inr (by positivity))
    filter_upwards [h.eventually_const_lt lt, pos] with p hp pp
    refine lt_of_lt_of_le hp ?_
    rw [Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast pack ha hb pp.1 pp.2)
      (by positivity)
  · intro y hy
    filter_upwards [pos] with p pp
    exact lt_of_le_of_lt (le_csSup ⟨_,upper⟩ (show rate p.1 p.2 ∈ rates from
      ⟨_,_,pp.1,pp.2,rfl⟩)) hy

theorem chang_shrock :
    ∃ L : ℝ, Tendsto (fun p : ℕ × ℕ => rate p.1 p.2) area (𝓝 L) ∧
      L < (21:ℝ) ^ (1/4:ℝ) := ⟨alpha,convergence,lt_of_le_of_lt strict.1 strict.2⟩
#print axioms chang_shrock
#print axioms root_eq
end
end Oct
