import Scratch

open scoped BigOperators

namespace FourPositiveCubes

theorem sum_affine_cube {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (t : ℝ) :
    (∑ i, (u i*t+v i)^3) = t^3 * (∑ i, u i^3) +
      3*t^2 * (∑ i, u i^2*v i) + 3*t * (∑ i, u i*v i^2) +
      (∑ i, v i^3) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem affine_moments {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (m r : ℝ)
    (h : ∀ t : ℝ, (m*t+r)^3 = ∑ i, (u i*t+v i)^3) :
    (∑ i, u i^3) = m^3 ∧ (∑ i, u i^2*v i) = m^2*r ∧
      (∑ i, u i*v i^2) = m*r^2 ∧ (∑ i, v i^3) = r^3 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h (-1)
  simp only [sum_affine_cube] at h0 h1 h2 h3
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem affine_nonnegative_rigidity {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (m r : ℝ) (hm : 0 < m)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i = 0 → 0 ≤ v i)
    (h : ∀ t : ℝ, (m*t+r)^3 = ∑ i, (u i*t+v i)^3) :
    ∀ i, m*v i = r*u i := by
  obtain ⟨h0,h1,h2,h3⟩ := affine_moments u v m r h
  have hz : ∑ i, u i * (m * v i - r * u i) ^ 2 = 0 := by
    calc
      _ = m ^ 2 * (∑ i, u i * v i ^ 2) -
          2 * m * r * (∑ i, u i ^ 2 * v i) + r ^ 2 * (∑ i, u i ^ 3) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [h0, h1, h2]; ring
  have hn : ∀ i ∈ Finset.univ, 0 ≤ u i * (m * v i - r * u i) ^ 2 := by
    intro i _
    exact mul_nonneg (hu i) (sq_nonneg _)
  have heq (i : ι) (hp : 0 < u i) : m*v i = r*u i := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i)
    have hs : (m*v i-r*u i)^2=0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt hp)
    nlinarith [sq_nonneg (m*v i-r*u i)]
  have hn' : ∀ i ∈ Finset.univ, 0 ≤ (m*v i)^3-(r*u i)^3 := by
    intro i _
    rcases (hu i).eq_or_lt with hi | hi
    · have vi := hv i hi.symm
      simp only [← hi, mul_zero, zero_pow (by decide : 3 ≠ 0), sub_zero]
      positivity
    · rw [heq i hi]; simp
  have hz' : ∑ i, ((m*v i)^3-(r*u i)^3) = 0 := by
    simp_rw [mul_pow]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h0]
    ring
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn').mp hz' i (Finset.mem_univ i)
  exact (Odd.pow_inj (by decide : Odd 3)).mp (sub_eq_zero.mp hi)

theorem no_primitive_affine_family (u v : Fin 4 → ℕ) (m r : ℕ)
    (hm : 0 < m) (hcop : m.Coprime r) (hu : ∀ i, 0 < u i) :
    ¬ (∀ t : ℝ, ((m : ℝ)*t+r)^3 = ∑ i, ((u i : ℝ)*t+v i)^3) := by
  intro h
  obtain ⟨h0,h1,h2,_⟩ := affine_moments (fun i => (u i : ℝ))
    (fun i => (v i : ℝ)) (m : ℝ) (r : ℝ) h
  have heq := affine_rigidity (fun i => (u i : ℝ)) (fun i => (v i : ℝ))
    (m : ℝ) (r : ℝ) (fun i => by exact_mod_cast hu i) h0 h1 h2
  have hd (i : Fin 4) : m ∣ u i := by
    have hi : m*v i=r*u i := by exact_mod_cast heq i
    apply hcop.dvd_of_dvd_mul_left
    rw [← hi]
    exact dvd_mul_right m (v i)
  have hl (i : Fin 4) : m^3 ≤ u i^3 := Nat.pow_le_pow_left (Nat.le_of_dvd (hu i) (hd i)) 3
  have hs : ∑ i, u i^3=m^3 := by exact_mod_cast h0
  simp only [Fin.sum_univ_four] at hs
  have hm3 : 0 < m^3 := pow_pos hm _
  have hzero := hl 0
  have hone := hl 1
  omega


theorem no_primitive_nonnegative_affine (u v : Fin 4 → ℕ) (m r : ℕ)
    (hm : 0 < m) (hcop : m.Coprime r) (T : ℝ)
    (hpos : ∀ i, 0<(u i : ℝ)*T+v i) :
    ¬ (∀ t : ℝ, ((m : ℝ)*t+r)^3 = ∑ i, ((u i : ℝ)*t+v i)^3) := by
  intro h
  have he := affine_nonnegative_rigidity (fun i => (u i : ℝ))
    (fun i => (v i : ℝ)) m r (by exact_mod_cast hm)
    (fun i => by positivity) (fun i _ => by positivity) h
  have hu : ∀ i, 0<u i := by
    intro i
    by_contra hn
    have hz : u i=0 := by omega
    have hv : v i=0 := by
      have hh := he i
      simp only [hz, Nat.cast_zero, mul_zero] at hh
      have hm' : (m : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hm)
      have hh' := (mul_eq_zero.mp hh).resolve_left hm'
      exact_mod_cast hh'
    have hh := hpos i
    simp [hz,hv] at hh
  exact no_primitive_affine_family u v m r hm hcop hu h

end FourPositiveCubes
