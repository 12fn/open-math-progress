
namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem width_sq_le (n : ℕ) : (width n)^2 ≤ n := by
  cases hs : spread n with
  | none => simp [width, hs]
  | some w =>
    obtain ⟨x,y,z,hr,hxz⟩ := (spread_attains n w).mp ⟨w,hs,le_rfl⟩
    have hl : w ≤ x-z := by
      obtain ⟨v,hv,hvle⟩ := (spread_attains n (x-z)).mpr ⟨x,y,z,hr,le_rfl⟩
      rw [hs] at hv
      cases hv
      exact hvle
    have hle : w ≤ x := le_trans hl (Nat.sub_le x z)
    have hh := Nat.pow_le_pow_left hle 2
    simp only [width,hs,Option.getD_some]
    have he := hr.2.2
    omega

theorem width_power_four (t : ℕ) : width (4^t) = 2^t := by
  have h1 : width 1 = 1 := by decide +kernel
  simpa [h1] using width_scale 1 t

theorem power_four_record (t : ℕ) : 4^t ∈ recordsThrough (4^t) := by
  apply (record_iff (by positivity : 0 < 4^t)).mpr
  rw [width_power_four]
  refine ⟨by positivity, fun i hi hit => ?_⟩
  have hs := width_sq_le i
  have he : (2^t)^2 = (4:ℕ)^t := by rw [← pow_mul, Nat.mul_comm t 2, pow_mul]; norm_num
  by_contra! h
  have := Nat.pow_le_pow_left h 2
  omega

theorem infinitely_many_records : Set.Infinite {k : ℕ | k ∈ recordsThrough k} := by
  have hi : Function.Injective (fun t : ℕ => 4^t) := by
    intro a b h
    exact (Nat.pow_right_inj (by decide : 1 < (4:ℕ))).mp h
  exact (Set.infinite_range_of_injective hi).mono (by
    rintro k ⟨t,rfl⟩
    exact power_four_record t)

theorem record_does_not_always_scale :
    10 ∈ recordsThrough 10 ∧ 40 ∉ recordsThrough 40 := by decide +kernel

theorem record_four_imp_record (n : ℕ) (hn : 0 < n)
    (hr : 4*n ∈ recordsThrough (4*n)) : n ∈ recordsThrough n := by
  obtain ⟨hp,hh⟩ := (record_iff (by omega : 0 < 4*n)).mp hr
  rw [width_four] at hp
  apply (record_iff hn).mpr
  refine ⟨by omega, fun i hi hin => ?_⟩
  have h := hh (4*i) (by omega) (by omega)
  rw [width_four, width_four] at h
  omega

theorem sequence_upper_bound (n : ℕ) : a n ≤ 4^(n-1) := by
  apply Nat.nth_le_of_strictMonoOn_of_mapsTo (fun t : ℕ => 4^t)
  · intro t ht
    exact power_four_record t
  · exact (pow_right_strictMono₀ (by decide : 1 < (4:ℕ))).strictMonoOn _

theorem sequence_strictMono : StrictMono (fun i => a (i+1)) := by
  simpa [a] using Nat.nth_strictMono infinitely_many_records

end ThreeSquareSpread
