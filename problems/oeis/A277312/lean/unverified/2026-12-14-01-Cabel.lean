import Csupply
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def toBlock (r : ℕ) :=
  (Nat.primesLE (sizeR r)).filter (fun p => scale p ≤ r)

lemma toBlock_mem {r p : ℕ} : p ∈ toBlock r ↔ p.Prime ∧ scale p ≤ r := by
  constructor
  · intro h
    obtain ⟨hp,hs⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primesLE.mp hp).2,hs⟩
  · rintro ⟨hp,hs⟩
    have h := (scale_le p).trans (size_mono hs)
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,hs⟩

lemma toBlock_mass :
    ∀ᶠ r : ℕ in atTop, (r:ℝ) ≤ mass (toBlock r) ∧ mass (toBlock r) ≤ 6*r := by
  filter_upwards [oddBlock_large 0,prime_mass_scale,eventually_ge_atTop 7] with r ho hu hr
  constructor
  · refine le_trans (by linarith : (r:ℝ) ≤ mass (oddBlock r)) (mass_mono ?_)
    intro p hp
    obtain ⟨hpr,_,hs⟩ := oddBlock_mem (by omega) hp
    exact toBlock_mem.mpr ⟨hpr,hs⟩
  · refine (mass_mono (filter_subset _ _)).trans (hu.trans ?_)
    linarith [show (7:ℝ) ≤ r by exact_mod_cast hr]

noncomputable def sector (n T : ℕ) := toBlock T \ toBlock n

lemma sector_slice {n r T : ℕ} (hr : n ≤ r) (ht : r+1 ≤ T) :
    mass (sliceAt (sector n T) (r+1)) + mass (toBlock r) = mass (toBlock (r+1)) := by
  have he : sliceAt (sector n T) (r+1) = toBlock (r+1) \ toBlock r := by
    ext p
    simp only [sliceAt,sector,mem_filter,Finset.mem_sdiff,toBlock_mem]
    grind
  rw [he]
  apply sum_sdiff
  intro p hp
  obtain ⟨hpr,hs⟩ := toBlock_mem.mp hp
  exact toBlock_mem.mpr ⟨hpr,by omega⟩

lemma mass_step_log {r : ℕ} (hr : 1 ≤ r) {a b c : ℝ} (he : b + a = c) (ha : (r:ℝ) ≤ a) :
    Real.log (r+1:ℕ) + 2 * c / (r+1:ℕ) ≤ Real.log r + 2*a/r + 2 * (b / (r+1:ℕ)) := by
  have hp : (1:ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  have h := Real.log_le_sub_one_of_pos (show 0 < ((r:ℝ)+1)/r by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have hh : ((r:ℝ)+1)/r - 1 + 2 * c / ((r:ℝ)+1) ≤ 2*a/r + 2 * (b / ((r:ℝ)+1)) := by
    subst c
    field_simp
    linarith
  linarith

lemma sector_lower {n T : ℕ} (hn : 1 ≤ n) (ht : n ≤ T)
    (hm : ∀ r ≥ n, (r:ℝ) ≤ mass (toBlock r) ∧ mass (toBlock r) ≤ 6*r) :
    Real.log T + 2 * mass (toBlock T) / T ≤ Real.log n + 12 + 2 * supply (sector n T) n T := by
  have aux (r : ℕ) (hr : n ≤ r) (hr' : r ≤ T) :
      Real.log r + 2 * mass (toBlock r) / r ≤ Real.log n + 12 + 2 * supply (sector n T) n r := by
    induction r,hr using Nat.le_induction with
    | base =>
      have h : 2 * mass (toBlock n) / n ≤ 12 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [(hm n le_rfl).2]
      simpa [supply] using add_le_add (le_refl (Real.log n)) h
    | succ r hr ih =>
      have h := mass_step_log (by omega) (sector_slice hr hr') (hm r hr).1
      unfold supply at *
      rw [sum_Icc_succ_top (by omega)]
      linarith [ih (by omega)]
  exact aux _ ht le_rfl
#print axioms sector_lower
