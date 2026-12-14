import Moment
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem rate_num (hb : 64 ≤ B) (hj : 8 ≤ j) (hp : B^32 ≤ 2^j)
    (hk : 4 ≤ k) (hl : b < 2*(j+1)*(k+1)) (hh : H^4 ≤ 2^b) :
    H*(64*B^3)^k ≤ (2^j)^k := by
  have ha : (64*B^3)^4 ≤ 2^j := by
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hb) 4).trans
    rw [← pow_succ',← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hp
  have he : b+j*k ≤ j*k*4 := by
    nlinarith [Nat.mul_le_mul_right k hj, Nat.mul_le_mul_left j hk]
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [mul_pow,pow_right_comm (64*B^3)]
  apply (Nat.mul_le_mul hh (Nat.pow_le_pow_left ha k)).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) he

def slice (i j : ℕ) := allP (2^j) \ allP (2^i)
theorem in_slice : p ∈ slice i j ↔ p.Prime ∧ 2^i < p ∧ p ≤ 2^j := by
  simp only [slice,mem_sdiff,mem_allP]
  by_cases hp : p.Prime <;> simp [hp] <;> omega

def bad (B N j : ℕ) := (range N).filter fun n =>
  1/(B:ℝ) ≤ |drift (slice j (j+1)) n|

theorem bad_le (hb : 64 ≤ B) (hb' : b ≤ B) (hj : 8 ≤ j) (hp : B^32 ≤ 2^j)
    (hu : 8*(j+1) ≤ b) (hh : H^4 ≤ 2^b) :
    H*(bad B (2^b) j).card ≤ 64*2^b := by
  let k := b/(2*(j+1))
  have hk : 4 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 2*(j+1))).mpr (by omega)
  have hl : b < 2*(j+1)*(k+1) := Nat.lt_mul_div_succ _ (by omega)
  have h₀ : k ≤ B := (Nat.div_le_self ..).trans hb'
  have hg : Grid (2^(j+1)) (2^b) (2*k) := by
    refine ⟨by positivity,?_⟩
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have h : k*(2*(j+1)) ≤ b := Nat.div_mul_le_self _ _
      nlinarith)
  have ht : slice j (j+1) ⊆ primesTo (2^(j+1)) := by
    intro p he
    obtain ⟨h₁,h₂,h₃⟩ := in_slice.mp he
    have : 2 ≤ 2^j := Nat.le_self_pow (by omega) _
    exact mem_primesTo.mpr ⟨h₃,h₁,by omega⟩
  have hs : slice j (j+1) ⊆ Ioc (2^j) (2^(j+1)) :=
    fun _ h => mem_Ioc.mpr (in_slice.mp h).2
  have he := count_bad (T:=bad B (2^b) j) hg ht h₀ hs
    (by positivity) (by positivity) (by omega) (filter_subset ..) (fun n h => (mem_filter.mp h).2)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (64*B^3)^k)
  rw [mul_right_comm H]
  exact (Nat.mul_le_mul_right _ (rate_num hb hj hp hk hl hh)).trans he

theorem drift_next (hi : i ≤ j) (n : ℕ) :
    drift (slice i (j+1)) n = drift (slice i j) n + drift (slice j (j+1)) n := by
  have he : slice i (j+1) = slice i j ∪ slice j (j+1) := by
    ext p
    simp only [in_slice,mem_union]
    have := Nat.pow_le_pow_right (by decide : 0<2) hi
    have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ j)
    by_cases hp : p.Prime <;> simp only [hp] <;> simp <;> omega
  rw [he,drift,sum_union]
  · rfl
  · exact disjoint_left.mpr fun p hp hq => (in_slice.mp hq).2.1.not_ge (in_slice.mp hp).2.2

theorem drift_bound (hi : i ≤ j) (hv : ∀ k ∈ Ico i j, n ∉ bad B N k) (hn : n<N) :
    |drift (slice i j) n| ≤ ((j-i:ℕ):ℝ)*(1/B) := by
  induction j,hi using Nat.le_induction with
  | base => simp [drift,slice]
  | succ j hj ih =>
    have hh : |drift (slice j (j+1)) n| ≤ 1/(B:ℝ) :=
      le_of_not_ge fun h => hv j (mem_Ico.mpr ⟨hj,j.lt_succ_self⟩)
        (mem_filter.mpr ⟨mem_range.mpr hn,h⟩)
    specialize ih fun k hk => hv k (mem_Ico.mpr
      ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.trans j.lt_succ_self⟩)
    rw [drift_next hj,show j+1-i=j-i+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_add_le ..).trans (add_le_add ih hh)
end
end A262954.Typical
