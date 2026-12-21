import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Q99
set_option autoImplicit false

-- Average total squared Pauli expectation on s sites.
def avg (u : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 100, (s.choose i : ℝ) * u i

lemma strict_choose {s m i : ℕ} (h : s < m) (hp : 0 < i) (hi : i ≤ m) :
    s.choose i < m.choose i := by
  cases m with
  | zero => omega
  | succ m =>
    cases i with
    | zero => omega
    | succ i =>
      rw [Nat.choose_succ_succ]
      exact lt_of_le_of_lt (Nat.choose_le_choose _ (by omega : s ≤ m))
        (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))

lemma pressured {u : ℕ → ℝ} (hn : ∀ i, 0 ≤ u i)
    {s m : ℕ} (h : s < m) (hm : m < 100) (ha : avg u m ≤ avg u s)
    {i : ℕ} (hi : 0 < i) (hmi : i ≤ m) : u i = 0 := by
  have le (j : ℕ) (_ : j ∈ Finset.range 100) :
      (s.choose j : ℝ)*u j ≤ (m.choose j : ℝ)*u j :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ h.le)) (hn j)
  have e : avg u s = avg u m := le_antisymm (Finset.sum_le_sum le) ha
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp e i (Finset.mem_range.mpr (by omega))
  by_contra nz
  exact (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (strict_choose h hi hmi))
    (lt_of_le_of_ne (hn i) (Ne.symm nz))).ne eq

lemma flat {u : ℕ → ℝ} (hu : u 0 = 1) {m : ℕ}
    (hz : ∀ i, 0 < i → i ≤ m → u i = 0) {s : ℕ} (hs : s ≤ m) :
    avg u s = 1 := by
  rw [avg, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [hu]
  intro i _ hi
  by_cases e : i ≤ m
  · rw [hz i (by omega) e, mul_zero]
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

lemma expand_avg {u : ℕ → ℝ} (hu : u 0 = 1) {m : ℕ}
    (hz : ∀ i, 0 < i → i ≤ m → u i = 0) {s : ℕ} (hs : m < s) (hs' : s < 100) :
    avg u s = 1 + ∑ i ∈ Finset.Ico (m+1) (s+1), (s.choose i : ℝ)*u i := by
  let f := fun i : ℕ => (s.choose i : ℝ)*u i
  have low : ∑ i ∈ Finset.range (m+1), f i = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [f, hu]
    intro i hi hn
    simp only [Finset.mem_range] at hi
    simp [f,hz i (by omega) (by omega)]
  have trunc : avg u s = ∑ i ∈ Finset.range (s+1), f i := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : s+1 ≤ 100))
    intro i _ hi
    simp only [Finset.mem_range] at hi
    simp [f,Nat.choose_eq_zero_of_lt (by omega : s < i)]
  rw [trunc, ←low]
  exact (Finset.sum_range_add_sum_Ico f (by omega : m+1 ≤ s+1)).symm

-- The three marginal identities are derived from quantum error detection in proof.md.
def Feasible (k d : ℕ) : Prop :=
  ∃ u : ℕ → ℝ, u 0 = 1 ∧ (∀ i, 0 ≤ u i) ∧
    ∀ j : ℕ, j ≤ 2 →
      (8:ℝ)^(k+2*d) * avg u (99-d+j) = 8^99 * (64^j * avg u (d-j))

theorem upper {k d : ℕ} (hd : 2 ≤ d) (hl : d ≤ 8) (hk : 99 ≤ k + 2*d) :
    ¬Feasible k d := by
  rintro ⟨u,hu,hn,heq⟩
  have he (j : ℕ) (hj : j ≤ 2) :
      (8:ℝ)^(k+2*d-99) * avg u (99-d+j) = 64^j * avg u (d-j) := by
    apply mul_left_cancel₀ (show (8:ℝ)^99 ≠ 0 by positivity)
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hk]
    exact heq j hj
  let m := 99-d
  have ml : 91 ≤ m := by unfold m; omega
  have mh : m ≤ 97 := by unfold m; omega
  have h0 := he 0 (by decide)
  simp only [Nat.add_zero, Nat.sub_zero, pow_zero, one_mul] at h0
  change (8:ℝ)^(k+2*d-99) * avg u m = avg u d at h0
  have ha : avg u m ≤ avg u d := by
    rw [←h0]
    apply le_mul_of_one_le_left
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hn i)
    exact one_le_pow₀ (by norm_num)
  have hz : ∀ i, 0 < i → i ≤ m → u i = 0 :=
    fun _ hi hj => pressured hn (by omega : d < m) (by omega) ha hi hj
  rw [flat hu hz le_rfl,flat hu hz (by omega : d ≤ m),mul_one] at h0
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  rw [h0,one_mul,pow_one,flat hu hz (by omega : d-1 ≤ m),mul_one] at h1
  rw [h0,one_mul,flat hu hz (by omega : d-2 ≤ m),mul_one] at h2
  change avg u (m+1) = _ at h1
  change avg u (m+2) = _ at h2
  rw [expand_avg hu hz (by omega) (by omega),Finset.sum_Ico_succ_top le_rfl,Finset.Ico_self,Finset.sum_empty,zero_add,
    Nat.choose_self, Nat.cast_one,one_mul] at h1
  rw [expand_avg hu hz (by omega) (by omega),Finset.sum_Ico_succ_top (by omega),
    Finset.sum_Ico_succ_top le_rfl,Finset.Ico_self,Finset.sum_empty,zero_add, Nat.choose_self,Nat.cast_one,one_mul] at h2
  have hc : (m+2).choose (m+1) = m+2 := by
    rw [←Nat.choose_symm (by omega), show m+2-(m+1) = 1 by omega, Nat.choose_one_right]
  rw [hc, Nat.cast_add, Nat.cast_ofNat,show u (m+1) = 63 by linarith] at h2
  have low : (91:ℝ) ≤ m := by exact_mod_cast ml
  linarith [hn (m+2)]

#print axioms upper
end Q99
