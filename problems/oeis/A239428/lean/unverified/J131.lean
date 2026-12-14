import J130
namespace A239428.Boundary
open OMA.S_oeis_a239428 Finset Center Point Filter
open Triple (order)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r i p H N : ℕ} {U V : ℕ → ℝ} {c : ℝ}

def value (t : ℕ) := Nat.primeCounting (intervalCount t)
def record (t : ℕ) := (range (t+1)).sup value
def Minor (U : ℕ → ℝ) := U 0 = 0 ∧ ∀ t, U (t+1)-U t ≤ q (t+1)

theorem value_zero : value 0 = 0 := by decide

theorem rise_value (t : ℕ) : value (t+1) ≤ value t + 1 := by
  have h := Nat.monotone_primeCounting (A239428.step t)
  refine h.trans ?_
  unfold value Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]
  split <;> omega

theorem value_minor : Minor (fun t => value t) := by
  refine ⟨by simp [value_zero],fun t => ?_⟩
  by_cases h : (intervalCount (t+1)).Prime
  · have ht : (value (t+1):ℝ) ≤ value t+1 := by exact_mod_cast rise_value t
    simp only [q,Edge.Q,if_pos h,Int.cast_one]
    linarith
  have ht : (value (t+1):ℝ) ≤ value t := Nat.cast_le.mpr (Local.no_gain h (A239428.step t))
  simpa [q,Edge.Q,h] using sub_nonpos.mpr ht

theorem le_record (t : ℕ) : value t ≤ record t :=
  le_sup (f:=value) (mem_range.mpr (Nat.lt_succ_self _))

theorem record_minor : Minor (fun t => record t) := by
  refine ⟨by simp [record,value_zero],fun t => ?_⟩
  have hr : record (t+1) = max (value (t+1)) (record t) := by
    rw [record,range_add_one,sup_insert]
    rfl
  dsimp only
  rw [hr,Nat.cast_max,sub_le_iff_le_add,max_le_iff]
  have he := value_minor.2 t
  have hh : (value t:ℝ) ≤ record t := Nat.cast_le.mpr (le_record t)
  constructor <;> linarith only [he,hh,q_nonneg (t+1)]

end
end A239428.Boundary
