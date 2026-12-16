import D14
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem back_succ {x : ℕ} (hx : (intervalCount (x+1)).Prime) :
    back (x+1)=back x+1 := by
  have hl : back x < back (x+1) := by
    apply depth.mp
    intro i hi
    cases i with
    | zero => simpa
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact (depth.mpr (show i < back x by omega)) i le_rfl
  have hu := Nat.find_spec (previous_gap x)
  by_contra! he
  have hh := depth.mpr (show back x+1 < back (x+1) by omega) (back x+1) le_rfl
  rw [Nat.succ_sub_succ_eq_sub] at hh
  exact hu hh

theorem before_iff {x : ℕ} (hx : (intervalCount x).Prime) :
    (intervalCount (x-1)).Prime ↔ 1 < back x := by
  rw [← depth]
  constructor
  · intro h i hi
    interval_cases i <;> assumption
  · exact fun h => h 1 le_rfl

theorem next_iff {n x : ℕ} (hx : x ∈ ordered n) :
    x+1 ∈ ordered n ↔ ¬endsAt x ∧ 1 < back (n-x) := by
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  rw [mem_ordered,← Nat.sub_sub,← before_iff h₂]
  simp [endsAt,h₁]

theorem prior_iff {n x : ℕ} (hx : x ∈ ordered n) :
    x-1 ∈ ordered n ↔ ¬endsAt (n-x) ∧ 1 < back x := by
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  have := pos_of_good h₁
  have := pos_of_good h₂
  rw [mem_ordered,show n-(x-1) = n-x+1 by omega,← before_iff h₁]
  simp [endsAt,h₂,and_comm]

def predSet (n : ℕ) := (ordered n).filter fun x => x-1 ∈ ordered n
def succSet (n : ℕ) := (ordered n).filter fun x => x+1 ∈ ordered n
def tails (n : ℕ) := (ordered n).filter fun x => x+1 ∉ ordered n

theorem pred_eq (n : ℕ) : predSet n = (succSet n).image (·+1) := by
  ext x
  simp only [predSet,succSet,mem_image,mem_filter]
  constructor
  · rintro ⟨h₁,h₂⟩
    have := pos_of_good (mem_ordered.mp h₁).1
    exact ⟨x-1,⟨h₂,by rwa [Nat.sub_add_cancel (by omega)]⟩,by omega⟩
  · rintro ⟨x,⟨h₁,h₂⟩,rfl⟩
    exact ⟨h₂,by simpa⟩

end A239428.Runs
