import Mathlib
namespace OMA.A198014Work

/-- Number of first-pentagon positions admitted by the five-side inequalities. -/
def pentWays (a b c d : ℕ) : ℕ :=
  if c ≤ a then
    min a (min (a+b+1-d) (b+c)) - max (a-c-d) (b-d) +
      if b ≤ a+d ∧ d ≤ b ∧ a+1 ≤ b+c then 1 else 0
  else 0

theorem pentWays_zero {a b c d : ℕ} (h : a < c) : pentWays a b c d = 0 := by
  simp [pentWays, Nat.not_le.mpr h]

theorem pentWays_shell (a b d : ℕ) (ha : a ≤ b+1) (hd : d ≤ b) :
    pentWays (a+1) (b+2) (b+2) (d+2) +
      pentWays (b+1) (b+2) (d+1) (a+2) +
      pentWays (b+1) (d+1) (a+1) (b+2) +
      pentWays d (a+1) (b+1) (b+2) = a+d+3 := by
  unfold pentWays
  split_ifs <;> omega

def fiveValid (a b c d e : ℕ) : Prop :=
  a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c

instance (a b c d e : ℕ) : Decidable (fiveValid a b c d e) := by
  unfold fiveValid
  infer_instance

theorem pentWays_count (a b c d : ℕ) (hb : 0<b) (hd : 0<d) :
    pentWays a b c d =
      ((Finset.range a).filter (fun i => fiveValid (a-1-i) b c (d-1) (i+1))).card +
        if fiveValid 0 (b-1) c (d-1) a then 1 else 0 := by
  by_cases hc : c ≤ a
  · have hi : (Finset.range a).filter (fun i => fiveValid (a-1-i) b c (d-1) (i+1)) =
        Finset.Ico (max (a-c-d) (b-d)) (min a (min (a+b+1-d) (b+c))) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,fiveValid]
      trace_state
      omega
    have he : fiveValid 0 (b-1) c (d-1) a ↔
        b ≤ a+d ∧ d ≤ b ∧ a+1 ≤ b+c := by unfold fiveValid; omega
    rw [hi, Nat.card_Ico, he]
    simp [pentWays,hc]
  · have hi : (Finset.range a).filter (fun i => fiveValid (a-1-i) b c (d-1) (i+1)) = ∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false,fiveValid]
      omega
    have he : ¬ fiveValid 0 (b-1) c (d-1) a := by unfold fiveValid; omega
    simp [pentWays,hc,hi,he]


end OMA.A198014Work
