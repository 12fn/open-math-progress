import Algebra
namespace OMA.A198014Work

def markedCount (n : ℕ) : ℕ := (2*n*(n+1)^2+1)/3

def reflectedCount (n : ℕ) : ℕ :=
  match n%6 with
  | 0 => 12*(n/6)
  | 1 => 6*(n/6)+1
  | 2 => 12*(n/6)+4
  | 3 => 6*(n/6)+4
  | 4 => 12*(n/6)+7
  | _ => 6*(n/6)+6

theorem reflectedCount_even (n : ℕ) (h : n%2=0) :
    reflectedCount n = n + (n+1)/3 + (2*n)/3 := by
  have hn : n=6*(n/6)+n%6 := by omega
  have hm : n%6<6 := Nat.mod_lt _ (by decide)
  generalize hk : n/6=k at *
  generalize hj : n%6=j at *
  rw [hn] at *
  interval_cases j <;> norm_num [reflectedCount,Nat.add_assoc,Nat.mul_add_mod,Nat.mul_add_div] at * <;> omega

theorem reflectedCount_odd (n : ℕ) (h : n%2=1) :
    reflectedCount n = (n+1)/2 + (n+1)/3 + (n+3)/6 := by
  have hn : n=6*(n/6)+n%6 := by omega
  have hm : n%6<6 := Nat.mod_lt _ (by decide)
  generalize hk : n/6=k at *
  generalize hj : n%6=j at *
  rw [hn] at *
  interval_cases j <;> norm_num [reflectedCount,Nat.add_assoc,Nat.mul_add_mod,Nat.mul_add_div] at * <;> omega

/-- Candidate parameter sets for the observed reflection-axis families. -/
def ReflectionCode (n : ℕ) : Type :=
  if n%2=0 then
    (Fin (n/2) ⊕ Fin ((n+1)/3)) ⊕ (Fin (n/2) ⊕ Fin ((2*n)/3))
  else (Fin ((n+1)/2) ⊕ Fin ((n+1)/3)) ⊕ Fin ((n+3)/6)

instance (n : ℕ) : Finite (ReflectionCode n) := by
  unfold ReflectionCode
  split <;> infer_instance

theorem card_ReflectionCode (n : ℕ) : Nat.card (ReflectionCode n) = reflectedCount n := by
  unfold ReflectionCode
  split_ifs with h
  · rw [reflectedCount_even n h]
    simp only [Nat.card_sum,Nat.card_fin]
    omega
  · have ho : n%2=1 := by omega
    rw [reflectedCount_odd n ho]
    simp only [Nat.card_sum,Nat.card_fin]

theorem predicted_double (n : ℕ) : 2*predicted n = markedCount n + reflectedCount n := by
  have hn : n=6*(n/6)+n%6 := by omega
  have hm : n%6<6 := Nat.mod_lt _ (by decide)
  generalize hk : n/6=k at *
  generalize hj : n%6=j at *
  rw [hn]
  interval_cases j <;> norm_num [predicted,markedCount,reflectedCount,Nat.add_assoc,Nat.mul_add_mod,Nat.mul_add_div] <;>
    ring_nf <;> omega

end OMA.A198014Work
