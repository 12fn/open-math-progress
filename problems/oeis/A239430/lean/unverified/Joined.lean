import Counts
open OMA.S_oeis_a239430
namespace A239430
open Finset Nat
theorem failure_at_end {n : ℕ} (h : 2 ≤ a n) (hf : a (n+1) < 2) :
    0 < together n ∨ 0 < together (n+1) := by
  have hc := curvature n
  have hr := runs_step n
  change runs (n+1) + together (n+1) = runs n + starts n at hr
  have ha := runs_count (n+1)
  change a (n+2) = runs (n+1) + joins (n+1) at ha
  by_contra! hneg
  have hpos : 0 < a (n+1) := by omega
  have := runs_pos hpos
  omega

lemma right_pair {n : ℕ} (h : 0 < together n) :
    ∃ k m : ℕ, k+m=n ∧ 0 < k ∧ 0 < m ∧
      (intervalCount k).Prime ∧ ¬ (intervalCount (k+1)).Prime ∧
      IsSquare (intervalCount m) ∧ ¬ IsSquare (intervalCount (m+1)) := by
  have he : ∃ k ∈ range (n+1), 0 < rightAt P k ∧ 0 < rightAt S (n-k) := by
    by_contra! hf
    have hz : together n = 0 := by
      unfold together conv
      apply sum_eq_zero
      intro k hk
      rcases Nat.eq_zero_or_pos (rightAt P k) with h0|h0
      · exact mul_eq_zero_of_left h0 _
      · exact mul_eq_zero_of_right _ (Nat.eq_zero_of_le_zero (hf k hk h0))
    omega
  obtain ⟨k,hk,hp,hs⟩ := he
  rw [mem_range] at hk
  have hk' : 0 < k := by
    by_contra! hc
    rw [show k=0 by omega] at hp
    exact (by decide : ¬ 0 < rightAt P 0) hp
  refine ⟨k,n-k,by omega,hk',?_⟩
  unfold rightAt P at hp
  unfold rightAt S at hs
  split_ifs at hp hs <;> simp_all


def edgePrime (k : ℕ) : Prop :=
  ((k+1).Prime ∧ ¬ (2*k+1).Prime) ∨ (¬ (k+1).Prime ∧ (2*k+1).Prime)

lemma changes {k : ℕ} (hk : 0 < k) (h : intervalCount k ≠ intervalCount (k+1)) :
    edgePrime k := by
  have he := step k
  rw [if_neg hk.ne'] at he
  unfold edgePrime
  unfold inc at he
  split_ifs at he <;> first | omega | tauto

def edgePair (k m : ℕ) : Prop :=
  0 < k ∧ 0 < m ∧ edgePrime k ∧ edgePrime m ∧
  (intervalCount k).Prime ∧ ¬ (intervalCount (k+1)).Prime ∧
  IsSquare (intervalCount m) ∧ ¬ IsSquare (intervalCount (m+1))

theorem edge_of_together {n : ℕ} (h : 0 < together n) :
    ∃ k m, k+m = n ∧ edgePair k m := by
  obtain ⟨k,m,he,hk,hm,hp,hnp,hs,hns⟩ := right_pair h
  exact ⟨k,m,he,hk,hm,changes hk (fun h => hnp (h ▸ hp)),
    changes hm (fun h => hns (h ▸ hs)),hp,hnp,hs,hns⟩

end A239430
