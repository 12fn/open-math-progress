import R106
namespace A239428.Scale
open Finset Triple

def shell (n i : ℕ) := Ico (n+1-2^(i+1)) (n+1-2^i)

theorem mem_shell {n i m : ℕ} : m ∈ shell n i ↔ m+2^i ≤ n ∧ n < m+2*2^i := by
  rw [shell,mem_Ico,pow_succ]
  omega

theorem shell_size (n i : ℕ) : (shell n i).card ≤ 2^i := by
  rw [shell,Nat.card_Ico,pow_succ]
  omega

theorem split (n i : ℕ) :
    (F n (i+1):ℝ) = (∑ m ∈ shell n i, count m) + F n i := by
  have hd : Disjoint (shell n i) (Icc (n+1-2^i) n) := by
    simp only [disjoint_left,mem_shell,mem_Icc]
    intros
    omega
  have h : Icc (n+1-2^(i+1)) n = shell n i ∪ Icc (n+1-2^i) n := by
    ext m
    rw [mem_union,mem_shell,mem_Icc,mem_Icc,pow_succ]
    omega
  unfold F count
  rw [h,sum_union hd,Nat.cast_add,Nat.cast_sum]

theorem shift_le (n i : ℕ) :
    (∑ m ∈ shell n i, count (m+2^i)) ≤ (F n i:ℝ) := by
  have he : (shell n i).image (fun m => m+2^i) ⊆ Icc (n+1-2^i) n := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    have := mem_shell.mp hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hinj : Set.InjOn (fun m => m+2^i) ↑(shell n i) := fun _ _ _ _ h => Nat.add_right_cancel h
  rw [← sum_image (f := count) hinj]
  unfold F count
  rw [Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)

end A239428.Scale
