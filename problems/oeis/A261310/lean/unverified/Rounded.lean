import ExactGap
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word

def Grid (L E M : ℕ) (y : ℕ → ℕ) (s : ℕ) : Prop :=
  L*y s ≤ M*s+E ∧ M*s ≤ L*y s+E

variable {c L E M r m : ℕ} {y : ℕ → ℕ} {u l : List ℕ}

theorem round_sum (h : Word c u) (ha : ∀ s ∈ u, Grid L E M y s) :
    L * (u.map y).sum ≤ M * distance u + u.length * E + M * u.length ∧
    M * distance u + M * u.length ≤ L * (u.map y).sum + u.length * E := by
  induction h with
  | nil => simp
  | @link c r u hr hc hd hp ht ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun s hs => ha s (List.mem_cons_of_mem _ hs))
    obtain ⟨h₃,h₄⟩ := ha r (by simp)
    rw [List.length_cons,distance_cons,List.map_cons,List.sum_cons,
      Nat.mul_add,Nat.succ_mul,Nat.mul_add M,Nat.mul_succ,
      Nat.mul_sub]
    have := Nat.le_mul_of_pos_right M (show 0 < r by omega)
    omega

theorem round_exact (h : Word c u) (ha : ∀ s ∈ u, Grid L E M y s)
    (hr : Grid L E M y r) (he : distance u = m*r)
    (hb : (u.length+m)*E+M*u.length < L) : (u.map y).sum = m*y r := by
  obtain ⟨h₁,h₂⟩ := h.round_sum ha
  rw [he,mul_left_comm M m] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left m hr.1
  have h₄ := Nat.mul_le_mul_left m hr.2
  rw [mul_add,mul_left_comm m L] at h₃ h₄
  rw [add_mul] at hb
  by_contra hn
  rcases lt_or_gt_of_ne hn with hu|hu
  · have hv := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hu)
    rw [Nat.mul_succ] at hv
    omega
  · have hv := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hu)
    rw [Nat.mul_succ] at hv
    omega


theorem slope_sum (h : Word c u) (hy : ∀ s ∈ u, y r*s ≤ y s*r) :
    y r * (distance u + u.length) ≤ (u.map y).sum*r := by
  induction h with
  | nil => simp
  | @link c t u ht hc hd hp hh ih =>
    have hv := ih (fun s hs => hy s (List.mem_cons_of_mem _ hs))
    have hu := hy t (by simp)
    rw [distance_cons,List.length_cons,List.map_cons,List.sum_cons,
      show t-1+distance u+(u.length+1)=t+(distance u+u.length) by omega,
      mul_add,add_mul]
    exact Nat.add_le_add hu hv

theorem grid_cost (h : Word c u) (hu : u ≠ []) (ha : ∀ s ∈ u, Grid L E M y s)
    (hr : Grid L E M y r) (hp : 0 < y r) (hy : ∀ s ∈ u, y r*s ≤ y s*r)
    (he : distance u = m*r) : L ≤ (u.length+m)*E+M*u.length := by
  by_contra! hb
  have hs := h.slope_sum hy
  have hn : 0 < u.length := List.length_pos_iff.mpr hu
  rw [h.round_exact ha hr he hb,he,mul_add,mul_left_comm (y r) m,mul_assoc m] at hs
  have := Nat.mul_pos hp hn
  omega

theorem between (h : Word c (r::(u++r::l))) : r ∣ distance (r::u) := by
  have ht : Word c ((r::u)++(r::l)) := h
  obtain ⟨ha,hb⟩ := ht.split
  have h₁ : Word c [r] := (show Word c ([r]++u) from ha).split.1
  have h₂ : Word (c+10*distance (r::u)) [r] :=
    (show Word (c+10*distance (r::u)) ([r]++l) from hb).split.1
  exact h₁.divides h₂ r (by simp)


theorem distance_cap {A : ℕ} (hu : ∀ s ∈ u, s ≤ A) : distance u ≤ u.length * A := by
  induction u with
  | nil => simp
  | cons t u ih =>
    have := ih (fun s hs => hu _ (List.mem_cons_of_mem _ hs))
    have := hu t (by simp)
    rw [distance_cons,List.length_cons,Nat.succ_mul];omega

theorem grid_spacing {A N : ℕ} (h : Word c (r::(u++r::l)))
    (ha : ∀ s ∈ r::u, Grid L E M y s) (hp : 0 < y r)
    (hy : ∀ s ∈ r::u, y r*s ≤ y s*r)
    (hu : ∀ s ∈ r::u, s ≤ A*r) (hn : (r::u).length ≤ N) :
    L ≤ (N+N*A)*E+M*N := by
  obtain ⟨m,he⟩ := h.between
  rw [mul_comm] at he
  have ht : Word c (r::u) := (show Word c ((r::u)++r::l) from h).split.1
  have hc := ht.grid_cost (by simp) ha (ha r (by simp)) hp hy he
  have hs := distance_cap hu
  rw [he,←mul_assoc] at hs
  have hr : 0 < r := by cases ht;omega
  have hm := Nat.le_of_mul_le_mul_right hs hr
  exact hc.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.add_le_add hn (hm.trans (Nat.mul_le_mul_right A hn)))) (Nat.mul_le_mul_left M hn))

end ZeroSpacing.Word
