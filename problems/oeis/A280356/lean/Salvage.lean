import Mathlib
namespace OMA.S_oeis_a280356

/-- The condition in the name of A280356 on a tuple, for a given n. -/
def P (n : ℕ) (x y z k : ℕ) : Prop :=
  0 < k ∧ x ^ 4 + y ^ 3 + z ^ 2 + 2 ^ k = n

/-- A280356: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

def reps (n : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

theorem reps_finite (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic (n, n, n, n)).subset
  rintro ⟨x,y,z,k⟩ ⟨_, h⟩
  change x ^ 4 + y ^ 3 + z ^ 2 + 2 ^ k = n at h
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ k ≤ n
  have hx : x ≤ x ^ 4 := Nat.le_self_pow (by decide) x
  have hy : y ≤ y ^ 3 := Nat.le_self_pow (by decide) y
  have hz : z ≤ z ^ 2 := Nat.le_self_pow (by decide) z
  have hk := k.lt_two_pow_self
  omega

theorem a_pos_iff (n : ℕ) :
    0 < a n ↔ ∃ x y z k : ℕ, 0 < k ∧ x ^ 4 + y ^ 3 + z ^ 2 + 2 ^ k = n := by
  change 0 < (reps n).ncard ↔ _
  rw [Set.ncard_pos (reps_finite n)]
  constructor
  · rintro ⟨⟨x,y,z,k⟩, h⟩
    exact ⟨x,y,z,k,h⟩
  · rintro ⟨x,y,z,k,h⟩
    exact ⟨(x,y,z,k),h⟩

def Target : Prop := ∀ n : ℕ, 0 < n → ((1 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({2, 23, 1135, 6415, 6471} : Finset ℕ)))

/-- First assertion of Conjecture 6.1(i), New conjectures on representations
of integers (I), Zhi-Wei Sun (2017). -/
theorem target_implies_sun (h : Target) :
    ∀ n : ℕ, 1 < n → ∃ x y z k : ℕ,
      0 < k ∧ x ^ 4 + y ^ 3 + z ^ 2 + 2 ^ k = n := by
  intro n hn
  exact (a_pos_iff n).mp ((h n (by omega)).1 hn)


theorem a_at_one : a 1 = 0 := by
  by_contra h
  obtain ⟨x,y,z,k,hk,he⟩ := (a_pos_iff 1).mp (Nat.pos_of_ne_zero h)
  have := k.lt_two_pow_self
  omega

theorem listed_pos {n : ℕ} (h : n ∈ ({2,23,1135,6415,6471} : Finset ℕ)) :
    0 < a n := by
  apply (a_pos_iff n).mpr
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,0,0,1,by decide⟩
  · exact ⟨2,1,2,1,by decide⟩
  · exact ⟨0,7,28,3,by decide⟩
  · exact ⟨1,13,11,12,by decide⟩
  · exact ⟨1,13,57,10,by decide⟩


theorem target_iff_two :
    Target ↔ ∀ n : ℕ, 1 < n → n ∉ ({2,23,1135,6415,6471} : Finset ℕ) →
      ∃ u v, u ∈ reps n ∧ v ∈ reps n ∧ u ≠ v := by
  constructor
  · intro h n hn hout
    obtain ⟨hpos, hsing⟩ := h n (by omega)
    apply (Set.one_lt_ncard_iff (reps_finite n)).mp
    change 1 < a n
    have := hpos hn
    have hne := mt hsing hout
    omega
  · intro h n hn
    by_cases he : n ∈ ({2,23,1135,6415,6471} : Finset ℕ)
    · exact ⟨fun _ => listed_pos he, fun _ => he⟩
    by_cases h1 : 1 < n
    · have ha : 1 < a n := (Set.one_lt_ncard_iff (reps_finite n)).mpr (h n h1 he)
      exact ⟨fun _ => by omega, fun impossible => by omega⟩
    · have hn1 : n = 1 := by omega
      subst n
      simp [a_at_one]

end OMA.S_oeis_a280356

