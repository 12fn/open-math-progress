import Axis

namespace A282161
open OMA.S_oeis_a282161

def seeds : Finset ℕ := {1,23,28,79,119,191,223,263,463,703,860,1052}

def GoalAt (n : ℕ) : Prop :=
  0 < a n ∧ (a n = 1 → ∃ k m : ℕ, m ∈ seeds ∧ n=16^k*m)

lemma seed_pos {n : ℕ} (h : n ∈ seeds) : 0 < a n := by
  apply (Set.ncard_pos (finite_reps n)).mpr
  simp only [seeds, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(0,0,0,1),by decide,⟨0,by decide⟩,⟨0,by decide⟩,by decide⟩
  · exact ⟨(1,3,2,3),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(1,1,1,5),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(1,5,2,7),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(1,9,1,6),by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · exact ⟨(9,5,7,6),by decide,⟨3,by decide⟩,⟨117,by decide⟩,by decide⟩
  · exact ⟨(1,13,7,2),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(9,13,2,3),by decide,⟨3,by decide⟩,⟨117,by decide⟩,by decide⟩
  · exact ⟨(1,19,10,1),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(1,13,7,22),by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · exact ⟨(4,18,18,14),by decide,⟨2,by decide⟩,⟨102,by decide⟩,by decide⟩
  · exact ⟨(4,30,6,10),by decide,⟨2,by decide⟩,⟨102,by decide⟩,by decide⟩

lemma seed_goal {n : ℕ} (h : n ∈ seeds) : GoalAt n :=
  ⟨seed_pos h,fun _ => ⟨0,n,h,by simp⟩⟩

lemma scale_goal {n : ℕ} (h : GoalAt n) : GoalAt (16*n) := by
  unfold GoalAt
  rw [count_scale]
  refine ⟨h.1,?_⟩
  intro he
  obtain ⟨k,m,hm,em⟩ := h.2 he
  exact ⟨k+1,m,hm,by rw [em,pow_succ]; ring⟩

lemma easy_goal {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (he : ¬Hard n) : GoalAt n := by
  obtain ⟨pos,one⟩ := easy hn hd he
  exact ⟨pos,fun h => ⟨0,1,by decide,by simp [one h]⟩⟩

lemma finite_codes {n : ℕ} (hn : Hard n) : (codes n).Finite := by
  apply ((finite_reps n).image encode).subset
  intro c hc
  exact encode_surj hc

def Coverage : Prop := ∀ n : ℕ, Hard n → n ∉ seeds →
  ∃ c ∈ codes n, ∃ c' ∈ codes n, c ≠ c'

theorem equivalence : (∀ n : ℕ, 0 < n → GoalAt n) ↔ Coverage := by
  constructor
  · intro h n hh hn
    have hpos : 0 < n := by unfold Hard at hh; omega
    obtain ⟨pos,one⟩ := h n hpos
    apply (Set.one_lt_ncard (finite_codes hh)).mp
    rw [← count_codes hh]
    by_contra! hle
    obtain ⟨k,m,hm,rfl⟩ := one (by omega)
    cases k with
    | zero => simpa using hn (by simpa using hm)
    | succ k => rw [pow_succ', mul_assoc] at hh; unfold Hard at hh; omega
  · intro hc n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hd : 16 ∣ n
      · obtain ⟨m,rfl⟩ := hd
        exact scale_goal (ih m (by omega) (by omega))
      by_cases hs : n ∈ seeds
      · exact seed_goal hs
      by_cases hh : Hard n
      · have h2 := (Set.one_lt_ncard (finite_codes hh)).mpr (hc n hh hs)
        rw [← count_codes hh] at h2
        exact ⟨by omega,fun he => (by omega : False).elim⟩
      exact easy_goal hn hd hh
end A282161
