import OMAStatements.S_oeis_a234429

open OMA.S_oeis_a234429

namespace A234429

def allowed (s : ℕ) : Prop := s=9 ∨ (4 ≤ s ∧ s%3=1)
instance (s : ℕ) : Decidable (allowed s) := by unfold allowed; infer_instance

lemma digitSum_pos (n : ℕ) (hn : 0<n) : 0<digitSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he : digitSum n = n%10+digitSum (n/10) := by
      simp [digitSum, Nat.digits_def' (by decide : 1<10) hn]
    by_cases hz : n/10=0
    · omega
    · have := ih (n/10) (Nat.div_lt_self hn (by decide)) (by omega)
      omega

lemma prime_square_allowed (s : ℕ) (h : IsTerm s) : allowed s := by
  obtain ⟨p,hp,rfl⟩ := h
  by_cases hsmall : p ≤ 5
  · interval_cases p <;> first | decide | norm_num at hp
  right
  have ht : p.Coprime 10 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    rw [show 10=2*5 by decide] at hd
    rcases hp.dvd_mul.mp hd with h | h <;> have := Nat.le_of_dvd (by decide) h <;> omega)
  have hlast : p^2%10≠0 := by
    intro hz
    have hd := Nat.dvd_of_mod_eq_zero hz
    have he := (ht.pow_left 2).gcd_eq_one
    rw [Nat.gcd_eq_right hd] at he
    contradiction
  have hpp : 0<p^2 := pow_pos hp.pos _
  have hsep : digitSum (p^2) = p^2%10+digitSum (p^2/10) := by
    simp [digitSum, Nat.digits_def' (by decide : 1<10) hpp]
  have hbig : 10 ≤ p^2 := by nlinarith
  have htail := digitSum_pos (p^2/10) (by omega)
  have h3 : p%3≠0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hrest : p%3=1 ∨ p%3=2 := by omega
  have hm : digitSum (p^2)%3=1 := by
    have he := (Nat.modEq_three_digits_sum (p^2)).symm
    change digitSum (p^2)%3 = p^2%3 at he
    rw [he,Nat.pow_mod]
    rcases hrest with h | h <;> rw [h]
  exact ⟨by omega,hm⟩

lemma local_iff (M : ℕ) (hc : ∀ s : ℕ, 10 ≤ s → s ≤ M → s%3=1 → IsTerm s)
    {s : ℕ} (hs : s≤M) : IsTerm s ↔ allowed s := by
  refine ⟨prime_square_allowed s,?_⟩
  rintro (rfl | ⟨h4,hm⟩)
  · exact ⟨3,by decide,by decide⟩
  · by_cases hl : 10 ≤ s
    · exact hc s hl hs hm
    · have : s=4 ∨ s=7 := by omega
      rcases this with rfl | rfl
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩

lemma allowed_count (k : ℕ) : Nat.count allowed (10+3*k)=k+3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : allowed (10+3*k) := by unfold allowed; omega
    have h1 : ¬allowed (10+3*k+1) := by unfold allowed; omega
    have h2 : ¬allowed (10+3*k+2) := by unfold allowed; omega
    rw [show 10+3*(k+1)=(10+3*k)+1+1+1 by omega,
      Nat.count_succ,Nat.count_succ,Nat.count_succ,ih]
    simp [h0,h1,h2]

lemma local_rank (M s : ℕ) (hc : ∀ t : ℕ, 10 ≤ t → t ≤ M → t%3=1 → IsTerm t)
    (hs : s≤M) (ha : allowed s) : Nat.nth IsTerm (Nat.count allowed s) = s := by
  classical
  have eqp (t : ℕ) (ht : t<s) := local_iff M hc (s := t) (by omega)
  have he : Nat.count IsTerm s = Nat.count allowed s :=
    le_antisymm (Nat.count_mono_left (fun t h => (eqp t h).1))
      (Nat.count_mono_left (fun t h => (eqp t h).2))
  rw [← he]
  exact Nat.nth_count ((local_iff M hc hs).2 ha)

lemma prefix_values (M : ℕ) (hc : ∀ s : ℕ, 10 ≤ s → s ≤ M → s%3=1 → IsTerm s)
    (hM : 10 ≤ M) :
    a 1=4 ∧ a 2=7 ∧ a 3=9 ∧ ∀ k : ℕ, 10+3*k ≤ M → a (k+4)=10+3*k := by
  refine ⟨local_rank M 4 hc (by omega) (by decide),
    local_rank M 7 hc (by omega) (by decide),
    local_rank M 9 hc (by omega) (by decide),?_⟩
  intro k hk
  have h := local_rank M (10+3*k) hc hk (by unfold allowed; omega)
  rw [allowed_count] at h
  exact h

end A234429
