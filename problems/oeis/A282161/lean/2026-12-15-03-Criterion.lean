import Profile
namespace A282161.Sum
open Finset OMA.S_oeis_a282161

lemma code_first {n M : ℕ} {v : Mark} (hv : kept n M v) (hb : ¬Blocked (oddRem n v)) :
    ∃ c ∈ codes n, c.1=v.1 := by
  have h5 := hv.2.2.1
  have h8 := hv.2.2.2.1
  obtain ⟨he,hc,hn,-⟩ := part h5 h8
  have h := norm_lower h5
  rw [he,halve hc hn] at h
  have h₁ := unblocked hv hb
  unfold oddRem at h₁
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (norms (remN n v)).card by omega)
  obtain ⟨c,hm,ht,-⟩ := kept_usable hv hx
  exact ⟨c,hm,ht⟩

lemma seed_code {m p : ℕ} (hm : m ∈ seeds) (hp : 0<p) (hh : Hard (p^4*m)) :
    ∃ c ∈ codes (p^4*m), p ∣ c.1 := by
  obtain ⟨⟨x,y,z,w⟩,hv⟩ := (Set.ncard_pos (finite_reps m)).mp (seed_pos hm)
  change P m x y z w at hv
  obtain ⟨hw,⟨t,rfl⟩,⟨q,hq⟩,he⟩ := hv
  have h : (p*t*(p*t),p^2*y,p^2*z,p^2*w) ∈ reps (p^4*m) := by
    change P (p^4*m) (p*t*(p*t)) (p^2*y) (p^2*z) (p^2*w)
    refine ⟨by positivity,⟨p*t,rfl⟩,⟨(p:ℤ)^2*q,?_⟩,by rw [← he];ring⟩
    push_cast at *
    linear_combination (p:ℤ)^4*hq
  exact ⟨_,encode_mem hh h,by simp [encode,Nat.sqrt_eq]⟩

theorem extra_blocked {m p M : ℕ} (hm : m ∈ seeds) (hp : 0<p) (hh : Hard (p^4*m))
    (ha : a (p^4*m) ≤ 1) {v : Mark} (hv : kept (p^4*m) M v) (ht : ¬p ∣ v.1) :
    Blocked (oddRem (p^4*m) v) := by
  by_contra hb
  obtain ⟨c,hc,he⟩ := code_first hv hb
  obtain ⟨d,hd,hl⟩ := seed_code hm hp hh
  rw [count_codes hh] at ha
  apply ha.not_gt
  apply (Set.one_lt_ncard (finite_codes hh)).mpr
  exact ⟨c,hc,d,hd,by rintro rfl;exact ht (he ▸ hl)⟩

def enough (n M : ℕ) : Prop :=
  ∃ v ∈ lines n M, ¬Blocked (oddRem n v) ∧
    (¬Single (oddRem n v) ∨ ∃ w ∈ lines n M, v≠w ∧ ¬Blocked (oddRem n w))

lemma two_viable {n M : ℕ} (hh : Hard n) (h : enough n M) : 1 < a n := by
  classical
  by_contra! ha
  obtain ⟨v,hv,hb,h⟩ := h
  have he := unique_shape hh ha (M:=M) (mem_filter.mp hv).2 hb
  obtain ⟨w,hw,hne,hb'⟩ := h.resolve_left (not_not.mpr he)
  have hsub : ({v,w} : Finset Mark) ⊆ viable n M 0 := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,fun p hp hi => by have := inert_large hi;omega⟩,hb⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,fun p hp hi => by have := inert_large hi;omega⟩,hb'⟩
  have := (card_le_card hsub).trans ((viable_bound hh M 0).trans ha)
  rw [card_insert_of_notMem (by simp [hne]),card_singleton] at this
  omega

theorem reduce_arithmetic
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → ∃ M, enough n M)
    (hseed : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, Inert p → 8388608 ≤ p^4*m →
      Hard (p^4*m) → ∃ M v, kept (p^4*m) M v ∧ ¬p ∣ v.1 ∧ ¬Blocked (oddRem (p^4*m) v)) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply critical_iff.mpr
  rintro n ⟨hn,hh,h|⟨p,m,hp,hm,h₀,rfl⟩⟩
  · obtain ⟨M,hM⟩ := hfree n hn hh h
    exact two_viable hh hM
  obtain ⟨M,v,hv,ht,hb⟩ := hseed m hm h₀ p hp hn hh
  by_contra! ha
  exact hb (extra_blocked hm hp.1.pos hh ha hv ht)
end A282161.Sum
