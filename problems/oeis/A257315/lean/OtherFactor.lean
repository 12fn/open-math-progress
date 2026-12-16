import RayWindow
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}

structure LeastOther (p q c : ℕ) : Prop where
  two : 2 ≤ c
  ne : c ≠ q
  ok : (p*c-32).Prime
  least : ∀ d ≥ 2, d ≠ q → (p*d-32).Prime → c ≤ d

lemma LeastOther.unique (h : LeastOther p q c) (h' : LeastOther p q d) : c = d :=
  (h.least d h'.two h'.ne h'.ok).antisymm (h'.least c h.two h.ne h.ok)

lemma Birth.other_le (h : Birth q p j) (he : a j = q*p)
    (ha : AfterBirth p j u) (h2 : 2 ≤ c) (hne : c ≠ q) (hp : (p*c-32).Prime) :
    a u ≤ p*c := by
  refine h.after_le ha hp (dvd_mul_right _ _) ?_ ?_
  · exact (show p < p*c by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < c from h2) h.prime.pos).ne'
  rw [he,mul_comm q]
  exact fun hc => hne (Nat.eq_of_mul_eq_mul_left h.prime.pos hc)

lemma Birth.other (h : Birth q p j) (he : a j = q*p)
    (ha : AfterBirth p j u) (hd : p ∣ a u) :
    ∃ c, a u = p*c ∧ LeastOther p q c := by
  obtain ⟨c,hc⟩ := hd
  have hne : a u ≠ p := by
    rcases ha with ⟨rfl,hh⟩|⟨rfl,hh⟩
    · exact hh
    exact fun hm => a_ne_of_lt (Nat.succ_pos _) (Nat.lt_succ_self _) (hh.trans hm.symm)
  have hj := h.late
  have hu := ha.time
  have hok : (p*c-32).Prime := by
    rw [← hc]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega))
  have h2 : 2 ≤ c := by
    by_contra! hlt
    interval_cases c
    · simp at hok; exact Nat.not_prime_zero hok
    exact hne (by simpa using hc)
  refine ⟨c,hc,h2,?_,hok,fun d hd hdq hdp => ?_⟩
  · rintro rfl
    exact a_ne_of_lt h.pos hu.1 (by rw [he,hc,mul_comm])
  exact Nat.le_of_mul_le_mul_left (hc.ge.trans (h.other_le he ha hd hdq hdp)) h.prime.pos

lemma Birth.stays (h : Birth q p j) (he : a j = q*p)
    (ha : AfterBirth p j u) (hd : ¬ p ∣ a u) :
    u = j+1 ∧ ¬(p-32).Prime ∧ Shared q j ∧ LeastMultiplier p q ∧ a j < a u := by
  have hj := h.late
  have hu : u = j+1 ∧ a (j+1) ≠ p := by
    rcases ha with hh|⟨rfl,hs⟩
    · exact hh
    obtain ⟨r,hr⟩ := has_shared (j+1) (by omega)
    have hr' := hr.2.2.1
    rw [hs] at hr'
    have hrp := (Nat.prime_dvd_prime_iff_eq hr.2.1 h.prime).mp hr'
    exact (hd (hrp ▸ hr.2.2.2)).elim
  have hl := lt_of_not_ge (fun hle => hd (h.after_factor he ha hle).1)
  refine ⟨hu.1,mt (h.singleton he).mpr hu.2,?_,?_,hl⟩
  · obtain ⟨r,hr⟩ := has_shared j (by omega)
    have hr' := hr.2.2.1
    rw [he] at hr'
    rcases hr.2.1.dvd_mul.mp hr' with hq|hp
    · exact (Nat.prime_dvd_prime_iff_eq hr.2.1 h.incoming.1).mp hq ▸ hr
    have hpr := (Nat.prime_dvd_prime_iff_eq hr.2.1 h.prime).mp hp
    exact (hd (by rw [hu.1,← hpr]; exact hr.2.2.2)).elim
  obtain ⟨c,_,hc⟩ := h.least he
  rcases h.least_rule he ha hc with ⟨hh,_⟩|⟨_,hh⟩
  · exact hh ▸ hc
  exact (hd (by rw [hh]; exact dvd_mul_right _ _)).elim

#print axioms Birth.stays
#print axioms Birth.other


structure ConsecutiveBirths (q p r j k : ℕ) : Prop where
  left : Birth q p j
  right : Birth p r k
  diff : q ≠ r
  earlier : j < k
  entry : a j = q*p
  exit : a k = p*r

lemma ConsecutiveBirths.order (h : ConsecutiveBirths q p r j k)
    (ha : AfterBirth p j u) : u ≤ k ∧ a u ≤ a k := by
  have hlt := h.earlier
  have hu : u ≤ k := by
    rcases ha with hh|⟨he,hs⟩
    · omega
    have hne : k ≠ j+1 := by
      intro hk
      have h0 : p < a k := by
        rw [h.exit]
        simpa using Nat.mul_lt_mul_of_pos_left h.right.prime.one_lt h.left.prime.pos
      rw [hk,hs] at h0
      omega
    omega
  refine ⟨hu,?_⟩
  have hr : (p*r-32).Prime := by rw [← h.exit]; exact sub_32_mapsTo (Set.mem_Ici.mpr h.right.pos)
  rw [h.exit]
  exact h.left.other_le h.entry ha h.right.prime.two_le h.diff.symm hr

lemma ConsecutiveBirths.direct (h : ConsecutiveBirths q p r j k)
    (ha : AfterBirth p j k) : LeastOther p q r := by
  obtain ⟨c,hc,hh⟩ := h.left.other h.entry ha h.right.incoming.2.2
  rwa [Nat.eq_of_mul_eq_mul_left h.left.prime.pos (hc.symm.trans h.exit)] at hh

lemma LeastOther.pick (h : LeastOther p q r) (hq : 2 ≤ q)
    (hok : (p*q-32).Prime) :
    (q < r ∧ LeastMultiplier p q) ∨ (r < q ∧ LeastMultiplier p r) := by
  rcases lt_or_gt_of_ne h.ne with hl|hl
  · refine Or.inr ⟨hl,h.two,h.ok,fun d hd hs => ?_⟩
    rcases eq_or_ne d q with rfl|he
    · exact hl.le
    exact h.least d hd he hs
  refine Or.inl ⟨hl,hq,hok,fun d hd hs => ?_⟩
  rcases eq_or_ne d q with rfl|he
  · exact le_rfl
  exact hl.le.trans (h.least d hd he hs)

#print axioms ConsecutiveBirths.direct

