import RecordList
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def nextLevel (b n t : ℕ) := X t + 5*a t - 5*gapTime b n t

theorem Cycle.idle_level {b n t : ℕ} (h : Cycle b n) (ht : b < t) (hn : t < n) (hg : g t = 1) :
    nextLevel b n (t+1) = nextLevel b n t := by
  have ha := h.advance ht hn
  have he : ¬(b < t ∧ selectAt (events b n) t) := by unfold selectAt;omega
  have := (previousAt_bound (events b n) ht).2
  unfold nextLevel gapTime X
  rw [previousAt.eq_2,if_neg he]
  omega

theorem Cycle.exact_level {b n t : ℕ} (h : Cycle b n) (ht : b < t) (hn : t < n)
    (hg : 1 < g t) (hd : gapTime b n t = g t) :
    nextLevel b n (t+1) = nextLevel b n t + 5 ∧ g t ∣ nextLevel b n t := by
  have ha := h.advance ht hn
  have he : b < t ∧ selectAt (events b n) t :=
    ⟨ht,mem_events.mpr ⟨⟨ht,hn⟩,hg⟩,hg⟩
  have h1 : nextLevel b n t = X t + 5*a (t+1) := by rw [nextLevel,hd];omega
  rw [h1]
  constructor
  · rw [nextLevel,gapTime,previousAt.eq_2,if_pos he]
    unfold X;omega
  · apply dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right _ _)
    exact (Nat.dvd_add_iff_left (dvd_refl (g t))).mpr
      (ha.symm ▸ (Nat.gcd_dvd_left (a t) (X t) : g t ∣ a t))

theorem Cycle.exact_cover {b n u t : ℕ} {l : List ℕ} (h : Cycle b n) (hrec : Records u t l)
    (hu : b < u) (ht : t ≤ n)
    (hc : ∀ i, u ≤ i → i < t → 1 < g i → gapTime b n i = g i) :
    nextLevel b n t = nextLevel b n u + 5*l.length ∧
    ∀ j < l.length, ∃ p ∈ l, p ∣ nextLevel b n u + 5*j := by
  induction hrec with
  | start => simp
  | @idle t l hr hg ih =>
    rw [h.idle_level (hu.trans_le hr.le) ht hg]
    exact ih (by omega) (fun i hi hi' => hc i hi (by omega))
  | @hit t l hr hg ih =>
    obtain ⟨h1,h2⟩ := ih (by omega) (fun i hi hi' => hc i hi (by omega))
    obtain ⟨h3,h4⟩ := h.exact_level (hu.trans_le hr.le) ht hg (hc t hr.le (by omega) hg)
    rw [h1] at h4
    rw [List.length_cons]
    refine ⟨by omega,?_⟩
    intro j hj
    rcases eq_or_lt_of_le (show j ≤ l.length by omega) with rfl|hl
    · exact ⟨g t,by simp,h4⟩
    · obtain ⟨p,hp,hd⟩ := h2 j hl
      exact ⟨p,List.mem_cons_of_mem _ hp,hd⟩


theorem sieve_coarse {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime 5) :
    sieveD S ≤ 2^S.card * sieveA S := by
  have hh : ∀ p ∈ S, p ≤ 2*(p-1) := by
    intro p hp
    have := (hs p hp).1.one_lt
    omega
  have hv := prod_le_prod' hh
  rw [prod_mul_distrib,prod_const] at hv
  exact hv

theorem covered_length {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime 5)
    {u N : ℕ} (hc : ∀ j < N, ∃ p ∈ S, p ∣ u+5*j) : N < 4^S.card := by
  have he : survivors S u 5 N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hl,hnd⟩ := survivors_mem.mp hj
    obtain ⟨p,hp,hd⟩ := hc j hl
    exact hnd p hp hd
  have hd : 0 < sieveD S := prod_pos (fun p hp => (hs p hp).1.pos)
  have ha : 0 < sieveA S := prod_pos (fun p hp => Nat.sub_pos_of_lt (hs p hp).1.one_lt)
  have hv := (sieve_accuracy S u 5 N hs).2
  rw [he,card_empty,mul_zero,zero_add] at hv
  apply Nat.lt_of_mul_lt_mul_left
  calc
    sieveA S * N < sieveD S * 2^S.card := by omega
    _ ≤ (2^S.card*sieveA S)*2^S.card := Nat.mul_le_mul_right _ (sieve_coarse hs)
    _ = sieveA S * 4^S.card := by rw [show 4=2*2 by decide,mul_pow];ring

end ZeroSpacing

