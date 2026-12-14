import SmallBarrier
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M : ℕ}

theorem only_one (h : Word c l) (hl : ∀ r ∈ l, r=p) (hp : 0<p) : distance l < p := by
  cases l with
  | nil => simpa
  | cons r l =>
    have hr := hl r (by simp)
    cases l with
    | nil => simp;omega
    | cons t l =>
      exact absurd (hr.trans (hl t (by simp)).symm) h.different

theorem omit_smallest (h : Word c l) (hh : ∀ r ∈ l, p ≤ r ∧ r ∣ M)
    (hp : 0<p) (hd : p ∣ M) (hm : 0<M)
    (hc : ∀ r ∈ l, r ≠ p → r.Coprime p) :
    distance l+2 < M/p+2*p := by
  let S := l.toFinset.erase p
  have hs : smallOffsets S p l := by
    intro u hu hx
    obtain ⟨d,hw⟩ := h.segment_word hu
    apply hw.only_one _ hp
    intro r hr
    by_contra! he
    exact hx r hr (mem_erase.mpr ⟨he,List.mem_toFinset.mpr (hu.subset hr)⟩)
  apply h.barrier_reduced hs _ (Nat.div_pos (Nat.le_of_dvd hm hd) hp)
  intro r hr
  obtain ⟨he,hri⟩ := mem_erase.mp hr
  have ht := List.mem_toFinset.mp hri
  exact ⟨(hh r ht).1,Nat.dvd_div_of_mul_dvd
    ((hc r ht he).symm.mul_dvd_of_dvd_of_dvd hd (hh r ht).2),(h.letter_info ht).2⟩

theorem omit_prime (h : Word c l) (hh : ∀ r ∈ l, p ≤ r ∧ r ∣ M ∧ r.Prime)
    (hp : p ∈ l) (hm : 0<M) : distance l+2 < M/p+2*p := by
  apply h.omit_smallest (fun r hr => ⟨(hh r hr).1,(hh r hr).2.1⟩)
    (hh p hp).2.2.pos (hh p hp).2.1 hm
  intro r hr he
  exact (Nat.coprime_primes (hh r hr).2.2 (hh p hp).2.2).mpr he


theorem two_small (h : Word c l) (hl : ∀ r ∈ l, r=3 ∨ r=7) : distance l < 9 := by
  cases l with
  | nil => simp
  | cons r l =>
    have hr := hl r (by simp)
    cases l with
    | nil => simp;omega
    | cons t l =>
      have ht := hl t (by simp)
      have he := h.different
      cases l with
      | nil => simp;omega
      | cons x l =>
        have hx := hl x (by simp)
        have he' := h.next.different
        have hxr : x=r := by omega
        subst x
        have hd := (show Word c (r::([t]++r::l)) from h).between
        rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;> exact absurd hd (by decide)

theorem omit_two (h : Word c l)
    (hh : ∀ r ∈ l, r=3 ∨ r=7 ∨ (9 ≤ r ∧ r ∣ M)) (hm : 0<M) :
    distance l+2 < M+18 := by
  let S := l.toFinset.filter (fun x => 9 ≤ x)
  have hs : smallOffsets S 9 l := by
    intro u hu hx
    obtain ⟨d,hw⟩ := h.segment_word hu
    apply hw.two_small
    intro r hr
    have ht := hu.subset hr
    have hn : ¬9≤r := fun he => hx r hr (mem_filter.mpr ⟨List.mem_toFinset.mpr ht,he⟩)
    have := hh r ht
    omega
  apply h.barrier_reduced hs _ hm
  intro r hr
  obtain ⟨ht,he⟩ := mem_filter.mp hr
  have ht := List.mem_toFinset.mp ht
  refine ⟨he,?_,(h.letter_info ht).2⟩
  have := hh r ht
  rcases this with h|h|h
  · omega
  · omega
  exact h.2

end ZeroSpacing.Word
