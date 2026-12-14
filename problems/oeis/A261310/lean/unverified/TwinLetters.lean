import TwinGuard
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem twin_letter (hs : TwinSlot b n t p q r (p^k)) (ha : p^k ≤ q) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i < t+r) :
    (p ∣ g i ∧ g i ≤ p^k) ∨ g i=q := by
  have hr := f.interior hs.common.2.2 h1 h2
  have ht : b ≤ t := by have := hs.left;omega
  have hq := f.pq
  have ho := f.order.2
  by_cases hd : q ∣ g i
  · have hh := (f.outside_bound ht hs.after ha hi h1
      (fun j hj hji => f.interior hs.common.2.2 hj (hji.trans_lt h2))).1 hd
    have hp := fun hp => f.no_mix_start hs.common ht hi h1 h2 hp hd
    right
    apply Nat.dvd_antisymm _ hd
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro x a hx he
    by_cases hw : a=0
    · simp [hw]
    have hv := (dvd_pow_self _ hw).trans he
    rcases f.letter hi hx hv with h|h|h <;> subst x
    · exact (hp hv).elim
    · have he' : a=1 := by
        by_contra hn
        have hw := slot_separation h1 (f.primes.2.1.2.pow_left 2) hs.square
          (((pow_dvd_pow q (show 2 ≤ a by omega)).trans he).trans (size_X _))
        have := Nat.mul_le_mul_right q ho
        rw [sq] at hw
        omega
      rw [he',pow_one]
    exact (hr hv).elim
  have hp : p ∣ g i := by
    have hv := Nat.minFac_dvd (g i)
    rcases f.least hi with h|h|h <;> rw [h] at hv
    · exact hv
    · exact (hd hv).elim
    exact (hr hv).elim
  refine .inl ⟨hp,f.small_power hi hd hr ?_⟩
  have hh := f.chain.after_event hi f.primes.1.1 hp
  by_cases he : prevJump b n i ≤ t
  · exact hs.start i h1 (by omega) (hp.trans (size_X i))
  obtain ⟨hj,hji,hne⟩ := f.chain.linked hi ht (by omega) f.primes.1.1 hp
  have hu := f.interior hs.common.2.2 (by omega : t < prevJump b n i) (hji.trans h2)
  have hq' : q ∣ g (prevJump b n i) := by
    have hv := Nat.minFac_dvd (g (prevJump b n i))
    rcases f.least hj with h|h|h <;> rw [h] at hv
    · exact (hne hv).elim
    · exact hv
    exact (hu hv).elim
  have hv := (f.outside_bound ht hs.after ha hj (by omega)
    (fun j hj hji' => f.interior hs.common.2.2 hj (hji'.trans_lt (hji.trans h2)))).1 hq'
  exact hs.after _ (by omega) hv (hq'.trans (size_X _)) _ hji hh (hp.trans (size_X _))

end TrioCycle

namespace Word
variable {l : List ℕ} {c : ℕ}

theorem light_one (h : Word c l) (hp : 1 < p)
    (hf : ∀ x ∈ l, p ∣ x ∧ x ≤ A) : distance l ≤ A := by
  match l with
  | [] => simp
  | [x] =>
    have := (hf x (by simp)).2
    simp;omega
  | x::y::l =>
    exact (Stripe.separate hp h (hf _ (by simp)).1 (hf _ (by simp)).1).elim

theorem light_total (h : Word c l) (hp : 1 < p) (ha : A ≤ q)
    (hf : ∀ x ∈ l, (p ∣ x ∧ x ≤ A) ∨ x=q) : distance l ≤ q+2*A := by
  by_cases hq : q ∈ l
  · obtain ⟨u,v,rfl,hu⟩ := stride_first hq
    have hl := h.split.1.light_one hp (A:=A) (by
      intro x hx
      exact (hf x (by simp [hx])).resolve_right (by rintro rfl;contradiction))
    have hv : q ∉ v := by
      intro hv
      obtain ⟨s,t,rfl,hs⟩ := stride_first hv
      have hh := h.split.2
      have hw : ∀ x ∈ s, p ∣ x ∧ x ≤ A := by
        intro x hx
        exact (hf x (by simp [hx])).resolve_right (by rintro rfl;contradiction)
      match s with
      | [] => exact hh.different rfl
      | [x] =>
        have hd := hh.congruent_two (dvd_refl _) (dvd_refl _)
        have := hh.next.first
        have := hh.next.first_odd
        have := (hw x (by simp)).2
        have := Nat.le_of_dvd (show 0 < x-2 by omega) hd
        omega
      | x::y::s => exact Stripe.separate hp hh.next (hw x (by simp)).1 (hw y (by simp)).1
    have hr := h.split.2.next.light_one hp (A:=A) (by
      intro x hx
      exact (hf x (by simp [hx])).resolve_right (by rintro rfl;contradiction))
    unfold distance at hl hr ⊢;rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  have := h.light_one hp (A:=A) (fun x hx =>
    (hf x hx).resolve_right (by rintro rfl;contradiction))
  omega
end Word
end ZeroSpacing
