import SmallWindow
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {S E : Finset ℕ}

theorem bases_sub (he : ∀ i ∈ events u t, usesPrimes S (g i)) : bases u t ⊆ S := by
  intro p hp
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  exact he i hi p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

theorem lower_anchor (hu : u < t) {v : ℕ} (ht : t ≤ v) :
    prevJump u v t = prevJump u t t := by
  suffices ∀ j, u < j → j ≤ t → prevJump u v j = prevJump u t j from this t hu le_rfl
  intro j hj
  induction j,hj using Nat.le_induction with
  | base =>
    intro _
    unfold prevJump
    rw [previousAt_base _ le_rfl,previousAt_base _ le_rfl]
  | succ j hj ih =>
    intro he
    specialize ih (by omega)
    unfold prevJump at ih ⊢
    rw [previousAt.eq_2,previousAt.eq_2,ih]
    by_cases hg : 1 < g j
    · rw [if_pos ⟨hj,mem_events.mpr ⟨⟨hj,by omega⟩,hg⟩,hg⟩,
        if_pos ⟨hj,mem_events.mpr ⟨⟨hj,he⟩,hg⟩,hg⟩]
    rw [if_neg (by intro h;exact hg h.2.2),if_neg (by intro h;exact hg h.2.2)]

namespace Cycle
variable (h : Cycle b n)
include h

theorem local_end (hu : b ≤ u) (ht : u < t) (hn : t ≤ n) :
    prevJump u n t ≤ u+K u t*B b := by
  induction t,ht using Nat.le_induction with
  | base =>
    unfold prevJump K
    rw [previousAt_base _ le_rfl];omega
  | succ t ht ih =>
    specialize ih (by omega)
    unfold prevJump at ih ⊢
    unfold K at ih ⊢
    rw [previousAt.eq_2,J.eq_2 t]
    have := jmono (show u+1 ≤ t from ht)
    by_cases hg : 1 < g t
    · have he : t ∈ events b n := mem_events.mpr ⟨⟨by omega,hn⟩,hg⟩
      have hh := h.wait_root he
      change t-prevJump b n t ≤ B b at hh
      have ha := (nested_prev hu (le_refl n) ht).resolve_right (by omega)
      unfold prevJump at hh ha
      rw [if_pos ⟨ht,mem_events.mpr ⟨⟨ht,hn⟩,hg⟩,hg⟩,if_pos hg,
        show J t+1-J (u+1)=J t-J (u+1)+1 by omega,Nat.succ_mul]
      omega
    rw [if_neg (by intro h;exact hg h.2.2),if_neg hg,add_zero]
    exact ih

theorem last_pay (hc : ¬(X n).Prime) (ht : t=n ∨ t ∈ events b n) :
    t ≤ prevJump b n t+B b := by
  rcases ht with rfl|ht
  · have hv := h.previous_value h.lt le_rfl
    rw [h.stop] at hv
    change a (prevJump b t t+1)+1=0+(t-prevJump b t t) at hv
    have := h.final_post hc
    omega
  have hh := h.wait_root ht
  change t-prevJump b n t ≤ B b at hh
  omega
end Cycle
end ZeroSpacing

