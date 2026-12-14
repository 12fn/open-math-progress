import LocalExpense
import LocalProof
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {S E : Finset ℕ}

theorem K_prev (hu : u < t) : K u t ≤ prevJump u t t-u := by
  induction t,hu using Nat.le_induction with
  | base => simp [K]
  | succ t ht ih =>
    rw [←lower_anchor ht (Nat.le_succ t)] at ih
    unfold K prevJump at ih ⊢
    have : previousAt (events u t.succ) u t < t := (previousAt_bound _ ht).2
    have := jmono (show u+1 ≤ t from ht)
    rw [J.eq_2 t,previousAt.eq_2]
    by_cases hg : 1 < g t
    · rw [if_pos hg,if_pos ⟨ht,mem_events.mpr ⟨⟨ht,Nat.lt_succ_self t⟩,hg⟩,hg⟩]
      omega
    rw [if_neg hg,if_neg (by intro h;exact hg h.2.2)]
    omega

theorem Inside.trio_window (h : Inside b n) (hs : (bases b n).card ≤ 3) (hk : 2^40 ≤ K b n) :
    prevJump b n n ≤ b+2^152 := by
  by_contra! hh
  obtain ⟨p,q,r,f⟩ := inside_trio h (le_antisymm hs (h.need_three (by omega)))
    (h.low_max hs hk) hh
  exact f.impossible

theorem Inside.three_ceiling (h : Inside b n) (hs : (bases b n).card ≤ 3) :
    K b n ≤ 2^152 := by
  by_contra! hk
  have := h.trio_window hs (by omega)
  have := K_prev h.lt
  omega

def trioTime (b : ℕ) := 2^152+(2^40+1)*B b
namespace Cycle
variable (h : Cycle b n)
include h

theorem no_three_run (hs : S.card ≤ 3) : shortRuns b n (usesPrimes S) (2^152+1) := by
  intro u t hu hut ht hf
  have hv : Inside (u-1) t := ⟨by omega,b,n,h,by omega,ht⟩
  have hh : bases (u-1) t ⊆ S := by
    apply bases_sub
    intro i hi
    obtain ⟨⟨hi,hj⟩,hg⟩ := mem_events.mp hi
    exact hf i (by omega) hj hg
  have hk := hv.three_ceiling ((card_le_card hh).trans hs)
  unfold K at hk
  rw [show u-1+1=u by omega] at hk
  omega

theorem time_piece (hc : ¬(X n).Prime) (hs : S.card ≤ 3)
    (hu : b ≤ u) (ht : u < t) (hn : t ≤ n) (he : t=n ∨ t ∈ events b n)
    (hf : ∀ i ∈ events u t, usesPrimes S (g i)) : t ≤ u+trioTime b := by
  have hw := h.last_pay hc he
  have hv := (nested_prev hu (le_refl n) ht).resolve_right (by omega)
  unfold trioTime
  rw [Nat.succ_mul]
  by_cases hk : K u t < 2^40
  · have := h.local_end hu ht hn
    have := Nat.mul_le_mul_right (B b) hk.le
    omega
  have h0 : Inside u t := ⟨ht,b,n,h,hu,hn⟩
  have h1 := h0.trio_window ((card_le_card (bases_sub hf)).trans hs) (by omega)
  rw [←lower_anchor ht hn] at h1
  omega

theorem duration_outside (hc : ¬(X n).Prime) (hs : S.card ≤ 3)
    (ht : b < t) (hn : t ≤ n) (he : t=n ∨ t ∈ events b n)
    (hE : E ⊆ events b t) (hf : ∀ i ∈ events b t, i ∉ E → usesPrimes S (g i)) :
    t ≤ b+(E.card+1)*trioTime b := by
  induction E using Finset.strongInductionOn generalizing t with
  | _ E ih =>
    by_cases hne : E.Nonempty
    · let u := E.max' hne
      have hu : u ∈ E := max'_mem _ _
      obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp (hE hu)
      have hv : u ∈ events b n := nested_events le_rfl hn (hE hu)
      have h1 := h.time_piece hc hs hl.le hr hn he (by
        intro i hi
        have hb := (mem_events.mp hi).1.1
        exact hf i (nested_events hl.le le_rfl hi) (fun hh => hb.not_ge (le_max' _ _ hh)))
      have h2 := ih (E.erase u) (erase_ssubset hu) hl (hr.le.trans hn) (.inr hv)
        (by
          intro i hi
          obtain ⟨hi',hi⟩ := mem_erase.mp hi
          obtain ⟨⟨ha,_⟩,hg⟩ := mem_events.mp (hE hi)
          exact mem_events.mpr ⟨⟨ha,lt_of_le_of_ne (le_max' _ _ hi) hi'⟩,hg⟩)
        (by
          intro i hi he
          exact hf i (nested_events le_rfl hr.le hi) (fun h => he
            (mem_erase.mpr ⟨(mem_events.mp hi).1.2.ne,h⟩)))
      rw [card_erase_add_one hu] at h2
      rw [Nat.succ_mul]
      omega
    rw [not_nonempty_iff_eq_empty.mp hne] at hf ⊢
    simpa using h.time_piece hc hs le_rfl ht hn he (fun i hi => hf i hi (by simp))
end Cycle
end ZeroSpacing
