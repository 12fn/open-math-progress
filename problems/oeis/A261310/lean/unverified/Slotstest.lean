import TCheck
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem many_slots {A B : ℕ → Prop} {L d : ℕ} (ha : shortRuns b n A L)
    (hd : ∀ x, 1 < x → B x → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ x)
    (S : Finset ℕ) (hs : ∀ r ∈ S, L*S.card*d < r)
    {u t : ℕ} (hu : b < u) (hut : u ≤ t) (ht : t ≤ n)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → B (g i))
    (hc : ∀ i, u ≤ i → i < t → 1 < g i → J i < J u + L*(S.card+1) →
      A (g i) ∨ ∃ r ∈ S, r ∣ g i) : J t < J u + L*(S.card+1) := by
  classical
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    let E := (Ico u t).filter (fun i => 1 < g i ∧ ¬ A (g i))
    have mem (i : ℕ) : i ∈ E ↔ (u ≤ i ∧ i < t) ∧ 1 < g i ∧ ¬ A (g i) := by simp [E]
    rw [Nat.mul_add,mul_one]
    by_cases hn : E.Nonempty
    · let i := E.min' hn
      obtain ⟨⟨hui,hit⟩,hgi,hna⟩ := (mem i).mp (min'_mem _ hn)
      have hl : J i < J u + L := by
        apply ha _ _ hu hui (by omega)
        intro j hj hj' hgj
        by_contra hbad
        have : i ≤ j := min'_le _ _ ((mem j).mpr ⟨⟨hj,by omega⟩,hgj,hbad⟩)
        omega
      obtain ⟨r,hr,hrg⟩ := (hc i hui hit hgi (by rw [Nat.mul_add,mul_one]; omega)).resolve_left hna
      have h1 : (S.erase r).card+1 = S.card := card_erase_add_one hr
      have h2 : J (i+1) = J i+1 := by rw [J.eq_2,if_pos hgi]
      have h3 : J t < J (i+1) + L*((S.erase r).card+1) := by
        refine ih (S.erase r) (erase_ssubset hr) ?_ (by omega : b < i+1) hit
          (fun j hj => hf j (by omega)) ?_
        · intro s hs'
          have := hs s (mem_erase.mp hs').2
          exact lt_of_le_of_lt (Nat.mul_le_mul_right d
            (Nat.mul_le_mul_left L (by omega))) this
        · intro j hij hj hgj hjr
          rw [h1] at hjr
          rcases hc j (by omega) hj hgj (by rw [Nat.mul_add,mul_one]; omega) with hA|⟨s,hs',hsg⟩
          · exact Or.inl hA
          refine Or.inr ⟨s,mem_erase.mpr ⟨?_,hs'⟩,hsg⟩
          intro he
          subst s
          have hel := h.elapsed (d:=d) (hu.trans_le hui) (by omega : i ≤ j)
            (hj.trans_le ht) hgi hgj (fun x hx hxj hg =>
              hd _ hg (hf x (by omega) (by omega) hg))
          have hm := Nat.mul_le_mul_right d (show J j ≤ J i + L*S.card by omega)
          rw [Nat.add_mul] at hm
          have := spacing_dvd hrg hsg hij
          have := hs r hr
          omega
      rw [h1] at h3
      omega
    · have hl := ha _ _ hu hut ht (by
        intro j hj hj' hgj
        by_contra hbad
        exact hn ⟨j,(mem j).mpr ⟨⟨hj,hj'⟩,hgj,hbad⟩⟩)
      omega

theorem extend_many {A B : ℕ → Prop} {L d : ℕ} (ha : shortRuns b n A L)
    (hd : ∀ x, 1 < x → B x → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ x)
    (S : Finset ℕ) (hs : ∀ r ∈ S, L*S.card*d < r)
    (hc : ∀ x, B x → A x ∨ ∃ r ∈ S, r ∣ x) : shortRuns b n B (L*(S.card+1)) :=
  fun _ _ hu hut ht hf => h.many_slots ha hd S hs hu hut ht hf
    (fun i hi hit hgi _ => hc _ (hf i hi hit hgi))


theorem four_improved : shortRuns b n four 132 := by
  let P := fun r => four r ∧ r ∣ 81162081
  have h0 : shortRuns b n P 11 := h.timed_runs (fun _ hr hh => more_mem hr hh.2) timed_short
  let P1 := fun r => four r ∧ (r ∣ 81162081 ∨ 243 ∣ r)
  have h1 : shortRuns b n P1 22 :=
    h.extend_runs h0 (by decide : 13*11 < 243) (fun _ hr hh => hh.1.small hr)
      (fun _ hh => hh.2.imp_left (fun hv => ⟨hh.1,hv⟩))
  let P2 := fun r => four r ∧ ((r ∣ 81162081 ∨ 243 ∣ r) ∨ 343 ∣ r)
  have h2 : shortRuns b n P2 44 :=
    h.extend_runs h1 (by decide : 13*22 < 343) (fun _ hr hh => hh.1.small hr)
      (fun _ hh => hh.2.imp_left (fun hv => ⟨hh.1,hv⟩))
  have hx : 132 = 44*(({1331,2197} : Finset ℕ).card+1) := by decide
  rw [hx]
  apply h.extend_many h2 (d:=13) (fun _ hr hh => hh.small hr) {1331,2197}
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl <;> decide
  · intro r hh
    rcases hh.decompose with h|h|h|h|h
    · exact Or.inl ⟨hh,Or.inl (Or.inl h)⟩
    · exact Or.inl ⟨hh,Or.inl (Or.inr h)⟩
    · exact Or.inl ⟨hh,Or.inr h⟩
    · exact Or.inr ⟨1331,by simp,h⟩
    · exact Or.inr ⟨2197,by simp,h⟩

end Cycle
end ZeroSpacing

